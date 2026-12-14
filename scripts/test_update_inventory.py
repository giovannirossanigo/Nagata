"""Regression tests for numbering, statement identity, and review invalidation."""

import unittest
from update_inventory import inventory, coverage_table


class InventoryTests(unittest.TestCase):
    def scan(self, source, previous=None):
        return inventory(source, previous or {}, "../nagata.tex")

    def test_starred_statements_and_warning_numbering(self):
        source = r"""\section{Introduction}
\begin{definition*}Compactification.\end{definition*}
\begin{theorem*}Existence.\end{theorem*}
\section{Preliminaries}
\begin{definition}\label{def:a}A.\end{definition}
\begin{warningenv}\label{warning:b}B.\end{warningenv}
\begin{lemma}\label{lemma:c}C.\end{lemma}
"""
        entries = self.scan(source)["statements"]
        self.assertEqual([e["number"] for e in entries], [None, None, "2.1", "2.2", "2.3"])
        self.assertEqual(entries[3]["kind"], "warningenv")

    def test_formatting_does_not_invalidate_review(self):
        source = r"\section{A}\begin{lemma}\label{a}Let $A$ be a monoid.\end{lemma}"
        old = self.scan(source)
        old["statements"][0]["status"] = "formalized"
        changed = source.replace("Let $A$", "\n\tLet\n $A$")
        result = self.scan(changed, old)
        self.assertEqual(result["statements"][0]["status"], "formalized")

    def test_changed_proof_requires_review_and_preserves_declarations(self):
        source = r"\section{A}\begin{lemma}\label{a}A.\end{lemma}\begin{proof}Proof.\end{proof}"
        old = self.scan(source)
        old["statements"][0].update(status="formalized", lean_declarations=["Example.result"])
        result = self.scan(source.replace("Proof.", "A different proof."), old)["statements"][0]
        self.assertEqual(result["status"], "needs_review")
        self.assertEqual(result["previous_status"], "formalized")
        self.assertEqual(result["lean_declarations"], ["Example.result"])

    def test_unlabelled_entry_survives_movement_and_renumbering(self):
        source = r"\section{A}\begin{remark}A remark.\end{remark}"
        old = self.scan(source)
        old["statements"][0]["status"] = "partial"
        changed = source.replace(r"\begin{remark}", r"\begin{definition}\label{new}New.\end{definition}\begin{remark}")
        new = self.scan(changed, old)
        self.assertEqual(new["statements"][1]["id"], old["statements"][0]["id"])
        self.assertEqual(new["statements"][1]["number"], "1.2")
        self.assertEqual(new["statements"][1]["status"], "partial")

    def test_removed_entries_are_archived_without_duplication(self):
        source = r"\section{A}\begin{lemma}\label{old}Old.\end{lemma}"
        old = self.scan(source)
        new = self.scan(r"\section{A}", old)
        self.assertEqual(new["statements"], [])
        self.assertEqual(len(new["archived_statements"]), 1)
        self.assertEqual(self.scan(r"\section{A}", new), new)

    def test_secondary_label_preserves_identity(self):
        source = r"\section{A}\begin{definition}\label{a}\label{b}A.\end{definition}"
        old = self.scan(source)
        old["statements"][0]["lean_declarations"] = ["Example.A"]
        new = self.scan(source.replace(r"\label{a}", ""), old)
        self.assertEqual(new["statements"][0]["lean_declarations"], ["Example.A"])
        self.assertEqual(new["archived_statements"], [])

    def test_only_adjacent_proof_is_associated(self):
        source = r"\section{A}\begin{remark}A.\end{remark}Some prose.\begin{proof}Other proof.\end{proof}"
        entry = self.scan(source)["statements"][0]
        plain = self.scan(r"\section{A}\begin{remark}A.\end{remark}")["statements"][0]
        self.assertEqual(entry["proof_sha256"], plain["proof_sha256"])

    def test_generated_table_uses_current_number_and_sources(self):
        result = self.scan(r"\section{A}\begin{lemma}\label{a}A.\end{lemma}")
        result["statements"][0].update(subject="Example", lean_sources=["NagataVerification/Example.lean"])
        table = coverage_table(result)
        self.assertIn("| 1.1 | Example |", table)
        self.assertIn("[Example.lean](NagataVerification/Example.lean)", table)


if __name__ == "__main__":
    unittest.main()

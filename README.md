# Nagata compactification for pointed monoid schemes

This repository contains the Lean 4 development for Giovanni Rossanigo's paper *Nagata compactification for pointed monoid schemes*.

The main theorem starts with a separated morphism of finite type `f : X ⟶ S`, where `S` is quasi-compact and quasi-separated, and constructs a factorization

```text
X ──j──▶ Z ──p──▶ S,       j ≫ p = f.
```

Here `j` is a quasi-compact open immersion and `p` is proper. Properness is understood through congruence spaces: it requires separatedness, finite type, and closedness after every base change. The construction also controls the complement of `X` in `Z`. Around every point of `Z`, there is an affine chart on which `X` is the principal open `D(t)` and multiplication by `t` is injective.

The theorem is [`nagata_compactification`](NagataVerification/Theorem4_18.lean), corresponding to Theorem 4.18 in the paper. To compare the two statements, start with [`nagata_compactification_manuscript`](NagataVerification/ManuscriptStatement.lean), which writes the conclusions separately and expresses quasi-compactness using affine opens.

## How the proof proceeds

The first step is to compactify an affine scheme over an affine open of the base. This is done inside relative projective space, in [Proposition 4.3](NagataVerification/Proposition4_3Projective.lean). To pass from affine pieces to the whole scheme, their compactifications must then be modified so that they can be glued. [Proposition 4.9](NagataVerification/Proposition4_9.lean) supplies the required modifications, and [Corollary 4.10](NagataVerification/Corollary4_10Extension.lean) applies them to the schematic image of a graph.

At this point there are two things to check: the glued scheme must be separated, and its map to the base must be proper. Separatedness is proved directly by examining the diagonal in [Proposition 4.16](NagataVerification/Proposition4_16Gluing.lean). For properness, [Lemma 4.13](NagataVerification/Lemma4_13.lean) allows the valuative test to be restricted to the chosen open, provided its complement is locally defined by a cancellable element. These arguments give the compactification of a union of two opens in [Proposition 4.17](NagataVerification/Proposition4_17Complete.lean), after which finite induction proves the main theorem.

The distinction between separatedness and valuative uniqueness matters here. [Example 3.16](NagataVerification/Example3_16.lean) constructs a morphism with a unique lift in every valuative diagram that is nevertheless not separated. [Warning 3.6](NagataVerification/Warning3_6.lean) gives another useful distinction: a map can induce a homeomorphism on congruence spaces without being a closed immersion of monoid schemes.

## Comparing the code with the paper

The [comparison with the manuscript](docs/CORRESPONDENCE.md) follows the current numbering and explains where each assertion appears in Lean. All 78 entries have been examined: 75 are matched, two are partially covered, and one introduces only notation. For each partial entry, the comparison states what is proved and what still needs to be formalized.

Theorem 4.18 is covered in full. Some surrounding material is broader than what its formal proof uses. Two comparisons remain incomplete. The code has localization comparisons for projective space and blowups, but not yet for an arbitrary graded monoid. The final remark on compactification by fans is treated in rank one; the general classification and completion of fans are not part of this development. The global-sections adjunction, the general strict transform, and the other assertions previously marked partial now have explicit declarations.

To check that the theorem has the intended meaning, it is necessary to read its definitions as well as its statement. A closed immersion is defined through surjective coordinate homomorphisms on affine pullbacks, and separatedness requires the diagonal to be a closed immersion. Universal closedness is tested on congruence spaces after arbitrary base change. The boundary condition asks for injectivity of multiplication by the element defining the open on each chart. The comparison page records these identifications and any differences of formulation.

## Running the checks

Install [Elan](https://github.com/leanprover/elan), then run the following commands in this directory:

```sh
lake exe cache get
lake build
lake env lean NagataVerification/Audit.lean
python3 scripts/check_correspondence.py
python3 -m unittest discover -s scripts -p 'test_*.py'
```

The Lean version and mathlib revision are pinned in the repository. The build checks the formal proofs, and the axiom audit checks every imported project declaration for dependencies beyond `propext`, `Classical.choice`, and `Quot.sound`. The correspondence check verifies the recorded files and declaration names. The mathematical comparison between those declarations and the paper is recorded separately, so that passing these commands is not confused with checking the interpretation of the statement.

The [module migration map](module-renames.json) records the file renaming after the manuscript was reorganized. Supporting results can remain in the project even when they no longer have a numbered statement in the paper; examples are [ProperGraph.lean](NagataVerification/ProperGraph.lean) and [ValuativeRealization.lean](NagataVerification/ValuativeRealization.lean).

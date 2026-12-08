# The question in OEIS A400252: positions of the records

Lean 4 / Mathlib proof that the positions of the strict records of
[A400252](https://oeis.org/A400252) are exactly 1, the powers 2^j with j >= 1, and the powers 3^r
with r >= 3.

A400252 is a(n) = the exponent of the highest power of 2 dividing A380459(n), where
A380459(n) = Product_{d|n} A276086(n/d)^A349394(d). The entry (by Antti Karttunen, Sep 22 2026)
asks: "Question: Does A006899\\{3, 9} give the positions of records in this sequence?"
(A006899: numbers of the form 2^i or 3^j; the question is about that set without 3 and 9). The theorem `OeisA400252.records` answers yes: for
n >= 1, a(n) > a(m) for all 1 <= m < n if and only if n = 1, or n = 2^j with j >= 1, or n = 3^r
with r >= 3.

A276086 is defined in `Challenge.lean` by the PARI program printed in the entry. That this program
computes the "primorial base exp-function" of the name of A276086 is not proved here.

## Files

- `Challenge.lean`: the definitions and the statement, with `sorry` in place of the proof. Imports only Mathlib.
- `Solution.lean`: the same text with the proof, which uses `OeisA400252/Proof.lean`.
- `OeisA400252/Proof.lean`: the proof, ported to Lean's module system from `lean-verified/Proofs/A400252.lean` of
  [QuantQJ/oeis-proofs](https://github.com/QuantQJ/oeis-proofs/tree/480dcbe0bea4445db630804f579a7ce58700ba2e/lean-verified) with no change to statements or proofs
  (`PORTING.md`).
- `Statements.lean`: the claim as a `Prop`, importing only Mathlib, with no proofs.
- `Verify.lean`: proves the `Prop` of `Statements.lean` from the proof and from `Solution.lean`, and prints the axioms.
- `comparator.json`, `formalization.yaml`: Palomar registry metadata. `formalization.yaml` lists the
  differences between the Lean statement and the wording of the OEIS entry (`fidelity.divergences`).
- `verification/`: record of the local build and checks.

## Building

Lean 4.35.0 (`lean-toolchain`), Mathlib v4.35.0 (`lake-manifest.json`, revision
56a005855ea17e0b0958f73ec801ae140b0a1679); no other dependency.

    lake exe cache get
    lake build

Axioms of `OeisA400252.records`: `propext`, `Classical.choice`, `Quot.sound`.

## How this was made

The Lean proof was written by AI coding agents directed by the author, James Campbell Ross Stuart Kerr, and compiled
locally. It has not been reviewed by a third party, and no written proof of the statement is an
approved comment of the OEIS entry.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/palomar-oeis-a400252/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## Licence

Apache-2.0 (`LICENSE`).

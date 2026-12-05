# Verification record

| | |
|---|---|
| Lean | 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), official release, arm64 macOS |
| Mathlib | `v4.35.0`, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`; its dependencies as pinned in `lake-manifest.json` |
| Command | `lake build`, after deleting the project's build directory |
| Result | `Build completed successfully (9057 jobs).`, exit code 0, 2026-12-05 |

All 6 project modules (`OeisA400252.Proof`, `OeisA400252`, `Challenge`, `Solution`, `Statements`, `Verify`) were compiled from
source in that run. Mathlib and its dependencies were taken from prebuilt object files at the pinned
revisions.

## Files

- `build.log`: full output of the command; `build_exit.txt`: its exit code. The warnings are linter
  and deprecation messages and `declaration uses sorry` for `Challenge.lean`.
- `axioms.txt`: every `depends on axioms` line of `build.log`. The lines of `Verify.lean`
  (`Verify.A400252_records`, `Verify.solution_records`, `OeisA400252.records`)
  show `propext`, `Classical.choice`, `Quot.sound` only; the last of them is the theorem of
  `Solution.lean`. The other lines are printed by the proof module about its own theorems and show
  the same three axioms.
- `grep.txt`: word search for `sorry`, `axiom`, `native_decide`, `admit` in all `.lean` files.
  Every hit is inside a comment or docstring except `Challenge.lean:68`, the placeholder proof of
  the Challenge theorem, which is required there.
- `port.py`: the script that produced the ported proof file from the source repository
  (arguments used: `<source checkout> . OeisA400252 A400252=Proof`).
- `port_check.py`, `port_check.txt`: with the same arguments, undoes the mechanical edits of
  `PORTING.md` and compares each ported file with its source in QuantQJ/oeis-proofs at commit
  `480dcbe0bea4445db630804f579a7ce58700ba2e`, byte for byte (no difference); checks the `module`
  header and the length of every `.lean` file and the size of `Challenge.lean`; repeats the keyword
  search with comments removed (one hit: the `sorry` of `Challenge.lean`).
- `PrintChallenge.lean`, `PrintSolution.lean`, `statement_Challenge.txt`, `statement_Solution.txt`:
  the definitions and the type of the theorem, printed fully elaborated (`pp.all`) from `Challenge`
  and from `Solution` with `lake env lean verification/PrintChallenge.lean` and the same for
  `PrintSolution.lean`. The two outputs are identical byte for byte.

## Not done

- Comparator (`lake comparator`, or Palomar's workflow) was not run. The comparison of the two
  printouts above is a weaker substitute: it shows that the statement and the definitions elaborate
  to the same terms in both modules, and `Verify.lean` shows the axioms.
- No independent kernel (NanoDa and others) was run.
- The workflow `.github/workflows/palomar-preflight.yml` has not been run.

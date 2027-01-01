> **This is a fork, and this is its additional branch `lean-4.34.0-rc2`.** The formalization is the work of Shreya Dhar; the original is
> [ShreyaDhar975/sheffield-hamburger-lean](https://github.com/ShreyaDhar975/sheffield-hamburger-lean). This branch has the few changes in proofs which Lean 4.34.0-rc2 needs, so that
> [subcritical-fk-lean](https://github.com/leobon12/subcritical-fk-lean) can use the files. No definition and no statement is changed. Every change is listed in [`PORT.md`](PORT.md). The text below is the original README.

# Lean formalization of Sheffield, "Quantum gravity and inventory accumulation" (arXiv 1108.2241v2)

133 theorems stated in Lean 4 and proved, including the main theorem (Brownian scaling limit, T1) and the planar-map bijections (for combinatorial maps). There is no `sorry`, `admit`, `axiom` or `native_decide` anywhere in the Lean code; every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.

* `NOT_FORMALIZED.md`: final status, what is not covered, corrections to the paper. READ FIRST.
* `SheffieldHamburger/`: the Lean project (Lean 4.36.0, Mathlib v4.36.0). Sources in `SheffieldHamburger/SheffieldHamburger/`:
  * `Defs.lean`, `DefsBlocksMaps.lean`, `DefsRemarks.lean`: definitions only (no theorems).
  * `Proofs/*.lean`: each of the 133 theorems appears exactly once, with its docstring, `FAITHFULNESS NOTE`s and proof, under its final name `Sheffield.X` (declared as `theorem _root_.Sheffield.X` inside the helper namespace). Helper lemmas live in `Sheffield.Proved.*`. Main theorem: `Sheffield.brownianlimit` in `Proofs/FinalT1.lean`.
  * `Conjectures.lean`: conjectures, open problems and cited background results of the paper, as `def … : Prop` (definitions of statements, not theorems; nothing is assumed or proved about them).
  * `All.lean`: imports everything (single entry point; `SheffieldHamburger.lean` imports it).
* `tools/theorem_names.txt`: the 133 theorems with the file and line where each is stated and proved. `tools/verify.lean`: prints their types to `SheffieldHamburger/types_after.txt` and checks their axioms; it also checks the further headline theorems listed in `tools/extra_theorem_names.txt` (bijection on isomorphism classes, global T1 and R1), types in `types_extra.txt`. `types_before.txt` holds the types dumped from the reviewed statements before the final restructuring (identical to `types_after.txt`).
* `blueprint.md`, `hard_plans.md`, `survey.md`: planning documents (theorem dependency graph, repaired proof plans, Mathlib survey).
* `source/hamburger.tex`: the paper's LaTeX source. `PROGRESS_LOG.md`: history of the run.

## Build
```
cd SheffieldHamburger
lake exe cache get      # download prebuilt Mathlib (several GB)
lake build              # builds all modules; slow and memory hungry (use nice, one job)
lake env lean ../tools/verify.lean   # types + axioms of the 133 theorems
```
Note: `lake env lean` does not build dependencies; use `lake build` first, or `tools/assemble.sh`.
Note: `lc.sh` and `tools/*.sh` contain absolute paths from the original machine; adjust before reuse.

Workflow followed Scott Armstrong's autoformalization blog post (orchestrator + subagents); proofs were written by Claude (Opus and Sonnet) and independently re-compiled and axiom-checked.

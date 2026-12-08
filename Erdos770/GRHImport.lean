import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# GRH import — hypothesis statements with provenance (NOT proved here)

This file states, as plain `Prop` definitions, the two GRH theorems whose Lean
proofs live in `lsernau/grh-lean`, `grh-compact/src/Main.lean` (verified live
2026-12-08 by the coordinator; toolchain `leanprover/lean4:v4.35.0`, Mathlib rev
`56a005855ea17e0b0958f73ec801ae140b0a1679`):

```lean
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.grh
theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh
theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh
```

Nothing in this file is claimed as proved. The definitions below are the
*hypotheses* that the conditional theorems in `Solution.lean` take as arguments.
The unconditional discharge — replacing a hypothesis argument by the actual
import of `LFunction_ne_zero_of_half_lt_re` / `LFunction_eq_zero_re` /
`riemannHypothesis` from `lsernau/grh-lean` — is an explicit open TODO
(see `Solution.lean`, `erdos_770_iii_unconditional`). This package does NOT
depend on `grh-lean` yet: adding that dependency (and resolving the toolchain
question — grh-compact pins `v4.35.0`, this package pins `v4.35.0-rc2`) is
outstanding work, not something done here.

Scope: Dirichlet `L`-functions only (and `ζ` as the principal-character case).
No Dedekind/Hecke/automorphic hypothesis is used anywhere in the 770 argument.
-/

namespace Erdos770

/-- No Dirichlet `L`-function vanishes in `Re s > 1/2` (except the `s = 1` pole
for the principal character). Copied from `lsernau/grh-lean`,
`grh-compact/src/Main.lean` (as recorded in `README.md` §3). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- Every zero of every Dirichlet `L`-function with `0 < Re s < 1` lies on
`Re s = 1/2`. This is the reading of `DirichletLZerosOnLine` given on the L293
proof page (§4, "Its three hypotheses and their discharge"); the exact
definition text in `grh-compact/src/Main.lean` is to be confirmed verbatim when
the import is wired up. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

end Erdos770

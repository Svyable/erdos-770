import Mathlib
import Challenge
import Erdos770.Basic
import Erdos770.GRHImport

/-!
# Solution skeleton — Erdős 770, part (iii), via L293

This file is a PROOF SKELETON, not a proof. Exactly one lemma in the package
is proved (`Erdos770.prime_dvd_D_gt`, in `Erdos770/Basic.lean`); its Lean
check was attempted in this session but did not complete before the report
(see `STATUS.md` — do not cite it as Lean-checked until that check lands).
Every other declaration below is `sorry`-marked with a precise statement of
the gap and its literature source. Nothing here should be read as proved.

## Route

The L293 route (erdosproblems.ai,
`wiki/theory/integer_sequences/L293_collective_gcd_threshold_polylog_bound`,
proof `_proof`, whole-claim review 2026-11-25, verdict refutation-failed):
for every real `A > 4` there is `n₀(A)` with
`P n ≤ h n ≤ max (P n) ⌊A (log n)²⌋` for `n ≥ n₀(A)`, hence part (iii).
The analytic input is Theorem 1.1(2) of Lamzouri–Li–Soundararajan,
*Math. Comp.* 84 (2015), 2391–2412 (arXiv:1309.3595), proved under GRH;
§4 of the L293 proof discharges that GRH from the two Lean theorems in
`Erdos770/GRHImport.lean` plus `RiemannHypothesis`.

The weaker Plasma AI / Dr Vengy `(log n)^8` route (QRH, `Re s > 7/8`) is the
fallback if the LLS input proves too expensive to formalize: its analytic step
is a smoothed explicit formula argument (Martin, Lemma 6, arXiv:math/9807104)
that is also not in Mathlib. The L293 route is pursued first because its
analytic input is a single refereed theorem with an exact statement.

## Gap map (each gap is one `sorry` below)

- `P_le_h` — L293 §1. Elementary (Fermat). Mathlib has the Fermat input.
- `subgroup_card_le` — L293 §3.1. Elementary group theory (cyclic `F_qˣ`).
- `LLS_Thm_1_1_part2` — the analytic input itself, as a hypothesis `Prop`.
  Formalizing it from GRH is THE hard gap: it needs the explicit formula for
  `ψ(x, χ)` / smoothed character sums under GRH (LLS §2–§3.2, Lemmas 2.1–2.4),
  none of which is in Mathlib.
- `log_q_gt_sqrt` — L293 §4.1. Short deduction from the LLS input.
- `choose_lower_pow` — L293 §5. Elementary binomial estimate.
- `counting_forces_full` — L293 §5.3. The product count; needs (C2), a
  `π(M) ≥ M / (2 log M)` lower bound, derivable from Mathlib's Chebyshev
  bound (`Chebyshev.pi_ge`), plus real-analysis limit work for (C4).
- `h_le_max` — L293 §6.1. Assembly of the above.
- `iii_of_bound` — L293 §7. Real analysis: `(log n)² / n ^ ε → 0`.
- `erdos_770_iii_of_lls`, `erdos_770_iii_of_GRH` — assembly + GRH discharge
  of the LLS input (explicit formula; the hard gap again).
- `erdos_770_iii_unconditional` — discharge of the GRH hypotheses by importing
  `lsernau/grh-lean` (`LFunction_ne_zero_of_half_lt_re`,
  `LFunction_eq_zero_re`, `riemannHypothesis`). Blocked on wiring the
  dependency, not on mathematics.
-/

namespace Erdos770

/-- L293 §1: `P n ≤ h n` for every `n ≥ 2`. Fermat's little theorem:
if `p = P n` and `M' < p`, then `p ∣ k ^ n - 1` for every `2 ≤ k ≤ M'`,
so `D n M' ≥ p > 1`.

Written proof (not yet Lean-checked). Let `p = P n` and
`S = {M' | 2 ≤ M' ∧ D n M' = 1}`, so `h n = sInf S`.
(i) `S` is nonempty: `D_n_add_one` below gives `n + 1 ∈ S`.
(ii) `p` is a lower bound of `S`: take `M' ∈ S` and suppose `M' < p`.
For every `a` with `2 ≤ a ≤ M'` we have `a < p`, hence `gcd a p = 1`;
by Fermat `a ^ (p - 1) ≡ 1 [MOD p]`, and `p - 1 ∣ n` by definition of
`P`, so `a ^ n ≡ 1 [MOD p]`, i.e. `p ∣ a ^ n - 1`. Hence
`p ∣ D n M' = 1`, contradicting `p ≥ 2`.
So `M' ≥ p` for all `M' ∈ S`, and `p ≤ sInf S = h n` by
`Nat.le_sInf` (nonempty case). The Fermat step uses
`ZMod.pow_card_sub_one_eq_one`; the `p - 1 ∣ n` step is the definition
of `P` (via `sSup` of `{p | p.Prime ∧ p - 1 ∣ n}` — note `P n` needs
its defining property `P n ∈ {p | p.Prime ∧ p - 1 ∣ n}` proved from
`Nat.sSup_mem` + finiteness of the set, a small step of its own). -/
theorem P_le_h {n : ℕ} (hn : 2 ≤ n) : P n ≤ h n := by
  sorry

/-- Nonemptiness of the defining set of `h`: `D n (n + 1) = 1`.
Written proof (not yet Lean-checked). Suppose a prime `q ∣ D n (n + 1)`.
By `Erdos770.prime_dvd_D_gt`, `q > n + 1`, so the residues
`1, 2, …, n + 1` mod `q` are `n + 1` distinct elements of
`ker (x ↦ x ^ n)` in `F_qˣ` (each `a ^ n ≡ 1 [MOD q]`, for `a = 1`
trivially and for `2 ≤ a ≤ n + 1` because `q ∣ D n (n + 1)`).
But `|ker| = gcd (n, q - 1) ≤ n` by `subgroup_card_le` — contradiction.
Hence no prime divides `D n (n + 1)`, so it is `1`. -/
theorem D_n_add_one {n : ℕ} (hn : 1 ≤ n) : D n (n + 1) = 1 := by
  sorry

/-- L293 §3.1: the kernel `H = {x ∈ F_qˣ : x ^ n = 1}` has
`|H| = gcd(n, q - 1) ≤ n`. `F_qˣ` is cyclic
(`IsCyclic (ZMod q)ˣ` is in Mathlib for finite fields); in a cyclic group of
order `m` the equation `x ^ n = 1` has exactly `gcd(n, m)` solutions.

Written proof (not yet Lean-checked). Take a generator `g` of `(ZMod q)ˣ`
(`IsCyclic.exists_generator`). Every `x` is `g ^ k` for a unique
`k ∈ Finset.range (q - 1)`; `x ^ n = 1` iff `(q - 1) ∣ k * n` iff
`(q - 1) / gcd (n, q - 1) ∣ k`. The admissible `k` in `range (q - 1)` are
exactly the multiples of `(q - 1) / gcd (n, q - 1)`, of which there are
`gcd (n, q - 1) ≤ n`. The counting is over the subtype
`{x : (ZMod q)ˣ // x ^ n = 1}`; the bijection `k ↦ g ^ k` needs the
generator's order to be `q - 1` (`ZMod.card_units_eq_totient` /
`orderOf` of the generator). -/
theorem subgroup_card_le {q n : ℕ} (hq : q.Prime) :
    Fintype.card {x : (ZMod q)ˣ // x ^ n = 1} ≤ n := by
  sorry

/-- Lamzouri–Li–Soundararajan, *Conditional bounds for the least quadratic
non-residue and related problems*, Math. Comp. 84 (2015), no. 295, 2391–2412,
Theorem 1.1(2) (arXiv:1309.3595v1/v3, §1.1; journal version not compared;
corrigendum Math. Comp. 86 (2017), 2551–2554, corrects Lemma 6.1, which affects
Theorems 1.2–1.3 but, per v3, not Theorem 1.1).

Under GRH: for `q ≥ 3000` and `H` a proper subgroup of `(ZMod q)ˣ`, if no
prime below `(log q)²` divides `q`, some prime `ℓ ≤ (log q)²` lies outside `H`
("lying in `H`" = its residue mod `q` is in `H`; here phrased as: every unit
with residue `ℓ` is outside `H`).

This is stated as a hypothesis `Prop`, NOT as a theorem: its proof from GRH
(the explicit formula, LLS §2–§3.2, Lemmas 2.1–2.4) is the hard gap of this
package and is not in Mathlib. -/
def LLS_Thm_1_1_part2 : Prop :=
  ∀ (q : ℕ) (H : Subgroup (ZMod q)ˣ),
    3000 ≤ q → H ≠ ⊤ →
    (∀ p : ℕ, p.Prime → (p : ℝ) < (Real.log q) ^ 2 → ¬ p ∣ q) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℝ) ≤ (Real.log q) ^ 2 ∧
      ∀ u : (ZMod q)ˣ, (u : ZMod q) = (ℓ : ZMod q) → u ∉ H

/-- L293 §4.1: with `M' ≥ 3000`, `q ∣ D n M'`, and `H = ker(x ↦ x ^ n)`
proper, the LLS input gives a prime `ℓ ≤ (log q)²` outside `H`; since
`ℓ ≤ M'` would put it in `H` (L293 §3.2), `ℓ > M'`, hence
`log q > √M'`, i.e. `q > e ^ √M'`.

Written proof (not yet Lean-checked). Apply `hLLS` to `q`, `H`: need the
hypothesis "no prime below `(log q)²` divides `q`" — here `q` is itself
prime (add a `hq : q.Prime` hypothesis at use site; the only prime
dividing `q` is `q`, and `q > M' ≥ 3000` while `(log q)² < q` for
`q ≥ 3000`, so no prime below `(log q)²` divides `q`). Get a prime
`ℓ ≤ (log q)²` with every unit of residue `ℓ` outside `H`. If `ℓ ≤ M'`
then `ℓ ∈ Finset.Icc 2 M'` (as `ℓ ≥ 2`), so `q ∣ ℓ ^ n - 1` by
`Finset.gcd_dvd` on `hqD`, i.e. the unit `(ℓ : ZMod q)ˣ` satisfies
`x ^ n = 1`, i.e. it lies in `H` by `hHker` — contradiction. Hence
`ℓ > M'`, so `(log q)² ≥ ℓ > M'` and `log q > Real.sqrt M'`
(`Real.lt_sqrt` / `Real.sqrt_lt_sqrt`, using `0 ≤ Real.log q` from
`q ≥ 3000`). -/
theorem log_q_gt_sqrt {n M' q : ℕ} (hLLS : LLS_Thm_1_1_part2)
    (hM : 3000 ≤ M') (hqD : q ∣ D n M')
    (H : Subgroup (ZMod q)ˣ) (hHker : ∀ x : (ZMod q)ˣ, x ∈ H ↔ x ^ n = 1)
    (hH : H ≠ ⊤) :
    Real.sqrt M' < Real.log q := by
  sorry

/-- L293 §5, counting step: `(N / r) ^ r ≤ Nat.choose N r` for `1 ≤ r ≤ N`.
Proved in L293 via `∏_{i<r} (N - i) / (r - i) ≥ (N / r) ^ r`. Elementary;
no such lower bound is a named Mathlib lemma (see `STATUS.md`).

Written proof (not yet Lean-checked). Work in `ℝ`:
`Nat.choose N r = ∏_{i ∈ range r} (N - i) / (r - i)` — via
`Nat.descFactorial_eq_factorial_mul_choose` (`N.descFactorial r = r ! *
Nat.choose N r`) and `Nat.descFactorial` as the product
`∏_{i ∈ range r} (N - i)`, with `r ! = ∏_{i ∈ range r} (r - i)`
(`Finset.prod_range_sub` style / reverse product). Each factor satisfies
`(N - i) / (r - i) ≥ N / r` for `i < r`: cross-multiplying (all terms
nonneg, `r - i > 0`), `r * (N - i) ≥ N * (r - i)` iff `N * i ≥ r * i`
iff `N ≥ i`, true since `i < r ≤ N`. Hence the product is `≥ (N / r) ^ r`
(`Finset.prod_le_prod` / `pow_le_pow_left₀` over the constant product).
Cast back to `ℕ` via `Nat.cast_le`. -/
theorem choose_lower_pow {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    ((N : ℝ) / r) ^ r ≤ Nat.choose N r := by
  sorry

/-- L293 §5.3 + §6: let `A > 4`, `M = ⌊A (log n)²⌋`, `M ≥ 3000`. If a prime
`q ∣ D n M` then `q ≤ P n`. Proof: if `H ≠ F_qˣ`, `log_q_gt_sqrt` gives
`q > e ^ √M`, while the products of `r = ⌊√M / log M⌋` distinct primes `≤ M`
are `≥ (√M / 2) ^ r > n` distinct elements of `H` (using `choose_lower_pow`
and the conditions (C1)–(C4) of L293 §5), against `|H| ≤ n`. So `H = F_qˣ`,
`q - 1 ∣ n`, and `q ≤ P n` by definition of `P`. -/
theorem counting_forces_full {n : ℕ} (hn : 2 ≤ n) (hLLS : LLS_Thm_1_1_part2)
    {A : ℝ} (hA : 4 < A) {M : ℕ} (hM : 3000 ≤ M)
    (hC2 : (M : ℝ) / (2 * Real.log M) ≤ Nat.primeCounting M)
    (hC4 : Real.log n < (Real.sqrt M / Real.log M - 1) * Real.log (Real.sqrt M / 2))
    {q : ℕ} (hqD : q ∣ D n M) : q ≤ P n := by
  sorry

/-- L293 (6.1): for every `A > 4` there is `n₀(A)` such that
`P n ≤ h n ≤ max (P n) ⌊A (log n)²⌋` for all `n ≥ n₀(A)`. Assembly of
`P_le_h`, `counting_forces_full` (applied at `M* = max (P n) M`, using
`D` antitone, L293 (0.1)), and the eventual truth of (C1)–(C4). -/
theorem h_le_max {A : ℝ} (hA : 4 < A) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      P n ≤ h n ∧ h n ≤ max (P n) ⌊A * (Real.log n) ^ 2⌋₊ := by
  sorry

/-- L293 §7: the bound implies part (iii). Pure real analysis:
`(log n)² / n ^ ε → 0`, so for `n` large, `5 (log n)² < n ^ ε`, and with
`A = 5` the max in `h_le_max` is `P n`. -/
theorem iii_of_bound
    (hbound : ∀ A : ℝ, 4 < A → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      P n ≤ h n ∧ h n ≤ max (P n) ⌊A * (Real.log n) ^ 2⌋₊) :
    erdos_770.parts.iii := by
  sorry

/-- Part (iii) assuming the LLS input as a hypothesis. -/
theorem erdos_770_iii_of_lls (hLLS : LLS_Thm_1_1_part2) :
    erdos_770.parts.iii := by
  sorry

/-- Part (iii) assuming GRH for Dirichlet `L`-functions (both forms) and RH
for `ζ`, as stated in `Erdos770/GRHImport.lean` / Mathlib's
`RiemannHypothesis`.
GAP: deriving `LLS_Thm_1_1_part2` from these hypotheses is the formalization
of LLS §2–§3.2 (explicit formula + zero counting, Lemmas 2.1–2.4) — the hard
analytic gap, not in Mathlib. -/
theorem erdos_770_iii_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf)
    (hZeros : DirichletLZerosOnLine) (hRH : RiemannHypothesis) :
    erdos_770.parts.iii := by
  sorry

/-- Part (iii), unconditionally.
GAP (dependency, not mathematics): discharge the three hypotheses of
`erdos_770_iii_of_GRH` by importing the theorems `LFunction_ne_zero_of_half_lt_re`,
`LFunction_eq_zero_re`, `riemannHypothesis` from `lsernau/grh-lean`
(`grh-compact/src/Main.lean`, verified live 2026-12-08). This package does not
yet depend on that repository; wiring the dependency (and the toolchain
question, grh-compact `v4.35.0` vs this package `v4.35.0-rc2`) is outstanding.
Do NOT read this declaration as proved. -/
theorem erdos_770_iii_unconditional : erdos_770.parts.iii := by
  sorry

end Erdos770

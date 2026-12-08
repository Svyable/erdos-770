# The analytic core — explicit-formula gap specification (Erdős 770(iii))

Date: 2026-12-08 (Burner 3H7). Status: **written-only specification, no Lean work**.
This file states precisely what stands between the elementary lemmas (certifiable
now) and a sorry-free proof of `erdos_770.parts.iii`, so a future burner — or a
quiet cell, or a Mathlib contributor — can attack the gap as its own project.

## 1. The gap, in one sentence

Neither the LLS route (`(log n)^2`) nor the Plasma fallback route (`(log n)^8`)
can be completed in Lean today, because **Mathlib has no explicit formula for
`ψ(x, χ)` or smoothed character sums under GRH** — and both routes need one.

## 2. What the LLS route needs (Lamzouri–Li–Soundararajan, Math. Comp. 84 (2015), 2391–2412; arXiv:1309.3595v3)

`LLS_Thm_1_1_part2` (stated as a hypothesis `Prop` in `Solution.lean`) is proved
in LLS §2–§3.2 from the following ingredients, none of which is in Mathlib
(checked against Mathlib rev `v4.35.0-rc2`, see `STATUS.md` inventory):

1. **Explicit formula for `ψ(x, χ)` under GRH.** For primitive `χ` mod `q`,
   a smoothed prime sum `∑ Λ(n) χ(n) φ(n/x)` equals a main term minus a sum
   over zeros `∑_ρ φ̂(ρ)` plus archimedean terms. Under GRH every `ρ` has
   `Re ρ = 1/2`, so the zero sum is `≪ x^{1/2} (log qx)^2` (LLS Lemma 2.1
   shape). Mathlib has: Dirichlet `L`-function analytic continuation
   (`Mathlib/NumberTheory/LSeries/DirichletContinuation.lean`), nonvanishing
   at `Re s = 1` (`Nonvanishing.lean`). Mathlib does NOT have: the functional
   equation in usable form (VERIFY — not checked in this session), Perron
   inversion, or any explicit formula. **This is the foundation; everything
   else sits on it.**
2. **Zero counting `N(T, χ) ≪ T log (qT)`.** Needed to bound the zero sum
   after truncating at height `T`. Missing from Mathlib entirely (no
   `N(T, χ)`, no zero-density results for Dirichlet `L`).
3. **Smoothed character-sum bounds (LLS Lemmas 2.1–2.4).** Bach-style
   estimates: `∑_{n ≤ x} Λ(n) χ(n) w(n/x)` with explicit constants, and the
   passage from "all small primes are in `H`" to a contradiction via the
   character `χ` trivial on `H` but nontrivial on `(ZMod q)ˣ`. Missing.
4. **The §3.2 deduction.** From (1)–(3): if no prime below `(log q)²`
   divides `q` and `H` is a proper subgroup, some prime `ℓ ≤ (log q)²` lies
   outside `H`. This is the only step that is "just" assembly once (1)–(3)
   exist; it is the content of `log_q_gt_sqrt` downstream.

Estimated scale: the explicit formula + zero counting alone is a
multi-thousand-line analytic-number-theory formalization (comparable to the
existing Mathlib PNT/Chebyshev development, larger). **Not a single-burner
sprint; treat as a standalone project with its own scaffold.**

## 3. What the Plasma fallback route needs (and why pivoting does NOT remove the blocker)

The `(log n)^8` route (Plasma AI 12 Oct 2026; Dr Vengy Zenodo 24 Oct 2026)
assumes QRH — no Dirichlet zero in `Re s > 7/8` — and derives a prime
`ℓ ≤ C₀ (log r)^8` outside a proper subgroup via the **smoothed explicit
formula** (Martin, Lemma 6, arXiv:math/9807104; Montgomery–Vaughan Thm 13.12
type argument). The import discharges QRH with slack (`(7/8, ∞) ⊂ (1/2, ∞)`),
so the hypothesis is the easy part. The formalization burden is:

- the same explicit formula (item 1 above), in smoothed form;
- the same zero counting (item 2), with the weaker zero-free region
  (`Re s > 7/8` instead of `Re s = 1/2`) giving a weaker error term
  (`x^{7/8}` in place of `x^{1/2}`) — this is where the `8` in `(log n)^8`
  comes from, and it is the ONLY saving: the fallback avoids the LLS
  Lemmas 2.1–2.4 refinement and the `(log q)²` sharpness, but **it does not
  avoid the explicit formula**.

**Verdict: do NOT pivot to the fallback expecting an easier formalization.**
The fallback is easier mathematics (weaker constants, cruder bounds) but the
same missing Mathlib foundation. Pivoting changes the target bound from
`(log n)²` to `(log n)^8` and saves maybe 20–30% of the analytic work; the
explicit-formula core — the blocker — is identical. If the explicit formula
is ever formalized, do the LLS route (stronger bound, refereed input) first.

## 4. What IS certifiable now (conditional on the LLS hypothesis)

Everything except the analytic input, in dependency order:

1. `Erdos770.prime_dvd_D_gt` — written with complete proof; Lean check
   starved on the loaded cell (see `STATUS.md` attempt log). Retry on a
   quiet cell.
2. `P_le_h` — written proof sketched in `Solution.lean` (Fermat + `P - 1 ∣ n`
   + `D_n_add_one` nonemptiness). Needs `D_n_add_one` (also sketched).
3. `subgroup_card_le` — written proof sketched (generator argument).
4. `choose_lower_pow` — written proof sketched (product argument).
5. `log_q_gt_sqrt` — written proof sketched (LLS input + §3.2 contradiction).
6. `counting_forces_full`, `h_le_max`, `iii_of_bound` — assembly; sketches
   in `Solution.lean`; (C2) via `Chebyshev.pi_ge` (exists in Mathlib).
7. `erdos_770_iii_of_lls` — assembly of (1)–(6) under the LLS hypothesis.
   This is the honest shippable milestone: **part (iii) proved from an
   explicit, precisely stated analytic hypothesis**, with every other step
   Lean-checked. It is not the unconditional proof, and must be labeled so.
8. `erdos_770_iii_of_GRH` — needs the explicit formula (gap §2).
9. `erdos_770_iii_unconditional` — needs (8) + wiring the `lsernau/grh-lean`
   dependency (toolchain: grh-compact pins `v4.35.0`, this package `v4.35.0-rc2`;
   the original Alpöge archive is `v4.33.1`, matching formal-conjectures —
   unverified alignment path).

## 5. Recommended sequencing

1. Certify the elementary lemmas (items 4.1–4.7) on a quiet cell or via CI —
   this is the work available now, and it is real progress: it reduces the
   problem to exactly one precisely stated analytic hypothesis.
2. Open the explicit formula as its own Mathlib-side project (scaffold +
   literature decomposition), not as a sub-step of 770 — it also unblocks
   #985 (Bach Lemma 2.1), #695 (least prime in AP), and #462 (Chirre–Hagen).
   One foundation, four targets.
3. Only then return to `erdos_770_iii_of_GRH` / `..._unconditional`.

## 6. Race note

No competitor has the analytic core either. Enamakel's `senamakel/erdos-770`
(updated 2026-11-26) carries 8–15 `native_decide` axioms on its unconditional
theorems — i.e. it also has not formalized the analytic input; it computed
finite checks instead. The first sorry-free, axiom-clean proof still requires
the explicit formula, for everyone.

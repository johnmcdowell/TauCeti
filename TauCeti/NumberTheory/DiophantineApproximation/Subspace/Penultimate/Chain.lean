/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Exceptional
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.FormCount
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Penultimate.KeyInequality
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Penultimate.Nonvanishing

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# No long chains of hyperplane approximation spans of large height

Let `K` be a number field, `L v` a system of linear forms on `ι → K` linearly independent at every
infinite place and every place of `S₀`, with at most `card ι · s` distinct forms, and `c` exponents
with `approxWeight S₀ c ≤ -ε` and absolute weight at most `A`. Fix a chain length `m + 1`, and
`η`, `σ` with

```text
4 log (2 card ι s) < card ι (card ι + 1) η² (m + 1),   4 card ι (card ι - 1) η A ≤ ε,
0 < σ ≤ 1 / 2,   4 σ ^ (1 / 2 ^ m) < η.
```

Then above some level there is no chain of `m + 1` levels `Q h`, with `log Q` growing by the
factor `2 / σ` from one level to the next, at which the spans `V(Q h)` of the approximation
domains are hyperplanes of height at least `α log Q h - C₅`
(`TauCeti.NumberField.exists_not_exists_chain_le_relativeSubspaceLogHeight`), whatever `α > 0`
and `C₅`. By the bounds on the heights of hyperplane spans, every hyperplane span at a large level
other than one exceptional subspace `W₀` has such a height, so no such chain avoids `W₀`
(`TauCeti.NumberField.exists_ne_top_not_exists_chain_approxSpan`). The chain length and the
ratio depend on `c` only through `ε` and `A` and on the forms only through `card ι` and `s`, not
on the number of places.

This is the contradiction of the penultimate-minimum theorem (Bombieri–Gubler, Theorem 7.5.13,
Steps IV–VI). Given a chain, choose a large `D` and the multidegree `d h = ⌈D / log Q h⌉`, so that
`D ≤ d h log Q h ≤ D + log Q h` and `d (h + 1) ≤ σ d h`. Siegel's lemma, the generalized Roth lemma
and Evertse's grid lemma give a polynomial `R` of small height with coefficients in the band
`|∑ h, J (h, i) / d h - (m + 1) / card ι| ≤ 2 (m + 1) (card ι - 1) η` at every place, not vanishing
at a point built from bases of the `V(Q h)` drawn from the domains
(`TauCeti.NumberField.exists_isMultiHomogeneous_eval_sum_intCast_mul_ne_zero`). The product formula
then bounds the value of `R` there
(`TauCeti.NumberField.exists_forall_zero_le_logHeight_add`), and the bound is negative for large
`D` because the weight is negative.

## Main results

* `TauCeti.NumberField.exists_not_exists_chain_le_relativeSubspaceLogHeight`: no long chain of
  hyperplane spans of large height.
* `TauCeti.NumberField.exists_ne_top_not_exists_chain_approxSpan`: no long chain of hyperplane
  spans other than the exceptional subspace.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Theorem 7.5.13, Steps IV–VI.
* J.-H. Evertse, *An improvement of the quantitative Subspace theorem*, Compos. Math. **101**
  (1996), §7.
-/

public section

open Finset Module NumberField Submodule

namespace TauCeti.NumberField

/-- **The multidegree along a chain of levels.** For `a h ≥ q₀ > 0` growing by the factor `2 / σ`
and every lower bound `B`, there is `D ≥ B` such that `d h = ⌈D / a h⌉` satisfies
`D₀ ≤ d h`, `d (h + 1) ≤ σ d h`, `D ≤ d h · a h ≤ D + a h` and
`∑ h, d h ≤ M (D / q₀ + 1)`. -/
private theorem exists_degrees_of_chain {M : ℕ} {a : Fin M → ℝ} {q₀ : ℝ} (hq₀ : 0 < q₀)
    (ha : ∀ h, q₀ ≤ a h) {σ : ℝ} (hσ : 0 < σ)
    (hchain : ∀ h h' : Fin M, (h' : ℕ) = h + 1 → 2 / σ * a h ≤ a h') (D₀ : ℕ) (B : ℝ) :
    ∃ D : ℝ, ∃ d : Fin M → ℕ, B ≤ D ∧ 0 ≤ D ∧ (∀ h, D₀ ≤ d h) ∧
      (∀ h h' : Fin M, (h' : ℕ) = h + 1 → (d h' : ℝ) ≤ σ * d h) ∧
      (∀ h, D ≤ d h * a h ∧ d h * a h ≤ D + a h) ∧ ∑ h, (d h : ℝ) ≤ M * (D / q₀ + 1) := by
  have ha₀ (h : Fin M) : 0 < a h := hq₀.trans_le (ha h)
  set T := ∑ h, a h
  have hT0 : 0 ≤ T := sum_nonneg fun h _ ↦ (ha₀ h).le
  have hT (h : Fin M) : a h ≤ T := single_le_sum (fun h _ ↦ (ha₀ h).le) (mem_univ h)
  have hσ' : 0 ≤ 2 / σ := by positivity
  set D := max B 0 + D₀ * T + 2 / σ * T
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hD₀T : 0 ≤ (D₀ : ℝ) * T := by positivity
  have hσT : 0 ≤ 2 / σ * T := by positivity
  have hD : 0 ≤ D := by positivity
  have hdiv (h : Fin M) : 0 ≤ D / a h := div_nonneg hD (ha₀ h).le
  have hceil (h : Fin M) : (⌈D / a h⌉₊ : ℝ) < D / a h + 1 := Nat.ceil_lt_add_one (hdiv h)
  refine ⟨D, fun h ↦ ⌈D / a h⌉₊, by linarith [le_max_left B 0], hD, fun h ↦ ?_,
    fun h h' hh' ↦ ?_, fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · -- `D ≥ D₀ T ≥ D₀ a h`.
    have h1 : (D₀ : ℝ) * a h ≤ D₀ * T := mul_le_mul_of_nonneg_left (hT h) (Nat.cast_nonneg _)
    have h2 : (D₀ : ℝ) ≤ D / a h := by
      rw [le_div_iff₀ (ha₀ h)]
      linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  · -- `d h' < D / a h' + 1 ≤ σ (D / a h) / 2 + 1 ≤ σ (D / a h) ≤ σ d h`, since `σ D ≥ 2 a h`.
    have h1 : 2 / σ * a h ≤ D := by
      have := mul_le_mul_of_nonneg_left (hT h) hσ'
      linarith
    have h2 : 2 ≤ σ * (D / a h) := by
      have := mul_le_mul_of_nonneg_left h1 hσ.le
      rw [mul_div_assoc', le_div_iff₀ (ha₀ h)]
      field_simp at this ⊢
      linarith
    have h3 : D / a h' ≤ σ * (D / a h) / 2 := by
      calc D / a h' ≤ D / (2 / σ * a h) :=
            div_le_div_of_nonneg_left hD (by positivity [ha₀ h]) (hchain h h' hh')
        _ = σ * (D / a h) / 2 := by field_simp
    have h4 : σ * (D / a h) ≤ σ * ⌈D / a h⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hσ.le
    linarith [hceil h']
  · calc D = D / a h * a h := (div_mul_cancel₀ D (ha₀ h).ne').symm
      _ ≤ ⌈D / a h⌉₊ * a h := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (ha₀ h).le
  · calc (⌈D / a h⌉₊ : ℝ) * a h ≤ (D / a h + 1) * a h :=
          mul_le_mul_of_nonneg_right (hceil h).le (ha₀ h).le
      _ = D + a h := by rw [add_mul, div_mul_cancel₀ D (ha₀ h).ne', one_mul]
  · calc ∑ h, (⌈D / a h⌉₊ : ℝ) ≤ ∑ _h : Fin M, (D / q₀ + 1) := sum_le_sum fun h _ ↦
          (hceil h).le.trans (add_le_add_left (div_le_div_of_nonneg_left hD hq₀ (ha h)) 1)
      _ = M * (D / q₀ + 1) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The height condition along the chain.** If `∑ h, d h ≤ M (D / q₀ + 1)`, `D ≤ e a`,
`2 C₅ ≤ α a` and `4 |C| M` is at most both `α q₀` and `α D`, then `C ∑ h, d h ≤ e y` for every
`y ≥ α a - C₅`. -/
private theorem mul_le_mul_of_le_sub {s e a y D q₀ M C α C₅ : ℝ} (hα : 0 < α) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hq₀ : 0 < q₀) (hD : 0 ≤ D) (hsum : s ≤ M * (D / q₀ + 1))
    (hCq : 4 * |C| * M ≤ α * q₀) (hCD : 4 * |C| * M ≤ α * D) (hC₅ : 2 * C₅ ≤ α * a)
    (hDa : D ≤ e * a) (hy : α * a - C₅ ≤ y) : C * s ≤ e * y := by
  set r := D / q₀
  have hr : 0 ≤ r := div_nonneg hD hq₀.le
  have hrq : r * q₀ = D := div_mul_cancel₀ D hq₀.ne'
  have h1 : C * s ≤ |C| * (M * (r + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hs).trans
      (mul_le_mul_of_nonneg_left hsum (abs_nonneg C))
  have h2 : 4 * |C| * M * r ≤ α * D := by
    calc 4 * |C| * M * r ≤ α * q₀ * r := mul_le_mul_of_nonneg_right hCq hr
      _ = α * D := by rw [← hrq]; ring
  have h3 : e * (α * a) ≤ e * (2 * y) := mul_le_mul_of_nonneg_left (by linarith) he
  have h4 : α * D ≤ α * (e * a) := mul_le_mul_of_nonneg_left hDa hα.le
  linarith

/-- **The final estimate along the chain.** If `0 ≤ ℓ + s Γ + D X + A' S` with `ℓ ≤ C₃ s`,
`s ≤ M (D / q₀ + 1)`, `n X ≤ -M ε / 2`, `A' S ≤ A S`, `4 n |C₃ + Γ| ≤ ε q₀` and
`4 n (|C₃ + Γ| M + A S) < M ε D`, then we have a contradiction. -/
private theorem false_of_zero_le_add {ℓ s Γ C₃ D X A' A S M n ε q₀ : ℝ} (hn : 0 < n)
    (hs : 0 ≤ s) (hq₀ : 0 < q₀) (hD : 0 ≤ D) (hkey : 0 ≤ ℓ + s * Γ + D * X + A' * S)
    (hℓ : ℓ ≤ C₃ * s) (hsum : s ≤ M * (D / q₀ + 1)) (hX : n * X ≤ -(M * ε) / 2)
    (hAS : A' * S ≤ A * S) (hGq : 4 * n * |C₃ + Γ| ≤ ε * q₀)
    (hDlarge : 4 * n * (|C₃ + Γ| * M + A * S) < M * ε * D) : False := by
  set G := |C₃ + Γ|
  set r := D / q₀
  have hrq : r * q₀ = D := div_mul_cancel₀ D hq₀.ne'
  have hM : 0 ≤ M := by
    by_contra! hM
    have : M * (D / q₀ + 1) < 0 := mul_neg_of_neg_of_pos hM (by positivity)
    linarith
  have h1 : ℓ + s * Γ ≤ G * (M * (r + 1)) := by
    have := (mul_le_mul_of_nonneg_right (le_abs_self (C₃ + Γ)) hs).trans
      (mul_le_mul_of_nonneg_left hsum (abs_nonneg (C₃ + Γ)))
    linarith
  have h2 : 4 * n * G * (M * r) ≤ M * ε * D := by
    calc 4 * n * G * (M * r) ≤ ε * q₀ * (M * r) := mul_le_mul_of_nonneg_right hGq (by positivity)
      _ = M * ε * D := by rw [← hrq]; ring
  have h3 : n * (ℓ + s * Γ) ≤ n * (G * (M * (r + 1))) := mul_le_mul_of_nonneg_left h1 hn.le
  have h4 : D * (n * X) ≤ D * (-(M * ε) / 2) := mul_le_mul_of_nonneg_left hX hD
  have h5 : n * (A' * S) ≤ n * (A * S) := mul_le_mul_of_nonneg_left hAS hn.le
  have h6 := mul_nonneg hn.le hkey
  linarith

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

/-- The rows of the matrices of the forms of a system at the infinite places and the places of
`S₀` lie in a finite set with at most `formCount S₀ L` elements. -/
private theorem exists_finset_card_le_formCount_toMatrix'_pi_mem [DecidableEq ι]
    (S₀ : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) :
    ∃ F : Finset (ι → K), #F ≤ formCount S₀ L ∧
      (∀ (v : InfinitePlace K) (i : ι), LinearMap.toMatrix' (LinearMap.pi (L v.val)) i ∈ F) ∧
      ∀ v ∈ S₀, ∀ i : ι, LinearMap.toMatrix' (LinearMap.pi (L v.val)) i ∈ F := by
  classical
  set g := Sum.elim (fun p : InfinitePlace K × ι ↦ L p.1.val p.2)
    fun p : S₀ × ι ↦ L p.1.val.val p.2
  set row : Dual K (ι → K) → ι → K := fun l j ↦ l (Pi.single j 1)
  have hrow (l : ι → Dual K (ι → K)) (i : ι) :
      LinearMap.toMatrix' (LinearMap.pi l) i = row (l i) := by
    ext j
    simp [row, LinearMap.toMatrix'_apply]
  refine ⟨(univ.image g).image row, ?_, fun v i ↦ ?_, fun v hv i ↦ ?_⟩
  · rw [formCount_def, formSet_eq_range, ← Set.image_univ, ← coe_univ, ← coe_image,
      Set.ncard_coe_finset]
    exact card_image_le
  · rw [hrow]
    exact mem_image_of_mem row (mem_image_of_mem g (mem_univ (Sum.inl (v, i))))
  · rw [hrow]
    exact mem_image_of_mem row (mem_image_of_mem g
      (mem_univ (Sum.inr ((⟨v, hv⟩ : S₀), i) : InfinitePlace K × ι ⊕ S₀ × ι)))

/-- A hyperplane span of an approximation domain has a basis of `card ι - 1` points of the
domain. -/
private theorem exists_linearIndependent_approxDomain_of_finrank_add_one
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ}
    (hV : finrank K (approxSpan S₀ L c Q) + 1 = Fintype.card ι) :
    ∃ y : Fin (Fintype.card ι - 1) → ι → K, (∀ a, y a ∈ approxDomain S₀ L c Q) ∧
      span K (Set.range y) = approxSpan S₀ L c Q := by
  obtain ⟨f, hf, hspan, -⟩ := exists_fun_fin_finrank_span_eq K (approxDomain S₀ L c Q)
  have hcard : finrank K (span K (approxDomain S₀ L c Q)) = Fintype.card ι - 1 := by
    rw [← approxSpan_eq_span]
    omega
  refine ⟨f ∘ finCongr hcard.symm, fun a ↦ hf _, ?_⟩
  rw [(finCongr hcard.symm).surjective.range_comp, hspan, approxSpan_eq_span]

variable [LinearOrder ι]

/-- **No long chain of hyperplane approximation spans of large height** (Bombieri–Gubler,
Theorem 7.5.13, Steps IV–VI). Let the forms `L v` be linearly independent at every infinite place
and every place of `S₀`, and let `approxWeight S₀ c ≤ -ε` and `approxAbsWeight S₀ c ≤ A`. Let
`η`, `σ` and the chain length `m + 1` satisfy
`4 log (2 formCount S₀ L) < card ι (card ι + 1) η² (m + 1)`, `4 card ι (card ι - 1) η A ≤ ε`,
`0 < σ ≤ 1 / 2` and `4 σ ^ (1 / 2 ^ m) < η`. For every `α > 0` and `C₅` there is a level `q₀`
such that no `m + 1` levels `Q h ≥ 1` with `q₀ ≤ log Q h` and
`(2 / σ) log Q h ≤ log Q (h + 1)` have hyperplane spans `approxSpan S₀ L c (Q h)` of height at
least `α log Q h - C₅`. -/
theorem exists_not_exists_chain_le_relativeSubspaceLogHeight [Nontrivial ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε A : ℝ} (hε : 0 < ε) (hc : approxWeight S₀ c ≤ -ε) (hA : approxAbsWeight S₀ c ≤ A)
    {m : ℕ} {η σ : ℝ}
    (hm : 4 * Real.log (2 * formCount S₀ L) <
      Fintype.card ι * (Fintype.card ι + 1) * η ^ 2 * (m + 1))
    (hηA : 4 * Fintype.card ι * (Fintype.card ι - 1) * η * A ≤ ε)
    (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2) (hση : 4 * σ ^ ((1 : ℝ) / 2 ^ m) < η)
    {α C₅ : ℝ} (hα : 0 < α) :
    ∃ q₀ : ℝ, ¬∃ Q : Fin (m + 1) → ℝ,
      (∀ h, 1 ≤ Q h ∧ q₀ ≤ Real.log (Q h) ∧
        finrank K (approxSpan S₀ L c (Q h)) + 1 = Fintype.card ι ∧
        α * Real.log (Q h) - C₅ ≤ (approxSpan S₀ L c (Q h)).relativeSubspaceLogHeight) ∧
      ∀ i : Fin m, 2 / σ * Real.log (Q i.castSucc) ≤ Real.log (Q i.succ) := by
  -- The proof fixes the constants of the nonvanishing theorem and of the key inequality, then
  -- the level `q₀`; given a chain, it chooses the multidegree `d h = ⌈D / log Q h⌉` for a large
  -- `D`, bases of the hyperplanes drawn from the domains, and evaluates the key inequality at the
  -- grid point of the nonvanishing theorem, whose right side is negative.
  have hn : 1 < Fintype.card ι := Fintype.one_lt_card
  have hη : 0 < η := lt_of_le_of_lt (by positivity) hση
  -- The coefficient vectors of the forms, and the constants of the two halves of the argument.
  obtain ⟨F, hFcard, hFInf, hFFin⟩ := exists_finset_card_le_formCount_toMatrix'_pi_mem S₀ L
  have hmF : 4 * Real.log (2 * #F) <
      Fintype.card ι * (Fintype.card ι + 1) * η ^ 2 * ((m + 1 : ℕ) : ℝ) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by push_cast; exact hm)
    rcases (#F).eq_zero_or_pos with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, Real.log_zero]
      exact_mod_cast Real.log_natCast_nonneg (2 * formCount S₀ L)
    · exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hFcard)
  obtain ⟨C₃, C, D₀, hD₀, hP⟩ := exists_isMultiHomogeneous_eval_sum_intCast_mul_ne_zero
    (m := m + 1) (τ := Fin (Fintype.card ι - 1)) F hmF hσ₀ hσ (by simpa using hση)
  have hτ : (1 : ℝ) ≤ Fintype.card (Fin (Fintype.card ι - 1)) := by
    rw [Fintype.card_fin]
    exact_mod_cast (by omega : 1 ≤ Fintype.card ι - 1)
  have hβ : 1 ≤ (Fintype.card (Fin (Fintype.card ι - 1)) : ℝ) *
      (2 * Fintype.card (Fin (Fintype.card ι - 1)) / η + 1) :=
    one_le_mul_of_one_le_of_one_le hτ (le_add_of_nonneg_left (by positivity))
  obtain ⟨Γ, hΓ⟩ := exists_forall_zero_le_logHeight_add (κ := Fin (m + 1)) hLInf hLFin hβ
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn_def
  set M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn0 : 0 < n := by positivity
  have hM0 : 0 < M := by positivity
  refine ⟨max (max (2 * C₅ / α) (4 * |C| * M / α)) (max (4 * n * |C₃ + Γ| / ε) 1), ?_⟩
  rintro ⟨Q, hQ, hchain⟩
  set q₀ := max (max (2 * C₅ / α) (4 * |C| * M / α)) (max (4 * n * |C₃ + Γ| / ε) 1)
  have hq₀ : 0 < q₀ := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  set a : Fin (m + 1) → ℝ := fun h ↦ Real.log (Q h)
  have ha (h : Fin (m + 1)) : q₀ ≤ a h := (hQ h).2.1
  have hchain' (h h' : Fin (m + 1)) (hh' : (h' : ℕ) = h + 1) : 2 / σ * a h ≤ a h' := by
    have hlt : (h : ℕ) < m := by omega
    have e₁ : Fin.castSucc (⟨h, hlt⟩ : Fin m) = h := Fin.ext rfl
    have e₂ : Fin.succ (⟨h, hlt⟩ : Fin m) = h' := Fin.ext (by simp [hh'])
    simpa [a, e₁, e₂] using hchain ⟨h, hlt⟩
  set S := ∑ h, a h
  have hS : 0 ≤ S := sum_nonneg fun h _ ↦ hq₀.le.trans (ha h)
  -- The multidegree along the chain.
  obtain ⟨D, d, hDB, hD, hdD₀, hratio, hda, hsum⟩ := exists_degrees_of_chain hq₀ ha hσ₀ hchain'
    D₀ (max (4 * |C| * M / α) (4 * n * (|C₃ + Γ| * M + A * S) / (M * ε) + 1))
  have hsumd : 0 ≤ ∑ h, (d h : ℝ) := sum_nonneg fun h _ ↦ Nat.cast_nonneg _
  -- Bases of the hyperplanes drawn from the domains.
  choose y hyD hyspan using fun h ↦
    exists_linearIndependent_approxDomain_of_finrank_add_one (hQ h).2.2.1
  -- The polynomial of small height not vanishing at a grid point of the chain.
  have hCq : 4 * |C| * M ≤ α * q₀ := by
    have := (le_max_right _ _).trans (le_max_left _ _ : _ ≤ q₀)
    rw [div_le_iff₀ hα] at this
    linarith
  have hCD : 4 * |C| * M ≤ α * D := by
    have := (le_max_left _ _).trans hDB
    rw [div_le_iff₀ hα] at this
    linarith
  obtain ⟨R, d', z, hR, hd', hRlog, hband, hz, hne⟩ := hP d hdD₀ hratio y
    (fun h ↦ by rw [hyspan]; exact (hQ h).2.2.1) fun h ↦ by
      rw [hyspan]
      have hC₅ : 2 * C₅ ≤ α * a h := by
        have := (le_max_left _ _).trans ((le_max_left _ _).trans (ha h))
        rw [div_le_iff₀ hα] at this
        linarith
      exact mul_le_mul_of_le_sub hα (Nat.cast_nonneg _) hsumd hq₀ hD hsum hCq hCD hC₅
        (hda h).1 (hQ h).2.2.2
  -- The grid point lies in the domains, up to a constant at the infinite places.
  have hxFin (h : Fin (m + 1)) :
      (fun j ↦ ∑ a, (z h a : K) * y h a j) ∈ approxModule S₀ L c (Q h) := by
    have : (fun j ↦ ∑ a, (z h a : K) * y h a j) = ∑ a, z h a • y h a := by
      ext j
      simp [Finset.sum_apply, zsmul_eq_mul]
    rw [this]
    exact sum_mem fun a _ ↦ zsmul_mem (approxDomain_subset_approxModule (hyD h a)) _
  have hunit (l : ι → Dual K (ι → K)) (hl : LinearIndependent K l) :
      IsUnit (LinearMap.toMatrix' (LinearMap.pi l)).det := by
    rw [LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.2 hl.det_pi_ne_zero
  -- The product formula at the grid point.
  have hkey := hΓ c d d' R (M / n) (2 * M * (n - 1) * η) D Q a
    (fun h j ↦ ∑ a, (z h a : K) * y h a j) (fun h ↦ hD₀.trans_le (hdD₀ h)) hR hd'
    (fun v ↦ hband _ (hunit _ (hLInf v)) (hFInf v))
    (fun v hv ↦ hband _ (hunit _ (hLFin v hv)) (hFFin v hv))
    hD (fun h ↦ zero_lt_one.trans_le (hQ h).1) hda
    (fun v h i ↦ apply_sum_intCast_mul_le (hyD h) (hz h) v i) hxFin hne
  -- The bound is negative for large `D`, since the weight is negative.
  have hW : n * (M / n * approxWeight S₀ c + 2 * M * (n - 1) * η * approxAbsWeight S₀ c) ≤
      -(M * ε) / 2 := by
    have h1 : n * (M / n) = M := mul_div_cancel₀ M hn0.ne'
    have h2 : 0 ≤ 2 * M * (n - 1) * η := by
      have : (1 : ℝ) ≤ n := by simp only [hn_def]; exact_mod_cast hn.le
      have : 0 ≤ n - 1 := by linarith
      positivity
    have h3 := mul_le_mul_of_nonneg_left hA h2
    have h4 := mul_le_mul_of_nonneg_left hc hM0.le
    have h5 := mul_le_mul_of_nonneg_left hηA (by positivity : (0 : ℝ) ≤ M / 2)
    have h6 := mul_le_mul_of_nonneg_left h3 hn0.le
    rw [mul_add, ← mul_assoc, h1]
    linarith
  have hGq : 4 * n * |C₃ + Γ| ≤ ε * q₀ := by
    have := (le_max_left _ _).trans (le_max_right _ _ : _ ≤ q₀)
    rw [div_le_iff₀ hε] at this
    linarith
  have hDlarge : 4 * n * (|C₃ + Γ| * M + A * S) < M * ε * D := by
    have h1 := (le_max_right _ _).trans hDB
    have h2 : 4 * n * (|C₃ + Γ| * M + A * S) / (M * ε) < D := by linarith
    rw [div_lt_iff₀ (mul_pos hM0 hε)] at h2
    linarith
  exact false_of_zero_le_add hn0 hsumd hq₀ hD hkey hRlog hsum hW
    (mul_le_mul_of_nonneg_right hA hS) hGq hDlarge

/-- **No long chain of hyperplane approximation spans other than the exceptional subspace**
(Bombieri–Gubler, Theorem 7.5.13, Steps IV–VI; Evertse–Schlickewei 2002, Lemmas 12.3–12.4). Under
the hypotheses of `TauCeti.NumberField.exists_not_exists_chain_le_relativeSubspaceLogHeight`,
there are a proper subspace `W₀` and a level `q₀` such that no `m + 1` levels `Q h ≥ 1` with
`q₀ ≤ log Q h` and `(2 / σ) log Q h ≤ log Q (h + 1)` have hyperplane spans
`approxSpan S₀ L c (Q h)` other than `W₀`. -/
theorem exists_ne_top_not_exists_chain_approxSpan [Nontrivial ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε A : ℝ} (hε : 0 < ε) (hc : approxWeight S₀ c ≤ -ε) (hA : approxAbsWeight S₀ c ≤ A)
    {m : ℕ} {η σ : ℝ}
    (hm : 4 * Real.log (2 * formCount S₀ L) <
      Fintype.card ι * (Fintype.card ι + 1) * η ^ 2 * (m + 1))
    (hηA : 4 * Fintype.card ι * (Fintype.card ι - 1) * η * A ≤ ε)
    (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2) (hση : 4 * σ ^ ((1 : ℝ) / 2 ^ m) < η) :
    ∃ W₀ : Submodule K (ι → K), W₀ ≠ ⊤ ∧ ∃ q₀ : ℝ, ¬∃ Q : Fin (m + 1) → ℝ,
      (∀ h, 1 ≤ Q h ∧ q₀ ≤ Real.log (Q h) ∧
        finrank K (approxSpan S₀ L c (Q h)) + 1 = Fintype.card ι ∧
        approxSpan S₀ L c (Q h) ≠ W₀) ∧
      ∀ i : Fin m, 2 / σ * Real.log (Q i.castSucc) ≤ Real.log (Q i.succ) := by
  obtain ⟨W₀, C₄, C₅, _, hW₀, -, -, -, hV⟩ :=
    exists_forall_approxSpan_eq_or_le_relativeSubspaceLogHeight_and_le hLInf hLFin c hε
      (by linarith)
  obtain ⟨q₀, hq₀⟩ := exists_not_exists_chain_le_relativeSubspaceLogHeight hLInf hLFin hε hc hA
    hm hηA hσ₀ hσ hση (α := ε / (4 * (Fintype.card (InfinitePlace K) + S₀.card))) (C₅ := C₅)
    (by positivity)
  refine ⟨W₀, hW₀, max q₀ (C₄ / ε), fun ⟨Q, hQ, hchain⟩ ↦ hq₀ ⟨Q, fun h ↦ ?_, hchain⟩⟩
  obtain ⟨hQ1, hq, hrank, hne⟩ := hQ h
  refine ⟨hQ1, (le_max_left _ _).trans hq, hrank, ?_⟩
  have := ((hV hQ1 ((le_max_right _ _).trans hq) hrank).resolve_left hne).1
  calc ε / (4 * (Fintype.card (InfinitePlace K) + S₀.card)) * Real.log (Q h) - C₅ =
        ε * Real.log (Q h) / (4 * (Fintype.card (InfinitePlace K) + S₀.card)) - C₅ := by ring
    _ ≤ _ := this

end TauCeti.NumberField

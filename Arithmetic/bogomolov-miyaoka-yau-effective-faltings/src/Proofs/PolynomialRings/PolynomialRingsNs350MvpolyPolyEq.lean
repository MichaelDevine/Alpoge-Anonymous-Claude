import Mathlib

open MvPolynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs350

variable {L : Type} [Field L]

private lemma mvpoly_poly_eq_lem_864 {F : MvPolynomial (Fin 3) L} {n : ℕ}
    (hF : F.IsHomogeneous n) (t : L) (x : Fin 3 → L) : eval (t • x) F = t ^ n * eval x F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = n := by
    have := hF (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private lemma mvpoly_poly_eq_lem_1748 : ringKrullDim (MvPolynomial (Fin 3) L) = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

private lemma polynomial_rings_le_of_mvpoly_poly_lem_44 {I : Ideal (MvPolynomial (Fin 3) L)} (hI : I ≠ ⊤) : I.height ≤ 3 := by
  have := Ideal.height_le_ringKrullDim_of_ne_top hI
  rw [mvpoly_poly_eq_lem_1748] at this
  exact WithBot.coe_le_coe.mp this

private lemma ideal_prime_le_lem_16 {A B : MvPolynomial (Fin 3) L} (h_ne_zero_hyp_1368 : A ≠ 0) (hAB : IsRelPrime A B)
    {P : Ideal (MvPolynomial (Fin 3) L)} (hP : P ∈ (Ideal.span {A, B}).minimalPrimes) :
    2 ≤ P.height := by
  have hPp : P.IsPrime := hP.1.1
  have h_eq_hyp_2550 : A ∈ P := hP.1.2 (Ideal.subset_span (by simp))
  have h_step_hyp_40716 : B ∈ P := hP.1.2 (Ideal.subset_span (by simp))
  have h_ne_hyp_200 : P ≠ ⊥ := fun h => h_ne_zero_hyp_1368 (by rw [h] at h_eq_hyp_2550; simpa using h_eq_hyp_2550)
  have h0 : P.height ≠ 0 := fun h => h_ne_hyp_200 (Ideal.height_eq_zero_iff_eq_bot.mp h)
  have h1 : P.height ≠ 1 := by
    intro h1
    obtain ⟨π, h_ideal_norm_ideal_eq_hyp_4, hπ⟩ := hPp.exists_mem_prime_of_ne_bot h_ne_hyp_200
    have h_eq_hyp_7744 := Ideal.eq_span_singleton_of_height_eq_one h1 h_ideal_norm_ideal_eq_hyp_4 hπ
    rw [h_eq_hyp_7744, Ideal.mem_span_singleton] at h_eq_hyp_2550 h_step_hyp_40716
    exact hπ.not_isUnit (hAB h_eq_hyp_2550 h_step_hyp_40716)
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hk] at hlt h0 h1
  norm_cast at hlt h0 h1
  omega

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_28 [IsAlgClosed L] {m : ℕ}
    {A B l : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m)
    (hl : l.IsHomogeneous 1) (h_ne_zero_hyp_1368 : A ≠ 0) (hAB : IsRelPrime A B)
    (hP : ∀ P ∈ (Ideal.span {A, B}).minimalPrimes, l ∉ P) (x : Fin 3 → L)
    (hx : eval x l = 0) (hxA : eval x A = 0) (hxB : eval x B = 0) : x = 0 := by
  classical
  by_contra hx0
  set J : Ideal (MvPolynomial (Fin 3) L) := Ideal.span {l, A, B} with h_log_height_sum_hyp_2
  have matrix_eq_zero_lem_168 : 3 ≤ J.height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q hQ => ?_
    have hQp : Q.IsPrime := hQ.1.1
    have h_ideal_hyp_12 : Ideal.span {A, B} ≤ Q := by
      refine Ideal.span_le.mpr fun y hy => hQ.1.2 (Ideal.subset_span ?_)
      rcases hy with rfl | rfl <;> simp
    obtain ⟨P, h_step_hyp_5310, hPQ⟩ := Ideal.exists_minimalPrimes_le h_ideal_hyp_12
    have := h_step_hyp_5310.1.1
    have h_le_hyp_7830 : l ∈ Q := hQ.1.2 (Ideal.subset_span (by simp))
    have hlt : P < Q := lt_of_le_of_ne hPQ fun h => hP P h_step_hyp_5310 (h ▸ h_le_hyp_7830)
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h2 := ideal_prime_le_lem_16 h_ne_zero_hyp_1368 hAB h_step_hyp_5310
    calc (3 : ℕ∞) = 2 + 1 := by norm_num
      _ ≤ P.height + 1 := by gcongr
      _ ≤ Q.height := h3
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let Q : L → Ideal (MvPolynomial (Fin 3) L) := fun s => vanishingIdeal L {s • x}
  have h_le_hyp_6572 : ∀ s, J ≤ Q s := by
    intro s
    refine Ideal.span_le.mpr fun y hy => ?_
    rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff]
    change eval (s • x) y = 0
    rcases hy with rfl | rfl | rfl
    · rw [mvpoly_poly_eq_lem_864 hl, hx, mul_zero]
    · rw [mvpoly_poly_eq_lem_864 hA, hxA, mul_zero]
    · rw [mvpoly_poly_eq_lem_864 hB, hxB, mul_zero]
  have artin_galois_exists_of_submodule_matrix_lem : ∀ s, Q s ∈ J.minimalPrimes := fun s =>
    Ideal.mem_minimalPrimes_of_height_le (h_le_hyp_6572 s)
      (le_trans (polynomial_rings_le_of_mvpoly_poly_lem_44 Ideal.IsPrime.ne_top') matrix_eq_zero_lem_168)
  have hinj : Function.Injective Q := by
    intro s s' hss'
    have hmem : X i - C (s * x i) ∈ Q s := by
      rw [mem_vanishingIdeal_singleton_iff]
      change eval (s • x) _ = 0
      simp
    have h_mem_hyp_2002 : X i - C (s * x i) ∈ Q s' := hss' ▸ hmem
    rw [mem_vanishingIdeal_singleton_iff] at h_mem_hyp_2002
    change eval (s' • x) _ = 0 at h_mem_hyp_2002
    simp only [map_sub, eval_X, eval_C, Pi.smul_apply, smul_eq_mul] at h_mem_hyp_2002
    have : (s' - s) * x i = 0 := by linear_combination h_mem_hyp_2002
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hi)).symm
  exact Set.infinite_range_of_injective hinj
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset (Set.range_subset_iff.mpr artin_galois_exists_of_submodule_matrix_lem))

end Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs350

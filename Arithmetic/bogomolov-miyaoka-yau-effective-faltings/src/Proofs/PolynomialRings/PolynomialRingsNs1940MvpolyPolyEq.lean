import Mathlib

open MvPolynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs1940

variable {L : Type} [Field L]

theorem mvpoly_poly_eq_lem_864 {G : MvPolynomial (Fin 3) L} {a : ℕ} (hG : G.IsHomogeneous a)
    (t : L) (x : Fin 3 → L) : eval (t • x) G = t ^ a * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hG.degree_eq_sum_deg_support hd]
  ring

theorem mvpoly_poly_eq_lem_1748 : ringKrullDim (MvPolynomial (Fin 3) L) = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

private noncomputable def mvpolyPolyDef_100 : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 0 then 0 else X i

private noncomputable def IsMvpolyPolyIdealLePred26 : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 2 then X i else 0

theorem mvpoly_poly_ideal_le_lem_26 :
    3 ≤ (vanishingIdeal L ({0} : Set (Fin 3 → L)) : Ideal (MvPolynomial (Fin 3) L)).height := by
  have hcomp : (IsMvpolyPolyIdealLePred26 (L := L)).comp mvpolyPolyDef_100 = IsMvpolyPolyIdealLePred26 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [mvpolyPolyDef_100, IsMvpolyPolyIdealLePred26]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (aeval (0 : Fin 3 → L)).comp (IsMvpolyPolyIdealLePred26 (L := L)) = aeval 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [IsMvpolyPolyIdealLePred26]
  set PolynomialRingsNs244 : Ideal (MvPolynomial (Fin 3) L) := RingHom.ker (mvpolyPolyDef_100 (L := L))
  set BinaryPolynomial : Ideal (MvPolynomial (Fin 3) L) := RingHom.ker (IsMvpolyPolyIdealLePred26 (L := L))
  have matrix_linear_le_lem_662 : (⊥ : Ideal (MvPolynomial (Fin 3) L)) < PolynomialRingsNs244 := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨bot_le, X 0, ?_, ?_⟩
    · simp [PolynomialRingsNs244, mvpolyPolyDef_100]
    · simp [X_ne_zero]
  have h12 : PolynomialRingsNs244 < BinaryPolynomial := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun p hp => ?_, X 1, ?_, ?_⟩
    · have hp' : mvpolyPolyDef_100 p = 0 := hp
      show IsMvpolyPolyIdealLePred26 p = 0
      rw [← AlgHom.congr_fun hcomp p, AlgHom.comp_apply, hp', map_zero]
    · simp [BinaryPolynomial, IsMvpolyPolyIdealLePred26]
    · simp [PolynomialRingsNs244, mvpolyPolyDef_100, X_ne_zero]
  have h23 : BinaryPolynomial < vanishingIdeal L ({0} : Set (Fin 3 → L)) := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun p hp => ?_, X 2, ?_, ?_⟩
    · have hp' : IsMvpolyPolyIdealLePred26 p = 0 := hp
      rw [mem_vanishingIdeal_singleton_iff, ← AlgHom.congr_fun matrix_linear_eq_of_mvpoly_poly_lem_12 p, AlgHom.comp_apply, hp',
        map_zero]
    · simp
    · simp [BinaryPolynomial, IsMvpolyPolyIdealLePred26, X_ne_zero]
  have : PolynomialRingsNs244.IsPrime := RingHom.ker_isPrime _
  have : BinaryPolynomial.IsPrime := RingHom.ker_isPrime _
  have a1 := Ideal.height_add_one_le_of_lt_of_isPrime matrix_linear_le_lem_662
  have a2 := Ideal.height_add_one_le_of_lt_of_isPrime h12
  have a3 := Ideal.height_add_one_le_of_lt_of_isPrime h23
  rw [Ideal.height_bot, zero_add] at a1
  calc (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
    _ ≤ PolynomialRingsNs244.height + 1 + 1 := by gcongr
    _ ≤ BinaryPolynomial.height + 1 := by gcongr
    _ ≤ _ := a3

theorem polynomial_rings_exists_of_mvpoly_poly_lem_40 [IsAlgClosed L] {a b : ℕ} {G H : MvPolynomial (Fin 3) L} (ha : 0 < a)
    (hb : 0 < b) (hG : G.IsHomogeneous a) (hH : H.IsHomogeneous b) :
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0 := by
  classical
  by_contra hcon
  simp only [ne_eq, not_exists, not_and] at hcon
  set m0 : Ideal (MvPolynomial (Fin 3) L) := vanishingIdeal L ({0} : Set (Fin 3 → L)) with hm0
  set I : Ideal (MvPolynomial (Fin 3) L) :=
    Ideal.span ((({G, H} : Finset (MvPolynomial (Fin 3) L))) : Set (MvPolynomial (Fin 3) L))
    with hI
  have h_ne_zero_hyp_1506 : eval 0 G = 0 := by
    simpa [zero_pow ha.ne'] using mvpoly_poly_eq_lem_864 hG 0 0
  have h_ne_zero_hyp_280 : eval 0 H = 0 := by
    simpa [zero_pow hb.ne'] using mvpoly_poly_eq_lem_864 hH 0 0
  have hIm : I ≤ m0 := by
    rw [hI, Ideal.span_le]
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> rw [hm0, SetLike.mem_coe, mem_vanishingIdeal_singleton_iff] <;>
      assumption
  have h_integral_hyp_2 : m0 ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    apply vanishingIdeal_anti_mono
    intro x hx
    rw [hI, zeroLocus_span] at hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, forall_eq_or_imp, forall_eq] at hx
    by_contra hx0
    exact hcon x hx0 hx.1 hx.2
  have artin_galois_exists_of_submodule_matrix_lem : m0 ∈ I.minimalPrimes :=
    ⟨⟨inferInstance, hIm⟩, fun q hq _ => le_trans h_integral_hyp_2 (hq.1.radical_le_iff.mpr hq.2)⟩
  have h2 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset artin_galois_exists_of_submodule_matrix_lem
  have h3 := mvpoly_poly_ideal_le_lem_26 (L := L)
  have hc : (({G, H} : Finset (MvPolynomial (Fin 3) L)).card : ℕ∞) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  have := h3.trans (h2.trans hc)
  norm_num at this

end Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs1940

module

public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace CombinatoricsGraphNs30

theorem artin_galois_eq_of_mvpoly_poly_lem_242 {S : Type*} [Semiring S] {g h : MvPolynomial (Fin 3) ℚ →+* S}
    (h₀ : g (.X 0) = h (.X 0)) (h₁ : g (.X 1) = h (.X 1)) (h₂ : g (.X 2) = h (.X 2)) : g = h :=
  MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
    (g.comp MvPolynomial.C) (h.comp MvPolynomial.C)) q) (fun i => by fin_cases i <;> assumption)

theorem coeff_sum_mem_of_deg_lem {K : Type} [Field K] (φ : E →+* K) (s : K) (r : E[X])
    (hr : r.degree < 3) :
    r.eval₂ φ s = ∑ i ∈ Finset.range 3, φ (r.coeff i) * s ^ i := by
  by_cases h0 : r = 0
  · simp [h0]
  exact eval₂_eq_sum_range' φ ((natDegree_lt_iff_degree_lt h0).2 hr) s

theorem mvpolyPolyAbsDef_2 {K : Type} [Field K] [CharZero K] (f : BinaryPolynomial) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0) (F : Type) [Field F] [CharZero F]
    (p : Fin 3 → F) (hp : p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a)
    (R : MvPolynomial (Fin 3) ℚ) (hR : MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s] R = 0) :
    MvPolynomial.aeval p R = 0 := by
  have h_step_hyp_49570 : ∀ c : ℚ, aevalAeval (p 0) (p 1) (f - C (C c)) = aevalAeval (p 0) (p 1) f - c := by
    intro c
    simp
  set PolynomialRingsNs2238 : BinaryPolynomial := f - C (C a) with h_le_hyp_4510
  set IsNatDegLePred24 : BinaryPolynomial := f - C (C b) with h_eq_hyp_696
  have h_step_hyp_9918 : aevalAeval (p 0) (p 1) IsNatDegLePred24 ≠ 0 := by
    intro h
    rw [h_eq_hyp_696, h_step_hyp_49570] at h
    rw [h, mul_zero, eq_comm, sub_eq_zero] at hp
    rw [sub_eq_zero] at h
    exact hab (Rat.cast_injective (hp.symm.trans h))
  have h_step_hyp_9170 : IsNatDegLePred24 ≠ 0 := by
    rintro h
    exact h_step_hyp_9918 (by rw [h, map_zero])
  let B := Localization.Away IsNatDegLePred24
  let artin_galois_eventually_lem_124 : BinaryPolynomial →+* F := (aevalAeval (p 0) (p 1) : BinaryPolynomial →ₐ[ℚ] F).toRingHom
  have h_step_hyp_2824 : IsUnit (algebraMap BinaryPolynomial E IsNatDegLePred24) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).2 h_step_hyp_9170)
  let h_step_hyp_32544 : B →+* E := IsLocalization.Away.lift IsNatDegLePred24 h_step_hyp_2824
  let discrDef_12 : B →+* F := IsLocalization.Away.lift (g := artin_galois_eventually_lem_124) IsNatDegLePred24 (isUnit_iff_ne_zero.2 h_step_hyp_9918)
  have h_le_hyp_9772 : ∀ m, h_step_hyp_32544 (algebraMap BinaryPolynomial B m) = algebraMap BinaryPolynomial E m := IsLocalization.Away.lift_eq IsNatDegLePred24 h_step_hyp_2824
  have h_step_hyp_7800 : ∀ m, discrDef_12 (algebraMap BinaryPolynomial B m) = aevalAeval (p 0) (p 1) m :=
    IsLocalization.Away.lift_eq (g := artin_galois_eventually_lem_124) IsNatDegLePred24 _
  have h_inj_hyp_122 : Function.Injective (algebraMap BinaryPolynomial B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors h_step_hyp_9170)
  have h_inj_hyp_70 : Function.Injective h_step_hyp_32544 := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers IsNatDegLePred24)]
    intro m n
    rw [h_le_hyp_9772, h_le_hyp_9772, h_inj_hyp_122.eq_iff, (IsFractionRing.injective BinaryPolynomial E).eq_iff]
  have : Nontrivial B := h_step_hyp_32544.domain_nontrivial
  let h_mvpoly_poly_hyp_108 : MvPolynomial (Fin 3) ℚ →+* B[X] := MvPolynomial.eval₂Hom
    (C.comp ((algebraMap BinaryPolynomial B).comp (algebraMap ℚ BinaryPolynomial)))
    ![C (algebraMap BinaryPolynomial B (C X)), C (algebraMap BinaryPolynomial B X), X]
  have hK : (eval₂RingHom (φ.comp h_step_hyp_32544) s).comp h_mvpoly_poly_hyp_108 =
      (MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s]).toRingHom :=
    artin_galois_eq_of_mvpoly_poly_lem_242 (by simp [h_mvpoly_poly_hyp_108, h_le_hyp_9772, ι]) (by simp [h_mvpoly_poly_hyp_108, h_le_hyp_9772, ι]) (by simp [h_mvpoly_poly_hyp_108])
  have hF : (eval₂RingHom discrDef_12 (p 2)).comp h_mvpoly_poly_hyp_108 = (MvPolynomial.aeval p).toRingHom :=
    artin_galois_eq_of_mvpoly_poly_lem_242 (by simp [h_mvpoly_poly_hyp_108, h_step_hyp_7800]) (by simp [h_mvpoly_poly_hyp_108, h_step_hyp_7800]) (by simp [h_mvpoly_poly_hyp_108])
  let matrix_linear_eq_of_cont_lem_18 : B[X] := X ^ 3 - C (algebraMap BinaryPolynomial B PolynomialRingsNs2238 * IsLocalization.Away.invSelf IsNatDegLePred24)
  have h_step_hyp_18768 : matrix_linear_eq_of_cont_lem_18.Monic := monic_X_pow_sub_C _ (by norm_num)
  have IsPolyCoeffNatDegLePred6 : matrix_linear_eq_of_cont_lem_18.degree = 3 := by
    exact_mod_cast degree_X_pow_sub_C (by norm_num : 0 < 3)
      (algebraMap BinaryPolynomial B PolynomialRingsNs2238 * IsLocalization.Away.invSelf IsNatDegLePred24)
  have h_eq_hyp_8668 : h_step_hyp_32544 (IsLocalization.Away.invSelf IsNatDegLePred24) * algebraMap BinaryPolynomial E IsNatDegLePred24 = 1 := by
    rw [← h_le_hyp_9772, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h_step_hyp_9748 : discrDef_12 (IsLocalization.Away.invSelf IsNatDegLePred24) * aevalAeval (p 0) (p 1) IsNatDegLePred24 = 1 := by
    rw [← h_step_hyp_7800, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h_step_hyp_12760 : aevalAeval (p 0) (p 1) PolynomialRingsNs2238 = aevalAeval (p 0) (p 1) f - a := h_step_hyp_49570 a
  have h_step_hyp_25652 : aevalAeval (p 0) (p 1) IsNatDegLePred24 = aevalAeval (p 0) (p 1) f - b := h_step_hyp_49570 b
  have hs' : s ^ 3 * φ (algebraMap BinaryPolynomial E IsNatDegLePred24) = φ (algebraMap BinaryPolynomial E PolynomialRingsNs2238) := hs
  have h_step_hyp_21130 : matrix_linear_eq_of_cont_lem_18.eval₂ (φ.comp h_step_hyp_32544) s = 0 := by
    have h1 : φ (h_step_hyp_32544 (IsLocalization.Away.invSelf IsNatDegLePred24)) * φ (algebraMap BinaryPolynomial E IsNatDegLePred24) = 1 := by
      rw [← map_mul, h_eq_hyp_8668, map_one]
    simp only [matrix_linear_eq_of_cont_lem_18]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, map_mul, h_le_hyp_9772, map_mul, ← hs']
    linear_combination (-(s ^ 3)) * h1
  have constantH : matrix_linear_eq_of_cont_lem_18.eval₂ discrDef_12 (p 2) = 0 := by
    simp only [matrix_linear_eq_of_cont_lem_18]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_mul, h_step_hyp_7800, h_step_hyp_12760]
    rw [h_step_hyp_25652] at h_step_hyp_9748
    rw [← hp]
    linear_combination (-(p 2 ^ 3)) * h_step_hyp_9748
  have log_height_le_lem_26 := modByMonic_add_div (h_mvpoly_poly_hyp_108 R) matrix_linear_eq_of_cont_lem_18
  have hRK : (h_mvpoly_poly_hyp_108 R).eval₂ (φ.comp h_step_hyp_32544) s = 0 := by
    have := RingHom.congr_fun hK R
    simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    rw [this, hR]
  have h_norm_le_hyp_162 : (h_mvpoly_poly_hyp_108 R %ₘ matrix_linear_eq_of_cont_lem_18).eval₂ (φ.comp h_step_hyp_32544) s = 0 := by
    rw [← log_height_le_lem_26, eval₂_add, eval₂_mul, h_step_hyp_21130, zero_mul, add_zero] at hRK
    exact hRK
  have hr0 : h_mvpoly_poly_hyp_108 R %ₘ matrix_linear_eq_of_cont_lem_18 = 0 := by
    have hlt : ((h_mvpoly_poly_hyp_108 R %ₘ matrix_linear_eq_of_cont_lem_18).map h_step_hyp_32544).degree < 3 :=
      (degree_map_le).trans_lt (IsPolyCoeffNatDegLePred6 ▸ degree_modByMonic_lt _ h_step_hyp_18768)
    have := hind _ hlt (by rw [eval₂_map]; exact h_norm_le_hyp_162)
    exact (Polynomial.map_eq_zero_iff h_inj_hyp_70).1 this
  have := RingHom.congr_fun hF R
  simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at this
  rw [← this, ← log_height_le_lem_26, hr0, zero_add, eval₂_mul, constantH, zero_mul]

end CombinatoricsGraphNs30

end Arithmetic2.Deduction.RationalValues

module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField

namespace aux_sym_280

theorem eq_of_mvpoly_ring_hom_lem_41 {S : Type*} [Semiring S] {g h : MvPolynomial (Fin 3) ℚ →+* S}
    (h₀ : g (.X 0) = h (.X 0)) (h₁ : g (.X 1) = h (.X 1)) (h₂ : g (.X 2) = h (.X 2)) : g = h :=
  MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
    (g.comp MvPolynomial.C) (h.comp MvPolynomial.C)) q) (fun i => by fin_cases i <;> assumption)

theorem finset_coeff_eq_of_poly_lem_3 {K : Type} [Field K] (φ : E →+* K) (s : K) (r : E[X])
    (hr : r.degree < 3) :
    r.eval₂ φ s = ∑ i ∈ Finset.range 3, φ (r.coeff i) * s ^ i := by
  by_cases h0 : r = 0
  · simp [h0]
  exact eval₂_eq_sum_range' φ ((natDegree_lt_iff_degree_lt h0).2 hr) s

theorem aux_sym_282 {K : Type} [Field K] [CharZero K] (f : aux_sym_3199) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0) (F : Type) [Field F] [CharZero F]
    (p : Fin 3 → F) (hp : p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a)
    (R : MvPolynomial (Fin 3) ℚ) (hR : MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s] R = 0) :
    MvPolynomial.aeval p R = 0 := by
  have h_step_43884 : ∀ c : ℚ, aevalAeval (p 0) (p 1) (f - C (C c)) = aevalAeval (p 0) (p 1) f - c := by
    intro c
    simp
  set aux_sym_10526 : aux_sym_3199 := f - C (C a) with h_step_16401
  set aux_sym_10304 : aux_sym_3199 := f - C (C b) with h_step_4260
  have h_step_8732 : aevalAeval (p 0) (p 1) aux_sym_10304 ≠ 0 := by
    intro h
    rw [h_step_4260, h_step_43884] at h
    rw [h, mul_zero, eq_comm, sub_eq_zero] at hp
    rw [sub_eq_zero] at h
    exact hab (Rat.cast_injective (hp.symm.trans h))
  have h_step_8069 : aux_sym_10304 ≠ 0 := by
    rintro h
    exact h_step_8732 (by rw [h, map_zero])
  let B := Localization.Away aux_sym_10304
  let aux_sym_7362 : aux_sym_3199 →+* F := (aevalAeval (p 0) (p 1) : aux_sym_3199 →ₐ[ℚ] F).toRingHom
  have h_step_2431 : IsUnit (algebraMap aux_sym_3199 E aux_sym_10304) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).2 h_step_8069)
  let h_step_28677 : B →+* E := IsLocalization.Away.lift aux_sym_10304 h_step_2431
  let aux_sym_8934 : B →+* F := IsLocalization.Away.lift (g := aux_sym_7362) aux_sym_10304 (isUnit_iff_ne_zero.2 h_step_8732)
  have h_step_34832 : ∀ m, h_step_28677 (algebraMap aux_sym_3199 B m) = algebraMap aux_sym_3199 E m := IsLocalization.Away.lift_eq aux_sym_10304 h_step_2431
  have h_step_6866 : ∀ m, aux_sym_8934 (algebraMap aux_sym_3199 B m) = aevalAeval (p 0) (p 1) m :=
    IsLocalization.Away.lift_eq (g := aux_sym_7362) aux_sym_10304 _
  have h_step_20685 : Function.Injective (algebraMap aux_sym_3199 B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors h_step_8069)
  have h_step_13459 : Function.Injective h_step_28677 := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers aux_sym_10304)]
    intro m n
    rw [h_step_34832, h_step_34832, h_step_20685.eq_iff, (IsFractionRing.injective aux_sym_3199 E).eq_iff]
  have : Nontrivial B := h_step_28677.domain_nontrivial
  let h_step_38881 : MvPolynomial (Fin 3) ℚ →+* B[X] := MvPolynomial.eval₂Hom
    (C.comp ((algebraMap aux_sym_3199 B).comp (algebraMap ℚ aux_sym_3199)))
    ![C (algebraMap aux_sym_3199 B (C X)), C (algebraMap aux_sym_3199 B X), X]
  have hK : (eval₂RingHom (φ.comp h_step_28677) s).comp h_step_38881 =
      (MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s]).toRingHom :=
    eq_of_mvpoly_ring_hom_lem_41 (by simp [h_step_38881, h_step_34832, ι]) (by simp [h_step_38881, h_step_34832, ι]) (by simp [h_step_38881])
  have hF : (eval₂RingHom aux_sym_8934 (p 2)).comp h_step_38881 = (MvPolynomial.aeval p).toRingHom :=
    eq_of_mvpoly_ring_hom_lem_41 (by simp [h_step_38881, h_step_6866]) (by simp [h_step_38881, h_step_6866]) (by simp [h_step_38881])
  let aux_sym_9892 : B[X] := X ^ 3 - C (algebraMap aux_sym_3199 B aux_sym_10526 * IsLocalization.Away.invSelf aux_sym_10304)
  have h_step_16576 : aux_sym_9892.Monic := monic_X_pow_sub_C _ (by norm_num)
  have aux_sym_8921 : aux_sym_9892.degree = 3 := by
    exact_mod_cast degree_X_pow_sub_C (by norm_num : 0 < 3)
      (algebraMap aux_sym_3199 B aux_sym_10526 * IsLocalization.Away.invSelf aux_sym_10304)
  have h_step_49488 : h_step_28677 (IsLocalization.Away.invSelf aux_sym_10304) * algebraMap aux_sym_3199 E aux_sym_10304 = 1 := by
    rw [← h_step_34832, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h_step_8573 : aux_sym_8934 (IsLocalization.Away.invSelf aux_sym_10304) * aevalAeval (p 0) (p 1) aux_sym_10304 = 1 := by
    rw [← h_step_6866, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h_step_11276 : aevalAeval (p 0) (p 1) aux_sym_10526 = aevalAeval (p 0) (p 1) f - a := h_step_43884 a
  have h_step_22670 : aevalAeval (p 0) (p 1) aux_sym_10304 = aevalAeval (p 0) (p 1) f - b := h_step_43884 b
  have hs' : s ^ 3 * φ (algebraMap aux_sym_3199 E aux_sym_10304) = φ (algebraMap aux_sym_3199 E aux_sym_10526) := hs
  have h_step_18697 : aux_sym_9892.eval₂ (φ.comp h_step_28677) s = 0 := by
    have h1 : φ (h_step_28677 (IsLocalization.Away.invSelf aux_sym_10304)) * φ (algebraMap aux_sym_3199 E aux_sym_10304) = 1 := by
      rw [← map_mul, h_step_49488, map_one]
    simp only [aux_sym_9892]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, map_mul, h_step_34832, map_mul, ← hs']
    linear_combination (-(s ^ 3)) * h1
  have aux_sym_3576 : aux_sym_9892.eval₂ aux_sym_8934 (p 2) = 0 := by
    simp only [aux_sym_9892]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_mul, h_step_6866, h_step_11276]
    rw [h_step_22670] at h_step_8573
    rw [← hp]
    linear_combination (-(p 2 ^ 3)) * h_step_8573
  have aux_sym_2075 := modByMonic_add_div (h_step_38881 R) aux_sym_9892
  have hRK : (h_step_38881 R).eval₂ (φ.comp h_step_28677) s = 0 := by
    have := RingHom.congr_fun hK R
    simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    rw [this, hR]
  have h_step_51941 : (h_step_38881 R %ₘ aux_sym_9892).eval₂ (φ.comp h_step_28677) s = 0 := by
    rw [← aux_sym_2075, eval₂_add, eval₂_mul, h_step_18697, zero_mul, add_zero] at hRK
    exact hRK
  have hr0 : h_step_38881 R %ₘ aux_sym_9892 = 0 := by
    have hlt : ((h_step_38881 R %ₘ aux_sym_9892).map h_step_28677).degree < 3 :=
      (degree_map_le).trans_lt (aux_sym_8921 ▸ degree_modByMonic_lt _ h_step_16576)
    have := hind _ hlt (by rw [eval₂_map]; exact h_step_51941)
    exact (Polynomial.map_eq_zero_iff h_step_13459).1 this
  have := RingHom.congr_fun hF R
  simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at this
  rw [← this, ← aux_sym_2075, hr0, zero_add, eval₂_mul, aux_sym_3576, zero_mul]

end aux_sym_280

end aux_sym_5167.AuxNs288.AuxNs2543

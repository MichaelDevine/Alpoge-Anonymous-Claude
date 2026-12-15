import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs442.CoreArithmeticNs1484

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (P : Place k F)

omit [MatrixLinearNs232 k F] in
private theorem core_arithmetic_eq_zero_lem_652 {z x : F} {i : ℤ} (hi : i < P.nat_deg_exists_lem x) : P.mvpoly_poly_tot_deg_exists_lem z i x = 0 := by
  unfold Place.mvpoly_poly_tot_deg_exists_lem
  simp [hi]

omit [MatrixLinearNs232 k F] in
theorem coeff_eq_lem_244 {z : F} (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.sum_exists_lem_8 z f)
    (x : F) (i : ℤ) : (φ x).coeff i = P.mvpoly_poly_tot_deg_exists_lem z i x := by
  have hb : BddBelow (Function.support fun j => P.mvpoly_poly_tot_deg_exists_lem z j x) := by
    refine ⟨P.nat_deg_exists_lem x, fun j hj => ?_⟩
    by_contra h
    exact hj (core_arithmetic_eq_zero_lem_652 P (not_le.mp h))
  have h_supp_eq_hyp_44 : (Function.support fun j => P.mvpoly_poly_tot_deg_exists_lem z j x).IsPWO := hb.isWF.isPWO
  rw [hφ x]
  unfold Place.sum_exists_lem_8
  simp [h_supp_eq_hyp_44]

theorem mvpoly_poly_weighted_homog_iff_lem (hO : ArtinGaloisStruct274) (h_lt_hyp_276 : ArtinGaloisStruct296) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.sum_exists_lem_8 z f) (x : F) :
    x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0 := by
  rw [h_lt_hyp_276 k F P x]
  constructor
  · rintro (h | h) i hi
    · rw [h, map_zero, HahnSeries.coeff_zero]
    · rw [coeff_eq_lem_244 P φ hφ]
      exact core_arithmetic_eq_zero_lem_652 P (by omega)
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr (not_lt.mp fun hlt => (hO k F P z x hz hx).2 ?_)
      rw [← coeff_eq_lem_244 P φ hφ]
      exact h _ hlt

private noncomputable def coreArithmeticDef_1200 (D : Derivation k F F) : Derivation ℤ F F :=
  Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap fun a b => D.leibniz a b

omit [MatrixLinearNs232 k F] in
private theorem core_arithmetic_eq_lem_7380 (D : Derivation k F F) (x : F) :
    coreArithmeticDef_1200 D x = D x := rfl

theorem artin_galois_eq_lem_6786 (hD : SumStruct90) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.sum_exists_lem_8 z f) (Φ : Frame k F) :
    ∃ δ : Derivation k F F, δ z = 1 ∧ (∀ w ∈ P.R, δ w ∈ P.R) ∧ ∀ h, Φ.D h / Φ.D z = δ h := by
  have h_coeff_eq_hyp_14 : ∀ j : ℤ, P.mvpoly_poly_tot_deg_exists_lem z j (0 : F) = 0 := fun j => by
    rw [← coeff_eq_lem_244 P φ hφ, map_zero, HahnSeries.coeff_zero]
  have hDz : Φ.D z ≠ 0 := by
    intro h0
    have hb : ∀ c : k, coreArithmeticDef_1200 Φ.D (algebraMap k F c) =
        algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
      rw [core_arithmetic_eq_lem_7380, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
    have h := (hD k F P z (coreArithmeticDef_1200 Φ.D) 0 hz hb).2 Φ.x 0
    rw [core_arithmetic_eq_lem_7380, Φ.hD, core_arithmetic_eq_lem_7380, h0] at h
    simp only [h_coeff_eq_hyp_14, zero_mul, Finset.sum_const_zero, Derivation.zero_apply, add_zero] at h
    rw [← coeff_eq_lem_244 P φ hφ, map_one, HahnSeries.coeff_one] at h
    simp at h
  let δ : Derivation k F F := Derivation.mk' (LinearMap.mulLeft k (Φ.D z)⁻¹ ∘ₗ Φ.D.toLinearMap)
    fun a b => by
      change (Φ.D z)⁻¹ * Φ.D (a * b) = a • ((Φ.D z)⁻¹ * Φ.D b) + b • ((Φ.D z)⁻¹ * Φ.D a)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  have hδ : ∀ h, δ h = (Φ.D z)⁻¹ * Φ.D h := fun h => rfl
  refine ⟨δ, by rw [hδ, inv_mul_cancel₀ hDz], ?_, fun h => by rw [hδ, div_eq_inv_mul]⟩
  have hb : ∀ c : k, coreArithmeticDef_1200 δ (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
    rw [core_arithmetic_eq_lem_7380, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
  have h1 := (hD k F P z (coreArithmeticDef_1200 δ) 0 hz hb).1
  intro w hw
  have matrix_linear_eq_lem_13028 : coreArithmeticDef_1200 δ z ∈ P.R := by
    rw [core_arithmetic_eq_lem_7380, hδ, inv_mul_cancel₀ hDz]
    exact P.R.one_mem
  exact h1.2 matrix_linear_eq_lem_13028 w hw

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs442.CoreArithmeticNs1484

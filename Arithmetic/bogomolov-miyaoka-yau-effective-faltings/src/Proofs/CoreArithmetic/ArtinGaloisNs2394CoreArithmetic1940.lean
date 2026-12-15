module
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394

theorem core_arithmetic_prop_lem_1940 (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a)
    {ArtinGaloisNs444 : S.G.CoreArithmeticNs62 Ω} {ξ : Fin (S.r + 1) → Ω} (h_mem_hyp_3902 : ∀ l, ξ l ∈ A) (h_step_hyp_48220 : ArtinGaloisNs444.ConvexMeasureNs74 ξ) {P : S.G.CoreArithmeticNs62 S.E}
    (hP : P.ConvexMeasureNs74 fun l => φ ⟨ξ l, h_mem_hyp_3902 l⟩) (R : ℕ) {o' : Fin (S.r + 1)} {val_fld_48 : Fin (S.r + 1) → Ω}
    (h_step_hyp_30254 : (R • ArtinGaloisNs444).ConvexMeasureNs74 val_fld_48) (ho' : val_fld_48 o' = 1)
    (h_eq_hyp_1274 : ∀ (a : A) (l : Fin (S.r + 1)), (a : Ω) * val_fld_48 l = 1 → φ a ≠ 0) :
    ∃ h_mem_hyp_2838 : ∀ l, val_fld_48 l ∈ A, (R • P).ConvexMeasureNs74 fun l => φ ⟨val_fld_48 l, h_mem_hyp_2838 l⟩ := by
  classical
  obtain ⟨J, matrix_eq_zero_lem_168, -⟩ := S.convex_measure_eq_of_measurable_lem_46 A.val Subtype.val_injective φ
  have hmem : (ArtinGaloisNs444, P) ∈ J := (matrix_eq_zero_lem_168 ArtinGaloisNs444 P).2 ⟨fun l => ⟨ξ l, h_mem_hyp_3902 l⟩, h_step_hyp_48220, hP⟩
  have h_mem_hyp_2030 : (R • ArtinGaloisNs444, R • P) ∈ J := by simpa using J.nsmul_mem hmem R
  obtain ⟨z, h_le_hyp_14420, h_step_hyp_8818⟩ := (matrix_eq_zero_lem_168 _ _).1 h_mem_hyp_2030
  obtain ⟨u, -, hu⟩ := h_le_hyp_14420.artin_galois_ne_zero_lem_280 h_step_hyp_30254
  have h_step_hyp_63212 : ∀ l, val_fld_48 l = u * (z l : Ω) := fun l => by simp [hu]
  obtain ⟨h_step_hyp_2702, primeSpectrumIdealDef_6⟩ : ∃ h_step_hyp_2702, φ (z h_step_hyp_2702) ≠ 0 := by
    by_contra h
    push Not at h
    exact h_step_hyp_8818.matrix_linear_ne_zero_lem_18 (funext h)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hunit _ primeSpectrumIdealDef_6
  have h_coeff_ne_hyp : φ (z o') ≠ 0 := by
    have h1 : ((z o' * ↑v⁻¹ : A) : Ω) * val_fld_48 h_step_hyp_2702 = 1 := by
      have h_eq_hyp_9068 : ((v : A) : Ω) * ((↑v⁻¹ : A) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      rw [h_step_hyp_63212, Subalgebra.coe_mul, ← core_arithmetic_eq_lem_15176]
      calc (z o' : Ω) * ((↑v⁻¹ : A) : Ω) * (u * ((v : A) : Ω)) = u * (z o' : Ω) * (((v : A) : Ω) * ((↑v⁻¹ : A) : Ω)) := by ring
        _ = 1 := by rw [h_eq_hyp_9068, mul_one, ← h_step_hyp_63212, ho']
    have h2 := h_eq_hyp_1274 _ h_step_hyp_2702 h1
    rw [map_mul] at h2
    exact left_ne_zero_of_mul h2
  obtain ⟨w, hw⟩ := hunit _ h_coeff_ne_hyp
  have hwu : (((w⁻¹ : Aˣ) : A) : Ω) = u := by
    have h1 : u * (z o' : Ω) = 1 := by rw [← h_step_hyp_63212, ho']
    have h2 : (((w⁻¹ : Aˣ) : A) : Ω) * (z o' : Ω) = 1 := by
      rw [← hw, ← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
    have h_step_hyp_21172 : (z o' : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one h1
    exact mul_right_cancel₀ h_step_hyp_21172 (h2.trans h1.symm)
  have h_iff_hyp_24 : ∀ l, val_fld_48 l ∈ A := fun l => by
    rw [h_step_hyp_63212, ← hwu]
    exact A.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
  refine ⟨h_iff_hyp_24, ?_⟩
  have h_eq_hyp_9734 : (fun l => φ ⟨val_fld_48 l, h_iff_hyp_24 l⟩) = φ ((w⁻¹ : Aˣ) : A) • fun l => φ (z l) := by
    funext l
    have : (⟨val_fld_48 l, h_iff_hyp_24 l⟩ : A) = ((w⁻¹ : Aˣ) : A) * z l := Subtype.ext (by simp [h_step_hyp_63212, hwu])
    simp [this, map_mul]
  rw [h_eq_hyp_9734]
  refine h_step_hyp_8818.smul ?_
  exact ((w⁻¹).isUnit.map φ).ne_zero

end Corollaries.LogCotangent.ArtinGaloisNs2394

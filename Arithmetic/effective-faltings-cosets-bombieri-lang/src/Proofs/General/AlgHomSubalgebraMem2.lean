module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5236

theorem mem_of_alg_hom_subalgebra_lem (S : AuxNs1802) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a)
    {aux_sym_1448 : S.G.AuxStruct13 Ω} {ξ : Fin (S.r + 1) → Ω} (h_step_50307 : ∀ l, ξ l ∈ A) (h_step_42658 : aux_sym_1448.AuxNs346 ξ) {P : S.G.AuxStruct13 S.E}
    (hP : P.AuxNs346 fun l => φ ⟨ξ l, h_step_50307 l⟩) (R : ℕ) {o' : Fin (S.r + 1)} {aux_sym_444 : Fin (S.r + 1) → Ω}
    (h_step_26704 : (R • aux_sym_1448).AuxNs346 aux_sym_444) (ho' : aux_sym_444 o' = 1)
    (h_step_7366 : ∀ (a : A) (l : Fin (S.r + 1)), (a : Ω) * aux_sym_444 l = 1 → φ a ≠ 0) :
    ∃ h_step_36764 : ∀ l, aux_sym_444 l ∈ A, (R • P).AuxNs346 fun l => φ ⟨aux_sym_444 l, h_step_36764 l⟩ := by
  classical
  obtain ⟨J, aux_sym_5952, -⟩ := S.aux_lem_8981 A.val Subtype.val_injective φ
  have hmem : (aux_sym_1448, P) ∈ J := (aux_sym_5952 aux_sym_1448 P).2 ⟨fun l => ⟨ξ l, h_step_50307 l⟩, h_step_42658, hP⟩
  have h_step_26250 : (R • aux_sym_1448, R • P) ∈ J := by simpa using J.nsmul_mem hmem R
  obtain ⟨z, h_step_52143, h_step_7754⟩ := (aux_sym_5952 _ _).1 h_step_26250
  obtain ⟨u, -, hu⟩ := h_step_52143.aux_lem_11091 h_step_26704
  have h_step_55988 : ∀ l, aux_sym_444 l = u * (z l : Ω) := fun l => by simp [hu]
  obtain ⟨h_step_2333, aux_sym_10391⟩ : ∃ h_step_2333, φ (z h_step_2333) ≠ 0 := by
    by_contra h
    push Not at h
    exact h_step_7754.aux_sym_356 (funext h)
  obtain ⟨v, aux_sym_6589⟩ := hunit _ aux_sym_10391
  have h_step_49849 : φ (z o') ≠ 0 := by
    have h1 : ((z o' * ↑v⁻¹ : A) : Ω) * aux_sym_444 h_step_2333 = 1 := by
      have h_step_51869 : ((v : A) : Ω) * ((↑v⁻¹ : A) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      rw [h_step_55988, Subalgebra.coe_mul, ← aux_sym_6589]
      calc (z o' : Ω) * ((↑v⁻¹ : A) : Ω) * (u * ((v : A) : Ω)) = u * (z o' : Ω) * (((v : A) : Ω) * ((↑v⁻¹ : A) : Ω)) := by ring
        _ = 1 := by rw [h_step_51869, mul_one, ← h_step_55988, ho']
    have h2 := h_step_7366 _ h_step_2333 h1
    rw [map_mul] at h2
    exact left_ne_zero_of_mul h2
  obtain ⟨w, hw⟩ := hunit _ h_step_49849
  have hwu : (((w⁻¹ : Aˣ) : A) : Ω) = u := by
    have h1 : u * (z o' : Ω) = 1 := by rw [← h_step_55988, ho']
    have h2 : (((w⁻¹ : Aˣ) : A) : Ω) * (z o' : Ω) = 1 := by
      rw [← hw, ← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
    have h_step_18726 : (z o' : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one h1
    exact mul_right_cancel₀ h_step_18726 (h2.trans h1.symm)
  have h_step_11608 : ∀ l, aux_sym_444 l ∈ A := fun l => by
    rw [h_step_55988, ← hwu]
    exact A.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
  refine ⟨h_step_11608, ?_⟩
  have h_step_55675 : (fun l => φ ⟨aux_sym_444 l, h_step_11608 l⟩) = φ ((w⁻¹ : Aˣ) : A) • fun l => φ (z l) := by
    funext l
    have : (⟨aux_sym_444 l, h_step_11608 l⟩ : A) = ((w⁻¹ : Aˣ) : A) * z l := Subtype.ext (by simp [h_step_55988, hwu])
    simp [this, map_mul]
  rw [h_step_55675]
  refine h_step_7754.smul ?_
  exact ((w⁻¹).isUnit.map φ).ne_zero

end AuxNs3019.AuxNs3294.AuxNs5236

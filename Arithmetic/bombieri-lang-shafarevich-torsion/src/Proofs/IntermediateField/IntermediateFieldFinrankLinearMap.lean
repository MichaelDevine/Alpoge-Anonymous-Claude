import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxStruct297
open Module
open aux_sym_9078.aux_sym_7320 (AuxStruct297)

abbrev aux_sym_4629 : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom

theorem aux_eq_lem_3197 (z : ℂ) : aux_sym_4629 z = star z := rfl

theorem aux_eq_lem_9440 (z : ℂ) : aux_sym_4629 (aux_sym_4629 z) = z := by simp

theorem aux_sym_472 (K : AuxStruct297) : ∀ x ∈ K ⊔ K.map aux_sym_4629, aux_sym_4629 x ∈ K ⊔ K.map aux_sym_4629 := by
  have h : (K ⊔ K.map aux_sym_4629).map aux_sym_4629 ≤ K ⊔ K.map aux_sym_4629 := by
    rw [IntermediateField.map_sup]
    refine sup_le le_sup_right ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    obtain ⟨w, hw, rfl⟩ := (IntermediateField.mem_map _).1 hz
    rw [aux_eq_lem_9440]
    exact (le_sup_left : K ≤ K ⊔ K.map aux_sym_4629) hw
  exact fun x hx => h ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem iff_of_complex_lem_100 {k : AuxStruct297} {τ : RingAut ℂ} : τ ∈ aux_sym_4831 k ↔ ∀ y ∈ k, τ y = y := by
  simp only [aux_sym_4831, mem_fixingSubgroup_iff, RingAut.smul_def, SetLike.mem_coe]

def aux_decl_138 (k : AuxStruct297) (hk : ∀ x ∈ k, aux_sym_4629 x ∈ k) : aux_sym_4831 k →* aux_sym_4831 k where
  toFun σ := ⟨starRingAut.trans (σ.1.trans starRingAut), iff_of_complex_lem_100.2 fun y hy => by
    have h1 : star y ∈ k := hk y hy
    have h2 : σ.1 (star y) = star y := iff_of_complex_lem_100.1 σ.2 _ h1
    show star (σ.1 (star y)) = y
    rw [h2, star_star]⟩
  map_one' := Subtype.ext <| RingEquiv.ext fun z => by
    show star (star z) = z
    exact star_star z
  map_mul' σ τ := Subtype.ext <| RingEquiv.ext fun z => by
    show star (σ.1 (τ.1 (star z))) = star (σ.1 (star (star (τ.1 (star z)))))
    rw [star_star]

end aux_sym_9716.P.AuxStruct297

open aux_sym_9716.P.AuxStruct297 in
theorem aux_sym_9716.P.aux_sym_4696 : aux_sym_9716.auxDef_9620 := by
  intro k₁ k₂ h₁ h₂
  let K : aux_sym_9078.aux_sym_7320.AuxStruct297 := k₁ ⊔ k₂
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup k₁ k₂
  have : FiniteDimensional ℚ (K.map aux_sym_4629) :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap K aux_sym_4629).toLinearEquiv
  have hm : Module.finrank ℚ (K.map aux_sym_4629) = Module.finrank ℚ K :=
    (IntermediateField.equivMap K aux_sym_4629).toLinearEquiv.finrank_eq.symm
  refine ⟨K ⊔ K.map aux_sym_4629, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    IntermediateField.finiteDimensional_sup _ _, ?_, aux_decl_138 _ (aux_sym_472 K), fun σ z => rfl⟩
  calc Module.finrank ℚ ↥(K ⊔ K.map aux_sym_4629) ≤ Module.finrank ℚ K * Module.finrank ℚ (K.map aux_sym_4629) :=
        IntermediateField.finrank_sup_le _ _
    _ = Module.finrank ℚ K ^ 2 := by rw [hm, sq]
    _ ≤ (Module.finrank ℚ k₁ * Module.finrank ℚ k₂) ^ 2 :=
        Nat.pow_le_pow_left (IntermediateField.finrank_sup_le k₁ k₂) 2

import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.AlgClosureLoc10
open Module
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)

abbrev val_lt_lem_128 : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom

theorem matrix_linear_eq_lem_2560 (z : ℂ) : val_lt_lem_128 z = star z := rfl

theorem artin_galois_mem_lem_802 (z : ℂ) : val_lt_lem_128 (val_lt_lem_128 z) = z := by simp

theorem artin_galois_exists_of_submodule_lem (K : AlgClosureLoc10) : ∀ x ∈ K ⊔ K.map val_lt_lem_128, val_lt_lem_128 x ∈ K ⊔ K.map val_lt_lem_128 := by
  have h : (K ⊔ K.map val_lt_lem_128).map val_lt_lem_128 ≤ K ⊔ K.map val_lt_lem_128 := by
    rw [IntermediateField.map_sup]
    refine sup_le le_sup_right ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    obtain ⟨w, hw, rfl⟩ := (IntermediateField.mem_map _).1 hz
    rw [artin_galois_mem_lem_802]
    exact (le_sup_left : K ≤ K ⊔ K.map val_lt_lem_128) hw
  exact fun x hx => h ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem artin_galois_iff_lem_670 {k : AlgClosureLoc10} {τ : RingAut ℂ} : τ ∈ SchemesCurvesNs450 k ↔ ∀ y ∈ k, τ y = y := by
  simp only [SchemesCurvesNs450, mem_fixingSubgroup_iff, RingAut.smul_def, SetLike.mem_coe]

def coeff_eq_lem_6 (k : AlgClosureLoc10) (hk : ∀ x ∈ k, val_lt_lem_128 x ∈ k) : SchemesCurvesNs450 k →* SchemesCurvesNs450 k where
  toFun σ := ⟨starRingAut.trans (σ.1.trans starRingAut), artin_galois_iff_lem_670.2 fun y hy => by
    have h1 : star y ∈ k := hk y hy
    have h2 : σ.1 (star y) = star y := artin_galois_iff_lem_670.1 σ.2 _ h1
    show star (σ.1 (star y)) = y
    rw [h2, star_star]⟩
  map_one' := Subtype.ext <| RingEquiv.ext fun z => by
    show star (star z) = z
    exact star_star z
  map_mul' σ τ := Subtype.ext <| RingEquiv.ext fun z => by
    show star (σ.1 (τ.1 (star z))) = star (σ.1 (star (star (τ.1 (star z)))))
    rw [star_star]

end TorsionPoints.P.AlgClosureLoc10

open TorsionPoints.P.AlgClosureLoc10 in
theorem TorsionPoints.P.polynomialRingsDef_528 : TorsionPoints.IsPolyDiscrFinrankExistsPred2 := by
  intro k₁ k₂ h₁ h₂
  let K : MatrixLinearNs2372.MatrixLinearNs1854.AlgClosureLoc10 := k₁ ⊔ k₂
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup k₁ k₂
  have : FiniteDimensional ℚ (K.map val_lt_lem_128) :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap K val_lt_lem_128).toLinearEquiv
  have hm : Module.finrank ℚ (K.map val_lt_lem_128) = Module.finrank ℚ K :=
    (IntermediateField.equivMap K val_lt_lem_128).toLinearEquiv.finrank_eq.symm
  refine ⟨K ⊔ K.map val_lt_lem_128, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    IntermediateField.finiteDimensional_sup _ _, ?_, coeff_eq_lem_6 _ (artin_galois_exists_of_submodule_lem K), fun σ z => rfl⟩
  calc Module.finrank ℚ ↥(K ⊔ K.map val_lt_lem_128) ≤ Module.finrank ℚ K * Module.finrank ℚ (K.map val_lt_lem_128) :=
        IntermediateField.finrank_sup_le _ _
    _ = Module.finrank ℚ K ^ 2 := by rw [hm, sq]
    _ ≤ (Module.finrank ℚ k₁ * Module.finrank ℚ k₂) ^ 2 :=
        Nat.pow_le_pow_left (IntermediateField.finrank_sup_le k₁ k₂) 2

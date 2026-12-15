import Proofs.AbelianHeights.CoreArithmeticNs2522BoundsLogHeightFinrank

namespace CoreArithmeticNs2522.PolynomialRingsNs1366

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g k g' k' g'' k'' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {Y : PolynomialRingsNs1366 g' k' Γ}
  {W : PolynomialRingsNs1366 g'' k'' Γ}

theorem matrix_iff_lem_8 {x : V (Fin g)} : x ∈ X.matrixMatrixDef_12 ↔ ∃ a ∈ X.lattice, linear_recurrence_eq_of_computable_lem a = x := Iff.rfl

theorem Hom.core_arithmetic_mem_lem_1064 (φ : Hom Y X) {x : V (Fin g')} (h : x ∈ Y.matrixMatrixDef_12) : φ.real x ∈ X.matrixMatrixDef_12 := by
  obtain ⟨a, ha, rfl⟩ := matrix_iff_lem_8.1 h
  exact ⟨_, φ.lattice a ha, (φ.prop_fld_2090 a).symm⟩

def Hom.comp (χ : Hom X W) (φ : Hom Y X) : Hom Y W where
  nat_deg_ne_zero_of_coeff_lem := χ.nat_deg_ne_zero_of_coeff_lem ∘ₗ φ.nat_deg_ne_zero_of_coeff_lem
  real := χ.real ∘ₗ φ.real
  prop_fld_2090 a := by simp [φ.prop_fld_2090, χ.prop_fld_2090]
  linear := by
    obtain ⟨M, hM⟩ := χ.linear
    obtain ⟨N, hN⟩ := φ.linear
    exact ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec]⟩
  lattice a h := χ.lattice _ (φ.lattice a h)
  action σ a a' h := χ.action σ _ _ (φ.action σ a a' h)

theorem Hom.CoreArithmeticNs222.comp {χ : Hom X W} {φ : Hom Y X} (h : χ.CoreArithmeticNs222) (h' : φ.CoreArithmeticNs222) :
    (χ.comp φ).CoreArithmeticNs222 :=
  ⟨fun a b => (h.isometry _ _).trans (h'.isometry a b), fun a o => h'.reflects a (h.reflects _ o)⟩

variable (X) in
def Hom.polynomial_rings_eq_lem_6 : Hom X X := ⟨.id, .id, fun _ => rfl, ⟨1, fun _ => (one_mulVec _).symm⟩, fun _ h => h, fun _ _ _ h => h⟩

theorem Hom.core_arithmetic_eq_lem_14248 : (Hom.polynomial_rings_eq_lem_6 X).CoreArithmeticNs222 := ⟨fun _ _ => rfl, fun _ h => h⟩

end CoreArithmeticNs2522.PolynomialRingsNs1366

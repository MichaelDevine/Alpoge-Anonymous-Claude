import Proofs.MatrixLinear.PureShimuraMatrixMatrixSum
import Proofs.MatrixLinear.OptimalSubvarietiesClosed2

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura

variable {n : ℕ}

def matrix_det_eq_lem_2 (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def matrixLinearDef_1292 (L : MatrixMatrixSumStruct n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) : Set (Fin n → R) :=
  {x | ad L R (matrix_det_eq_lem_2 R w) *ᵥ x = (k : R) • x}

structure SchemesCurvesNs262 (n : ℕ) where
  L : MatrixMatrixSumStruct n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : ad L ℚ w * (ad L ℚ w - 1) * (ad L ℚ w - 2) = 0
  cen : ∀ x ∈ matrixLinearDef_1292 L w ℚ 0, x ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ w = 0 → ∀ s ∈ matrixLinearDef_1292 L w ℚ 2, ad L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ matrixLinearDef_1292 L w ℚ 2

variable (D : SchemesCurvesNs262 n)

def ConvexMeasureNs26 (J : Fin n → ℝ) : Prop :=
  J ∈ matrixLinearDef_1292 D.L D.w ℝ 0 ∧
  (∀ x ∈ matrixLinearDef_1292 D.L D.w ℝ 0, (ad D.L ℝ J ^ 3) *ᵥ x = -(ad D.L ℝ J *ᵥ x) ∧ (x ≠ 0 → x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_det_eq_lem_2 ℝ D.w = 0 →
    x ⬝ᵥ (matrix_linear_mem_lem_2370 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ matrixLinearDef_1292 D.L D.w ℝ 1, ((4 : ℝ) • ad D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ matrixLinearDef_1292 D.L D.w ℝ 2, ad D.L ℝ J *ᵥ s = 0

def matrix_linear_nonempty_lem_12 : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, ConvexMeasureNs26 D J ∧ v ∈ matrixLinearDef_1292 D.L D.w ℝ 1 ∧ s ∈ matrixLinearDef_1292 D.L D.w ℂ 2 ∧
    μ = ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def matrix_linear_prop_of_mvpoly_poly_lem_2 : Set (Fin n → ℂ) := connectedComponentIn (matrix_linear_nonempty_lem_12 D) μ₀

def matrixLinearDef_510 : ℕ := n - (ad D.L ℂ μ₀ + 1).rank

abbrev MatrixLinearNs718 := Fin n → Fin (matrixLinearDef_510 D μ₀) → ℂ

def IsFrame (μ : Fin n → ℂ) (B : MatrixLinearNs718 D μ₀) : Prop :=
  μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ∧ (ad D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧ (Matrix.of B).rank = matrixLinearDef_510 D μ₀

def IsMatrixLinearEqPred634 (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ (∀ x, a * ad D.L ℝ x = ad D.L ℝ (a *ᵥ x) * a) ∧ (∀ s ∈ matrixLinearDef_1292 D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀

def SchemesCurvesGaloisNs (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsMatrixLinearEqPred634 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, IsMatrixLinearEqPred634 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (χ : Fin n → ℚ) (f : MatrixLinearNs718 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsFrame D μ₀ μ B}
  wt : ∀ μ B, IsFrame D μ₀ μ B → ∀ g : Matrix (Fin (matrixLinearDef_510 D μ₀)) (Fin (matrixLinearDef_510 D μ₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, IsFrame D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ matrixLinearDef_1292 D.L D.w ℂ 2, ∀ μ B, IsFrame D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = OptimalSubvarieties.complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, IsFrame D μ₀ μ B → ∃ C : ℝ, ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def forms : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → MatrixLinearNs718 D μ₀ → ℂ),
    (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def Eqv (μ μ' : Fin n → ℂ) : Prop := ∃ γ ∈ Γ, ∃ s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (Fin n → ℚ)),
  μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad D.L ℂ s)) *ᵥ μ

def IsAbsExistsPred6 (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | μ ∈ OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (Fin n → ℚ))}

def WittSubspaceNs904 (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (IsAbsExistsPred6 D μ₀ U).Nonempty ∧ S = OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) (IsAbsExistsPred6 D μ₀ U)

def ZilberPink : Prop :=
  ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ matrix_linear_nonempty_lem_12 D → SchemesCurvesGaloisNs D μ₀ Γ →
    OptimalSubvarieties.ZilberPinkHolds (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) (WittSubspaceNs904 D μ₀ Γ) (Eqv D Γ) (matrixLinearDef_510 D μ₀ - Module.finrank ℚ D.u)

end MixedShimura

import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticExistsPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs78
open PureShimura ArtinGaloisNs2270 MatrixLinearNs2236 Matrix
variable (S : WittSubspaceNs1120)
structure IsCoreArithmeticExistsPred460 {D D' : PolynomialRingsNs280} (𝒰 : Set (MatrixLinearNs1520 D'.n)) (R : ℕ) (α : PolynomialRingsNs606.MatrixLinearNs898 D D') : Prop where
  hom : D.Hom D' α ∧ ∃ U₀, Top.ArtinGaloisNs1640 D' U₀ ∧ (∀ a, α *ᵥ a ∈ U₀) ∧ (∃ N ≤ R, D'.SchemesCurvesNs30 U₀ N) ∧ ∀ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 3,
    D'.Sub (U₀.map (submoduleDef_162 γ).mulVecLin) → MatrixLinearNs806.MatrixLinearNs1724 (U₀.map (submoduleDef_162 γ).mulVecLin) (R * R ^ 2) → U₀.map (submoduleDef_162 γ).mulVecLin ∈ 𝒰
  mvpoly_poly_tot_deg_le_lem_236 : CombinatoricsGraphNs140 D' R ∧ IsAbsExistsPred154 D' R
  ht : CoreArithmeticNs2530 R (coreArithmeticDef_158 S D D' α) ∧ CoreArithmeticNs2530 R (coreArithmeticDef_2454 S D')
def IsCardSumNePred2 : Prop := ∀ (D : PolynomialRingsNs280) R R' (ι : Type) [Fintype ι] (E : ι → PolynomialRingsNs280) (α : ∀ j, PolynomialRingsNs606.MatrixLinearNs898 D (E j)) (β : ∀ j, PolynomialRingsNs606.MatrixLinearNs898 (E j) D) (𝒰 : ∀ j, Set (MatrixLinearNs1520 (E j).n)),
  ContainsSpecialLinear R → R ≤ R' → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, IsCoreArithmeticExistsPred460 S (𝒰 j) R (α j) ∧ MatrixLinearNs1734 R (β j) ∧ ∀ W ∈ 𝒰 j, CoreArithmeticNs2530 R' (ArtinGaloisStruct516 S (E j) W) ∧ ∀ j', ∀ W' ∈ 𝒰 j',
    CoreArithmeticNs2530 R' (coreArithmeticDef_2890 S (E j) (E j') W W')) → (∀ U y, PureShimura.E.MatrixLinearNs2246 D U y → Minimal (fun V => D.CoreArithmeticNs236 V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → CoreArithmeticNs2530 (A 99 R') (coreArithmeticDef_1390 S D)
end PureShimuraBounds.PolynomialRingsNs78

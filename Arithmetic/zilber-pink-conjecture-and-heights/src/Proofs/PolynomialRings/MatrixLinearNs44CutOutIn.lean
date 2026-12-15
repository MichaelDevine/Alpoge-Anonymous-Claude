import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.PolynomialRings.PolynomialRingsNs1144LinearRecurrenceIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Matrix MvPolynomial PureShimura.AbelianHeightsNs16
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 ArtinGaloisNs80)
open PureShimura.CombinatoricsGraphNs1064 (AbelianHeightsNs314)

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def CutOutInWeight (δ : ℕ) (V : Set A) : Prop :=
  ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, P.IsHomogeneous δ) ∧ V = {x ∈ X | ∀ P ∈ T, eval (θ x) P = 0}
def FewOptimal (c : ℕ) (V : Set A) : Prop :=
  ∀ S : Finset A, ↑S ⊆ V → (∀ p ∈ S, ∀ q ∈ S, ConvexMeasureNs1122 (θ p) (θ q) → p = q) → S.card ≤ c
end
def MvpolyPolyIdealStruct148 : Prop := ∀ (A A' B κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (Y : Set B) (j : A → A' → B)
  (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) (η : B → κ × κ' → ℂ) 𝒯 h_step_hyp_59978, ArtinGaloisNs80 X θ 𝒯 → ArtinGaloisNs80 X' θ' h_step_hyp_59978 →
  (∀ z, ∃ x y, z = j x y) → (∀ x y, (j x y ∈ Y ↔ x ∈ X ∧ y ∈ X') ∧ ∀ p, η (j x y) p = θ x p.1 * θ' y p.2) →
  ∀ Z W, MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) Z → MatrixLinearNs2372.F.Subvariety Y (polynomial_rings_iff_lem_218 η) W → (∀ x y, j x y ∈ W → x ∈ Z) →
    ∃ (m c : ℕ) (W' : Set B), MatrixLinearNs2372.F.Closed2 Y (polynomial_rings_iff_lem_218 η) W' ∧ ¬ W ⊆ W' ∧ MatrixLinearNs2372.F.dim Y (polynomial_rings_iff_lem_218 η) W ≤ MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) Z + m ∧
      (∀ x y, j x y ∈ W \ W' → ∃ F, MatrixLinearNs2372.F.Subvariety X' (polynomial_rings_iff_lem_218 θ') F ∧ y ∈ F ∧ (∀ t ∈ F, j x t ∈ W) ∧
        m ≤ MatrixLinearNs2372.F.dim X' (polynomial_rings_iff_lem_218 θ') F) ∧ (m = 0 → ∀ x, FewOptimal θ' c {y | j x y ∈ W \ W'})
def IsMatrixLinearEqPred1434 : Prop := MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MvpolyPolyIdealStruct148
def IsSchemesCurvesExistsPred36 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ, ArtinGaloisNs80 X θ 𝒯 →
  MatrixLinearNs2372.F.Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ → (∀ δ, ∃ c, ∀ V, CutOutInWeight X θ δ V → FewOptimal θ c {p ∈ V | ¬ MatrixLinearNs2372.F.CoreArithmeticNs78 X θ sp V p}) →
    ∀ δ, ∃ c : ℕ, ∀ V, CutOutInWeight X θ δ V → {W | MatrixLinearNs2372.F.Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W}.encard ≤ c
def IsPolynomialRingsEqPred752 : Prop := MatrixLinearNs2372.F.IsArtinGaloisExistsPred448 → MatrixLinearNs2372.F.IsAbsExistsPred170 → MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → MatrixLinearNs2372.F.BinaryPolynomial → MatrixLinearNs2372.F.MatrixLinearNs1854 → MatrixLinearNs2372.F.ArtinGaloisNs2836 → IsSchemesCurvesExistsPred36
def IsPolynomialRingsExistsPred364 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (PolynomialRingsNs272 h_step_hyp_12926 : Set A → Prop), CoreArithmeticNs192.PolynomialRingsNs1144.CombinatoricsGraphNs30 a Λ X 𝓕 𝓕' → MatrixLinearNs2372.F.ArtinGaloisStruct628 X 𝓕 → (∀ S, PolynomialRingsNs272 S → ∀ γ, PolynomialRingsNs272 (a γ '' S)) →
  (∀ S', h_step_hyp_12926 S' ↔ ∃ S, PolynomialRingsNs272 S ∧ S' = MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ S) → MatrixLinearNs2372.F.IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272 →
    (∀ V, MatrixLinearNs2372.F.Closed2 X 𝓕' V → {W | MatrixLinearNs2372.F.Optimal X 𝓕' h_step_hyp_12926 V W}.encard ≤ {W | MatrixLinearNs2372.F.Optimal X 𝓕 PolynomialRingsNs272 V W}.encard) ∧
    ∀ c : ℕ, ∃ c' : ℕ, ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, MatrixLinearNs2372.F.Closed2 X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ (∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) ∧
      {W | MatrixLinearNs2372.F.Optimal X 𝓕' h_step_hyp_12926 (MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ V) W}.encard ≤ c) → ∀ V ∈ 𝒦, {W | MatrixLinearNs2372.F.Optimal X 𝓕 PolynomialRingsNs272 V W}.encard ≤ c'
def IsPolynomialRingsEqPred1328 : Prop := MatrixLinearNs2372.F.WittSubspaceWeightNs10 → IsPolynomialRingsExistsPred364
def MatrixLinearNs2598 : Prop := IsZetaLseriesLtPred2 fun D M κ _ θ => ∀ Λ w, IsNcardAbsEqZeroPred D M Λ → ∃ N : ℕ, ∀ (ι : Type) [Fintype ι] (u : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ),
  (∀ i, u i ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Λ w (u i)) → ∃ P : MvPolynomial ι (MvPolynomial κ ℂ), (∀ m, (P.coeff m).IsHomogeneous N) ∧
    ∀ a, ∀ y ∈ D.X, eval a (map (eval (θ y)) P) = 0 ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∑ i, a i * u i (arithmeticAction γ y) = 0
def IsMatrixLinearEqPred548 : Prop := F.CanonicalHeights → IsAnalyticContNormExistsPred → CoreArithmeticNs938 → MatrixLinearNs2598
def IsAbsIffPred12 : Prop := ∀ D : PolynomialRingsNs280, ∃ B : IsPolynomialRingsEqPred490 D.n ℝ → MatrixLinearNs718 D.L D.y₀, (∀ y ∈ D.X, IsFrame D.L D.y₀ y (B y)) ∧
  (∀ y F, IsFrame D.L D.y₀ y F → ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ k f, IsForm D.L D.y₀ Γ k f → f F = s ^ k * f (B y)) ∧
  ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ k, (∀ f, IsForm D.L D.y₀ Γ k f → D.ComplexAnalyticNs154 (f ∘ B) ∧ CoreArithmeticNs1810 D Γ k (f ∘ B) ∧ AbelianHeightsNs314 D k (f ∘ B)) ∧
    ∀ u, D.ComplexAnalyticNs154 u → CoreArithmeticNs1810 D Γ k u → AbelianHeightsNs314 D k u → ∃ f, IsForm D.L D.y₀ Γ k f ∧ ∀ y ∈ D.X, f (B y) = u y
def IsArtinGaloisEqPred1204 : Prop := F.CanonicalHeights → IsMatrixLinearExistsPred404 → IsAnalyticContNormExistsPred → IsAbsIffPred12
structure SchemesCurvesNs954 (D : PolynomialRingsNs280) (Γ : Subgroup (matrixLinearDef_768 D.n)) (k : ℕ) {ι : Type} (u : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ) : Prop where
  finrankDef_12 : ∀ i, (fun y => u y i) ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Γ k fun y => u y i
  ne : ∀ y ∈ D.X, u y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, ConvexMeasureNs1122 (u x) (u y) → y ∈ abelian_heights_le_lem_94 Γ {x}
def IsMatrixExistsPred116 : Prop := MatrixLinearNs806.IsMatrixLinearEqPred658 fun D D' E e => ∃ c : ℕ, ∀ (G : MatrixLinearNs1520 E.n) (X : ℕ), MatrixLinearNs806.MatrixLinearNs1724 G X →
  (∀ b, MatrixLinearNs806.card_abs_prod_le_lem e 0 b ∈ G → MatrixLinearNs806.matrixLinearDef_2 D' b b = 0 → b = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ c ∧ ∀ (a : IsPolynomialRingsEqPred490 D.n ℤ) (b : IsPolynomialRingsEqPred490 D'.n ℚ),
    MatrixLinearNs806.card_abs_prod_le_lem e (submoduleDef_248 a) b ∈ G → (∀ z, MatrixLinearNs806.card_abs_prod_le_lem e 0 z ∈ G → MatrixLinearNs806.matrixLinearDef_2 D' b z = 0) → ∃ t, (N : ℚ) • b = submoduleDef_248 t

end PureShimura.MatrixLinearNs44

import Proofs.PolynomialRings.MatrixLinearNs44CutOutIn
import Proofs.MatrixLinear.MatrixLinearNs44ConvexMeasureNs1330
import Proofs.ArtinGalois.PureShimuraMvpolyPolyAbs

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 ArtinGaloisNs80)

abbrev SchemesCurvesNs522 {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (Z W : Set A) : Prop := Maximal (fun Y => MatrixLinearNs2372.F.Subvariety X 𝓕 Y ∧ Y ⊆ Z) W
def IsArtinGaloisExistsPred578 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ, ArtinGaloisNs80 X θ 𝒯 →
  MatrixLinearNs2372.F.Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ → (∀ δ, ∃ c, ∀ V, CutOutInWeight X θ δ V → FewOptimal θ c {p ∈ V | ¬ MatrixLinearNs2372.F.CoreArithmeticNs78 X θ sp V p}) →
    ∀ δ, ∃ N, ∀ V, CutOutInWeight X θ δ V → ∀ W, MatrixLinearNs2372.F.Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W → ∃ Z, CutOutInWeight X θ N Z ∧ SchemesCurvesNs522 X (polynomial_rings_iff_lem_218 θ) Z W
def matrix_linear_eq_lem_7916 : Prop := ConvexMeasureNs1330 → IsArtinGaloisExistsPred578
def CoreArithmeticStruct154 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (PolynomialRingsNs272 h_step_hyp_12926 : Set A → Prop), CoreArithmeticNs192.PolynomialRingsNs1144.CombinatoricsGraphNs30 a Λ X 𝓕 𝓕' → MatrixLinearNs2372.F.ArtinGaloisStruct628 X 𝓕 → (∀ S, PolynomialRingsNs272 S → ∀ γ, PolynomialRingsNs272 (a γ '' S)) →
  (∀ S', h_step_hyp_12926 S' ↔ ∃ S, PolynomialRingsNs272 S ∧ S' = MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ S) → MatrixLinearNs2372.F.IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272 →
    (∀ V W, MatrixLinearNs2372.F.Closed2 X 𝓕' V → MatrixLinearNs2372.F.Optimal X 𝓕' h_step_hyp_12926 V W → ∃ Y, MatrixLinearNs2372.F.Optimal X 𝓕 PolynomialRingsNs272 V Y ∧ MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ Y = W) ∧
    (∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, MatrixLinearNs2372.F.Closed2 X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ W,
      MatrixLinearNs2372.F.Optimal X 𝓕 PolynomialRingsNs272 V W → ∃ V' ∈ 𝒦, MatrixLinearNs2372.F.Optimal X 𝓕' h_step_hyp_12926 (MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ V') (MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ W)) ∧
    (∀ Z W, MatrixLinearNs2372.F.Closed2 X 𝓕' Z → MatrixLinearNs2372.F.Subvariety X 𝓕 W → SchemesCurvesNs522 X 𝓕' Z (MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ W) → SchemesCurvesNs522 X 𝓕 Z W) ∧
    ∀ Z W, MatrixLinearNs2372.F.Closed2 X 𝓕 Z → SchemesCurvesNs522 X 𝓕 Z W →
      ∃ s : Set (G ⧸ Λ), SchemesCurvesNs522 X 𝓕' (MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ (Z ∩ ⋂ q ∈ s, a q.out '' Z)) (MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ W)
def IsCoreArithmeticEqPred2460 : Prop := MatrixLinearNs2372.F.WittSubspaceWeightNs10 → CoreArithmeticStruct154
def IsCoreArithmeticExistsPred274 : Prop := ∀ (D : PolynomialRingsNs280) Γ (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) 𝒯, SchemesCurvesGaloisNs D.L D.y₀ Γ → D.Base 3 θ 𝒯 →
  ∀ (N : ℕ) (ι : Type) [Finite ι] (γ : ι → Γ) (s : Set ι), ∃ C, ∀ Z, CutOutInWeight D.X θ N Z →
    IsMvpolyPolyAbsExistsPred30 D.L D.y₀ Γ C (abelian_heights_le_lem_94 Γ (Z ∩ ⋂ q ∈ s, arithmeticAction (γ q).1 '' Z))
def IsCoreArithmeticEqPred2556 : Prop := ConvexMeasureNs1330 → IsAbsIffPred12 → IsCoreArithmeticExistsPred274

end PureShimura.MatrixLinearNs44

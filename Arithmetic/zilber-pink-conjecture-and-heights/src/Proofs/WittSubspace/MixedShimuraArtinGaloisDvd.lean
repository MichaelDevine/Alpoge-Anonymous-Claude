import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticExists
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs412 ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 IsCoreArithmeticExistsPred482)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open CoreArithmeticNs3622
def _root_.WittSubspaceNs918.IsArtinGaloisDvdPred (inf_place_fld_8 : ℕ) (Q : ∀ (g r _M : ℕ) (_ : OptimalSubvarieties.Sub r) (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  ArtinGaloisNs298.IsPolynomialRingsEqPred918 inf_place_fld_8 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (artin_galois_exists_lem_240 𝒟.θ θ)
def _root_.WittSubspaceNs918.IsArtinGaloisDvdPred2 (inf_place_fld_8 : ℕ) (S : WittSubspaceNs1120) (Q : ∀ (g r _M : ℕ) (_ : OptimalSubvarieties.Sub r) (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  ArtinGaloisNs298.IsPolynomialRingsEqPred918 inf_place_fld_8 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : CoreArithmeticNs3622 g, Q g r M 𝔲 B _ (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M))
def _root_.WittSubspaceNs918.IsArtinGaloisIffPred40 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred inf_place_fld_8 fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, MatrixLinearNs2372.F.ArtinGaloisNs80 (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, ConvexMeasureNs1122 (θ x) (θ z) ↔ z ∈ abelian_heights_le_lem_94 M (submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator _ 𝔲, ⊥) x)
def _root_.WittSubspaceNs918.IsMatrixLinearEqPred1630 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred inf_place_fld_8 fun g r M 𝔲 B _ _ θ => ∀ l x, ArtinGaloisNs1668 l x → OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 →
  MatrixLinearNs2372.F.Subvariety (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) ∧
    MatrixLinearNs2372.F.dim (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) + Module.finrank ℚ 𝔲 = finrankDef_12 l x
def _root_.WittSubspaceNs918.IsArtinGaloisExistsPred542 (inf_place_fld_8 : ℕ) : Prop := ∀ g, ArtinGaloisNs298.PolynomialRingsNs256 inf_place_fld_8 g fun M => 3 ∣ M → ∀ r (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, ArtinGaloisNs2220 x → (∀ t ∈ Metric.ball (0 : ℂ) 1, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, ArtinGaloisNs1668 l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ submoduleAbsDef l (x 0)) ∧ ∀ a b,
    IsMvpolyPolyMatrixExistsPred142 a (fun t => Sum.elim (artinGaloisDef_934 (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    IsMvpolyPolyMatrixExistsPred142 b (fun t => MatrixLinearNs2372.F.linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ (x t)) → finrankDef_12 l (x 0) + 1 ≤ a + b
def _root_.WittSubspaceNs918.IsCardExistsPred104 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred inf_place_fld_8 fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), MatrixLinearNs2372.F.Closed2 (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ MatrixLinearNs2372.F.dim (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (coreArithmeticDef_62 M 𝔲 p) = k ∧ OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticExistsPred424 𝔲 N s.1 p.1 ∧ CoreArithmeticNs1070 B.E N (B.IsMatrixLinearLePred p) (B.IsMatrixLinearLePred s)) →
    (∀ p ∈ F, ∀ q ∈ F, ConvexMeasureNs1122 (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, MatrixLinearNs2372.F.CoreArithmeticNs78 (B.X r) θ (coreArithmeticDef_62 M 𝔲) V p
def _root_.WittSubspaceNs918.IsArtinGaloisEqPred130 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred inf_place_fld_8 fun _ r M 𝔲 B _ _ θ => MatrixLinearNs2372.F.AbelianHeightsNs6 (B.X r) θ (coreArithmeticDef_62 M 𝔲) (CoreArithmeticNs2664 M)
def _root_.WittSubspaceNs918.IsArtinGaloisExistsPred122 (inf_place_fld_8 : ℕ) (S : WittSubspaceNs1120) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred2 inf_place_fld_8 S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ MatrixLinearNs2372.F.Spec (B.X r) θ (PolynomialRingsNs272 M 𝔲) (coreArithmeticDef_62 M 𝔲) (CoreArithmeticNs2664 M) ζ
def _root_.WittSubspaceNs918.IsArtinGaloisExistsPred366 (inf_place_fld_8 : ℕ) (S : WittSubspaceNs1120) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred2 inf_place_fld_8 S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  MatrixLinearNs2372.F.Closed2 (B.X r) (MatrixLinearNs2372.F.IsMvpolyPolyCoeffExistsPred32 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, MatrixLinearNs2372.F.PolynomialRingsDegreesNs K d (θ p) →
    ¬ MatrixLinearNs2372.F.CoreArithmeticNs78 (B.X r) θ (coreArithmeticDef_62 M 𝔲) V p → CoreArithmeticNs2664 M (coreArithmeticDef_62 M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      MatrixLinearNs2372.F.ArtinGaloisNs4 (B.X r) θ σ p p' ∧ (IsCoreArithmeticExistsPred482 𝔲 c p'.1 ∨ H.ConvexMeasurePermNs B.D p'.2 c)
end MixedShimura
end
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 IsMvpolyPolyCoeffExistsPred32 AlgebraicNumbers)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.WittSubspaceNs918.IsAbsMemPred24 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred inf_place_fld_8 fun _ r _ _ B _ _ θ => ∀ W, MatrixLinearNs806.ConvexMeasureGenNs B.E 3 W → MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) {x ∈ B.X r | B.IsMatrixLinearLePred x ∈ W}
def _root_.WittSubspaceNs918.IsWittSubspaceExistsPred40 (inf_place_fld_8 : ℕ) (S : WittSubspaceNs1120) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred2 inf_place_fld_8 S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', MatrixLinearNs2372.F.ArtinGaloisNs4 (B.X r) θ σ x x') ∧ ∀ x', MatrixLinearNs2372.F.ArtinGaloisNs4 (B.X r) θ σ x x' → ∃ u, (S.C B.E).SchemesCurvesNs244 σ (B.IsMatrixLinearLePred x) (B.IsMatrixLinearLePred x') u
def _root_.WittSubspaceNs918.IsWittSubspaceMemPred10 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred inf_place_fld_8 fun g r M 𝔲 B _ _ θ => ∀ V (Z : OptimalSubvarieties.CoreArithmeticStepNs2 g r M 𝔲) (x : ℂ → B.P r), MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) V → ArtinGaloisNs2220 x →
  (x 0).1 ∈ Z.CoreArithmeticNs16 → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, ArtinGaloisNs1668 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef l (x 0)) → IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (l ⊓ tensorLiouvilleDef_70 𝔲 (x 0)) (x 0)) fun t => diff_deriv_eq_lem (x t)) →
    MatrixLinearNs2372.F.CoreArithmeticNs78 (B.X r) θ (coreArithmeticDef_62 M 𝔲) V (x 0)
def _root_.WittSubspaceNs918.IsAbsMemPred60 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred inf_place_fld_8 fun _ r M 𝔲 B _ _ θ => ∀ V, MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) V → ∀ p ∈ V,
  ¬ MatrixLinearNs2372.F.CoreArithmeticNs78 (B.X r) θ (coreArithmeticDef_62 M 𝔲) V p → OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticMemPred42 𝔲 {T | (T, p.2) ∈ V} p.1
def _root_.WittSubspaceNs918.IsWittSubspaceDvdPred (inf_place_fld_8 : ℕ) (Q : ∀ (g r M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (_ : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ], (IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ArtinGaloisNs298.IsPolynomialRingsEqPred918 inf_place_fld_8 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def _root_.WittSubspaceNs918.IsWittSubspaceIffPred12 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsWittSubspaceDvdPred inf_place_fld_8 fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, MatrixLinearNs2372.F.ArtinGaloisNs80 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, MatrixLinearNs2372.F.Closed2 (B.X r) (IsMvpolyPolyCoeffExistsPred32 (artin_galois_exists_lem_240 𝒟.θ θ) K) W ↔
      MatrixLinearNs2372.F.Closed2 (B.X r) (IsMvpolyPolyCoeffExistsPred32 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) K) W ∧ ∀ x ∈ W, submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 𝒟.θ θ x) ≤ OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ x) ∧
      OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ x) ≤ OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) x ⊆ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) K x →
        OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ x) = OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, OptimalSubvarieties.MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs2372.F.CoreArithmeticNs262 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = matrix_linear_eq_lem_120 γ δ x
def _root_.WittSubspaceNs918.IsWittSubspaceEqPred1074 (inf_place_fld_8 : ℕ) : Prop := ∀ g, ArtinGaloisNs298.PolynomialRingsNs256 inf_place_fld_8 g fun M => ∀ r (𝔩 : MatrixLinearNs2372.Lie (g + r)) T, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T →
  MatrixLinearNs2372.F.Closed2 (OptimalSubvarieties.absDef_574 g r) (polynomial_rings_iff_lem_218 (OptimalSubvarieties.co M)) (MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔩 T))
def _root_.WittSubspaceNs918.IsWittSubspaceExistsPred286 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsWittSubspaceDvdPred inf_place_fld_8 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, ArtinGaloisNs1668 l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ submoduleAbsDef l x, OptimalSubvarieties.artinGaloisDef_56 K (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ z) ≤ finrankDef_12 l x
def _root_.WittSubspaceNs918.matrix_linear_eq_lem_1086 (inf_place_fld_8 : ℕ) : Prop := IsComplexAnalyticExistsPred34 → IsFinrankIffPred4 → IsAnalyticConvexDetIffPred → WittSubspaceNs918.IsWittSubspaceIffPred12 inf_place_fld_8 → IsCompactClosedAbsExistsPred → WittSubspaceNs918.IsWittSubspaceExistsPred286 inf_place_fld_8 → WittSubspaceNs918.IsMatrixLinearEqPred1630 inf_place_fld_8
def _root_.WittSubspaceNs918.IsMatrixLinearEqPred2018 (inf_place_fld_8 : ℕ) : Prop := IsFinrankExistsPred106 → IsComplexAnalyticExistsPred34 → IsComplexAnalyticExistsPred22 → IsFinrankIffPred4 → IsAnalyticConvexDetIffPred → IsAnalyticEventuallyPred → IsComplexAnalyticExistsPred72 → WittSubspaceNs918.IsArtinGaloisIffPred40 inf_place_fld_8 → WittSubspaceNs918.IsWittSubspaceIffPred12 inf_place_fld_8 → WittSubspaceNs918.IsMatrixLinearEqPred1630 inf_place_fld_8 → IsAbsMemPred50 → IsComplexAnalyticLtPred4 → ∀ S, WittSubspaceNs918.IsWittSubspaceExistsPred40 inf_place_fld_8 S → WittSubspaceNs918.IsArtinGaloisExistsPred122 inf_place_fld_8 S
def _root_.WittSubspaceNs918.IsWittSubspaceDvdPred6 (inf_place_fld_8 : ℕ) : Prop := ∀ g, ArtinGaloisNs298.PolynomialRingsNs256 inf_place_fld_8 g fun M => 3 ∣ M → ∀ r 𝔲 h_step_hyp_2372 (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (h_step_hyp_48896 : OptimalSubvarieties.TensorLiouvilleNs16 g r M h_step_hyp_2372) (B B' : CoreArithmeticNs3622 g) (E₂ : PolynomialRingsNs280) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) (θ' : IsPolynomialRingsEqPred490 B'.D.n ℝ → κ' → ℂ) 𝒯 h_step_hyp_59978 (K : Subfield ℂ),
  MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' h_step_hyp_59978 → AlgebraicNumbers ≤ K → (∀ y, B.D.CombinatoricsGraphNs366 y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.CombinatoricsGraphNs366 y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 Y → ∃ T T', Y = OptimalSubvarieties.zmodDef_96 T T' ∧
    ∀ Z ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T, ∀ Z' ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g h_step_hyp_2372) T', OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (OptimalSubvarieties.zmodDef_96 Z Z')) →
  MatrixLinearNs2372.F.Closed2 (B.X r ×ˢ B'.X r) (IsMvpolyPolyCoeffExistsPred32 (fun x (i : _ × _) => artin_galois_exists_lem_240 𝒟.θ θ x.1 i.1 * artin_galois_exists_lem_240 h_step_hyp_48896.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ abelian_heights_le_lem_94 M {p.1}, ∃ z' ∈ abelian_heights_le_lem_94 M {p.2}, CoreArithmeticNs6 B B' e₂ 𝔥 G z z'}
def _root_.WittSubspaceNs918.IsPolynomialRingsEqPred1028 (inf_place_fld_8 : ℕ) : Prop := IsSubmoduleAbsExistsPred50 → IsComplexAnalyticExistsPred34 → IsComplexAnalyticExistsPred22 → IsFinrankIffPred4 → IsAnalyticEventuallyPred → WittSubspaceNs918.IsArtinGaloisIffPred40 inf_place_fld_8 → WittSubspaceNs918.IsWittSubspaceIffPred12 inf_place_fld_8 → WittSubspaceNs918.IsMatrixLinearEqPred1630 inf_place_fld_8 → MeasurableExpNormStruct → WittSubspaceNs918.IsWittSubspaceMemPred10 inf_place_fld_8 → IsMvpolyPolyCardExistsPred24 → WittSubspaceNs918.IsCardExistsPred104 inf_place_fld_8 ∧ WittSubspaceNs918.IsArtinGaloisEqPred130 inf_place_fld_8
def _root_.WittSubspaceNs918.IsMatrixLinearEqPred1128 (inf_place_fld_8 : ℕ) (Q : ∀ (S : WittSubspaceNs1120) (g M : ℕ), (∀ a : MatrixLinearNs1568 g M, CoreArithmeticNs1898 S a) → MatrixLinearNs1568 g M → Prop) : Prop :=
  ∀ (S : WittSubspaceNs1120) g, ArtinGaloisNs298.PolynomialRingsNs256 inf_place_fld_8 g fun M => 3 ∣ M → ∀ f a, Q S g M f a
def _root_.WittSubspaceNs918.IsWittSubspaceExistsPred98 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsMatrixLinearEqPred1128 inf_place_fld_8 fun _ g M f a => ∀ (l : a.B.L a.r) x₀, ArtinGaloisNs1668 l x₀ → OptimalSubvarieties.subsetEqualIndicator g a.𝔲 ≤ l.1 →
  ∃ 𝔮 val_fld_1926 val_fld_1400 val_fld_376 t, ∃ (E' : PolynomialRingsNs280), ∃ e', ∃ h : MatrixLinearNs806.MatrixLinearStruct24 (E := E') e', OptimalSubvarieties.ConvexMeasureNs80 𝔮 l.1 val_fld_1926 val_fld_1400 ∧
    (∀ x, ArtinGaloisNs1668 l x → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 ∧ finrankDef_12 l x = finrankDef_12 l x₀ ∧ ∃ x', PolynomialRingsNs1906 l val_fld_1926 t x x') ∧
    ∃ R : (f a).coreArithmeticDef_62.MatrixLinearNs100 (f ⟨a.r, val_fld_1400, val_fld_376, a.B.up h⟩).coreArithmeticDef_62, R.lam + Module.finrank ℚ a.𝔲 = finrankDef_12 l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ abelian_heights_le_lem_94 M {p}, ∃ x' ∈ abelian_heights_le_lem_94 (B := a.B.up h) M {p'}, PolynomialRingsNs1906 l val_fld_1926 t x x'
def _root_.WittSubspaceNs918.IsMvpolyPolyMatrixExistsPred34 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsArtinGaloisDvdPred inf_place_fld_8 fun _ r M 𝔲 B _ _ θ => MatrixLinearNs2372.F.IsAbsExistsPred300 (B.X r) (polynomial_rings_iff_lem_218 θ) (CoreArithmeticNs3754 M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
end MixedShimura
end
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_1040)
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_106 sym IsSubmoduleMatrixMemPred)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 MatrixLinearNs1134 ComplexAnalyticNs122 AnalyticMatrixStruct AnalyticMvpolyPolyStruct WittSubspaceNs134 complexAnalyticDef_136)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsAbelianHeightsExistsPred94)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.WittSubspaceNs918.IsMvpolyPolyWeightedHomogExistsPred42 (inf_place_fld_8 : ℕ) : Prop := ArtinGaloisNs298.IsPolynomialRingsEqPred918 inf_place_fld_8 fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : AlgClosureLoc10) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ OptimalSubvarieties.absDef_574 g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    OptimalSubvarieties.MatrixLinearNs1842.hasDerivDef_8 M ∈ k → (∀ i, IsMvpolyPolyCoeffNeZeroPred (𝒟.θ T) i ∈ k) → OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs1702 M T k₁ y → OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1586 M 𝔲 T → OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticMemPred42 𝔲 V T →
    ConvexMeasureNs1494 k (OptimalSubvarieties.MatrixLinearNs1842.WittSubspaceNs24 M 𝔲 T) t → ht y ≤ C * (discrFinrankLogDef_6 k + t + Module.finrank ℚ k + ht a)
end MixedShimura
end
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.WittSubspaceNs918.IsPolynomialRingsPropPred60 (inf_place_fld_8 : ℕ) (Q : ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (_ : IsPolynomialRingsEqPred490 n ℂ) (κ : Type) [Fintype κ], (IsPolynomialRingsEqPred490 n ℂ → κ → ℂ) → Subgroup (matrixLinearDef_768 n) → Prop) : Prop :=
  WittSubspaceNs918.IsArtinGaloisDvdPred inf_place_fld_8 fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : CoreArithmeticNs40 D μ₀ r B 𝔲) Γ, μ₀ ∈ matrix_linear_nonempty_lem_12 D → e.IsComplexAnalyticIffPred M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def _root_.WittSubspaceNs918.IsMatrixExistsPred140 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsPolynomialRingsPropPred60 inf_place_fld_8 fun _ D μ₀ _ _ Θ _ => ∀ W, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 Θ) W → MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (IsNormAbsExistsPred8 D μ₀) W
def _root_.WittSubspaceNs918.IsWittSubspaceEqPred1246 (inf_place_fld_8 : ℕ) : Prop := WittSubspaceNs918.IsPolynomialRingsPropPred60 inf_place_fld_8 fun _ D μ₀ _ _ Θ Γ => ∀ W, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) W → MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 Θ) W
end MixedShimura
end
namespace WittSubspaceNs918
def IsCoreArithmeticEqPred714 (inf_place_fld_8 : ℕ) : Prop := ∀ g, ArtinGaloisNs298.PolynomialRingsNs256 inf_place_fld_8 g fun M => ∀ r, OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticExistsPred458 g r M fun _ _ _ => True
structure MatrixLinearNs380 (inf_place_fld_8 : ℕ) : Prop where
  (good : OptimalSubvarieties.IsMatrixExistsPred246 inf_place_fld_8) (matrix_linear_eq_zero_lem_420 : OptimalSubvarieties.IsMatrixMemPred8 inf_place_fld_8) (pair : OptimalSubvarieties.IsMvpolyPolyCoeffIffPred10 inf_place_fld_8) (as : OptimalSubvarieties.IsMatrixExistsPred24 inf_place_fld_8)
end WittSubspaceNs918

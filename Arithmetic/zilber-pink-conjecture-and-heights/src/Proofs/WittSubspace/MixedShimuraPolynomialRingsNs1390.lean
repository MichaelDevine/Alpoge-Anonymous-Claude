import Proofs.ComplexAnalytic.MixedShimuraMatrixLinearEq
import Proofs.ComplexAnalytic.GCoreArithmeticNs1836
import Proofs.MatrixLinear.MatrixLinearNs1216MatrixLinearNs2678
import Proofs.ComplexAnalytic.ZComplexAnalyticLt
import Proofs.MatrixLinear.MatrixLinearNs1428CoeffMvpolyPoly

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_1040)
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_106 sym IsSubmoduleMatrixMemPred)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 MatrixLinearNs1134 ComplexAnalyticNs122 AnalyticMatrixStruct AnalyticMvpolyPolyStruct WittSubspaceNs134 complexAnalyticDef_136)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsAbelianHeightsExistsPred94)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure PolynomialRingsNs1390 {g : ℕ} (B : CoreArithmeticNs3622 g) (r L M : ℕ) where
  c : ComplexAnalyticNs6.ComplexAnalyticNs30 B.D
  ε : OptimalSubvarieties.artin_galois_eq_lem_4852 g r L →* ℤˣ
  a : OptimalSubvarieties.artin_galois_eq_lem_4852 g r L × B.D.core_arithmetic_eq_of_matrix_lem_476 M → (complexAnalyticDef_106 (g + r) ⊕ Fin c.N → ℂ) → complexAnalyticDef_106 (g + r) ⊕ Fin c.N → ℂ
  ρ : OptimalSubvarieties.artin_galois_eq_lem_4852 g r L × B.D.core_arithmetic_eq_of_matrix_lem_476 M →* Matrix (artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) (artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) ℤ
  (MatrixLinearNs1262 WittSubspaceNs282 : Matrix (artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) (artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) (MvPolynomial (complexAnalyticDef_106 (g + r) ⊕ Fin c.N) ℂ))
  op : IsOpen {v : complexAnalyticDef_106 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs1970 g r ∧ v ∘ .inr ∈ c.Ω}
  law : ∀ v ∈ {v : complexAnalyticDef_106 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs1970 g r ∧ v ∘ .inr ∈ c.Ω}, a 1 v = v ∧ ∀ γ,
    a γ v ∈ {v : complexAnalyticDef_106 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs1970 g r ∧ v ∘ .inr ∈ c.Ω} ∧ AnalyticAt ℂ (a γ) v ∧
      ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : WittSubspaceNs282 * MatrixLinearNs1262 = 1 ∧ fromBlocks (fromBlocks 0 0 0 1 : MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℂ) 0 0 (B.D.mvpoly_poly_coeff_ne_zero_lem B.D.y₀) *
    fromBlocks (fromBlocks 0 0 0 1 : MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℂ) 0 0 (B.D.mvpoly_poly_coeff_ne_zero_lem B.D.y₀) = fromBlocks (fromBlocks 0 0 0 1) 0 0 (B.D.mvpoly_poly_coeff_ne_zero_lem B.D.y₀)
  ha : ∀ γ v, a γ v = Sum.elim (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 γ.1.1 (v ∘ .inl)) (c.cd (arithmeticAction γ.2.1 (c.pt (v ∘ .inr)))) ∧
    ρ γ = fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1
  hT : ∀ v, MatrixLinearNs1262.map (eval v) = fromBlocks (fromBlocks 1 (sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (c.B *ᵥ v ∘ .inr)) ∧
    WittSubspaceNs282.map (eval v) = fromBlocks (fromBlocks 1 (-sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (-(c.B *ᵥ v ∘ .inr)))
section
variable {g r L M : ℕ} {B : CoreArithmeticNs3622 g} (G : PolynomialRingsNs1390 B r L M)
abbrev PolynomialRingsNs1390.polynomial_rings_eq_lem_2166 : CoreArithmeticNs1034 := ⟨_, _, _, _, G.a, G.ρ, G.MatrixLinearNs1262, G.WittSubspaceNs282, _, G.op, G.law, G.inv⟩
def PolynomialRingsNs1390.IsConvexMeasureExistsPred2 (v : complexAnalyticDef_106 (g + r) ⊕ Fin G.c.N → ℂ) : B.P r := (sym (v ∘ .inl), G.c.pt (v ∘ .inr))
end
def IsWittSubspaceLtPred24 (Q : ∀ (g r L M : ℕ) (B : CoreArithmeticNs3622 g), PolynomialRingsNs1390 B r L M → Prop) : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun L => ∀ r M B G, 3 ∣ L → 0 < M → 3 ∣ M → Q g r L M B G
def IsWittSubspaceExistsPred90 : Prop := ∀ g r L M (B : CoreArithmeticNs3622 g) ε, ∃ G : PolynomialRingsNs1390 B r L M, G.ε = ε
def IsWittSubspaceExistsPred196 : Prop := ∀ g r L M M' (B : CoreArithmeticNs3622 g) c₀ (X : OptimalSubvarieties.MatrixLinearNs1428.ComplexAnalyticNs30 g r M' L c₀) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) 𝒯 k₀,
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → ∀ x ∈ B.X r, MatrixLinearNs2372.MatrixLinearNs1428.mvpolyPolySuppDef_10 x.1 ∈ X.U.Ω → θ x.2 k₀ ≠ 0 →
  ∃ (G : PolynomialRingsNs1390 B r L M) (U : MatrixLinearNs1134 G.polynomial_rings_eq_lem_2166 (Fin X.n ⊕ Option κ)) (v₁ : _) (C : ComplexAnalyticNs122 U v₁), G.IsConvexMeasureExistsPred2 v₁ = x ∧ U.Γ = ⊤ ∧ ComplexAnalyticNs6.CoreArithmeticNs82 U ∧
    (∃ P, ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred U P) ∧ (∀ v ∈ U.Ω, v ∘ .inl ∈ X.U.Ω ∧ U.x v ∘ .inl = X.U.x (v ∘ .inl) ∧ θ (G.IsConvexMeasureExistsPred2 v).2 k₀ ≠ 0 ∧
      ∀ k, U.x v (.inr (some k)) = linear_recurrence_le_lem θ k₀ (G.IsConvexMeasureExistsPred2 v).2 k) ∧ (∀ p, ∃ k, C.f (.inr p) = .inr (some k)) ∧
    (∀ p, C.f (.inl p) = .inl (X.C.f p)) ∧ ∀ v ∈ C.W, ∃ Y, C.G v = fromBlocks (X.C.IsPrimeAbsMemPred (v ∘ .inl)) 0 0 Y
def IsWittSubspaceExistsPred206 : Prop := IsWittSubspaceLtPred24 fun _ _ _ _ B G => ∃ R : H.CoreArithmeticInjNs2 B.E G.polynomial_rings_eq_lem_2166, ∀ j v, R.pt j v = B.IsMatrixLinearLePred (G.IsConvexMeasureExistsPred2 v)
def IsWittSubspaceExistsPred190 : Prop := IsWittSubspaceLtPred24 fun g _ _ _ B G => ∃ R : AnalyticMatrixStruct G.polynomial_rings_eq_lem_2166 ((artinGaloisDef_1040 g ⊕ Fin B.D.n) ⊕ Unit),
  (∀ γ, R.ρ γ = fromBlocks (fromBlocks (OptimalSubvarieties.artin_galois_mem_lem_1100 γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
    ∀ v, R.K v = fromBlocks (fromBlocks (MatrixLinearNs2372.artinGaloisDef_132 (OptimalSubvarieties.tau_2 (G.IsConvexMeasureExistsPred2 v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.IsConvexMeasureExistsPred2 v).2)) 0 0 0
def IsMvpolyPolySubmoduleExistsPred22 : Prop := IsWittSubspaceLtPred24 fun _ _ _ _ B G => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G.polynomial_rings_eq_lem_2166 d e)) Γ
  (𝔥 : Submodule ℂ (ComplexAnalyticNs6.AbelianHeightsNs14 G.polynomial_rings_eq_lem_2166 ℂ)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S → IsSubmoduleMatrixMemPred 𝔥 → (∀ γ ∈ Γ, MatrixLinearNs2372.MatrixLinearNs1428.IsAbelianHeightsExistsPred94 𝔥 (complexAnalyticDef_136 ℂ γ)) →
  (∀ b ∈ 𝔥, b.toBlocks₁₂ = 0 ∧ b.toBlocks₂₁ = 0) → ∃ U : MatrixLinearNs1520 B.E.n, (∀ p ∈ S, B.E.CoreArithmeticNs236 U (B.IsMatrixLinearLePred (G.IsConvexMeasureExistsPred2 p.2.1)) ∧
    ∀ q ∈ S, B.IsMatrixLinearLePred (G.IsConvexMeasureExistsPred2 q.2.1) ∈ B.E.submoduleAbsDef U (B.IsMatrixLinearLePred (G.IsConvexMeasureExistsPred2 p.2.1))) ∧
    ∀ a, MatrixLinearNs806.card_abs_prod_le_lem B.e 0 a ∈ U → fromBlocks 0 0 0 ((ad B.D.L ℚ a).map (Rat.cast : ℚ → ℂ)) ∈ 𝔥
def IsWittSubspaceEqPred490 : Prop := ComplexAnalyticNs6.IsMvpolyPolySumExistsPred16 → H.IsMvpolyPolyExistsPred290 → IsWittSubspaceExistsPred206 → IsWittSubspaceExistsPred190 → IsMvpolyPolySubmoduleExistsPred22
def IsMatrixLinearEqPred1688 : Prop := OptimalSubvarieties.MatrixLinearNs1428.IsComplexAnalyticExistsPred46 → OptimalSubvarieties.MatrixLinearNs1428.IsPolynomialRingsEqPred1350 → ComplexAnalyticNs6.MatrixLinearNs1506 → ComplexAnalyticNs6.IsComplexAnalyticEqPred148 → ComplexAnalyticNs6.IsComplexAnalyticEqPred184 → ComplexAnalyticNs6.IsPolynomialRingsLePred174 → IsFinrankIffPred4 → IsAnalyticEventuallyPred → IsComplexAnalyticIffPred4 → IsWittSubspaceExistsPred196 → IsMvpolyPolySubmoduleExistsPred22 → IsArtinGaloisExistsPred542

def IsMvpolyPolyExistsPred194 : Prop := IsWittSubspaceDvdPred fun g r M _ _ B κ _ θ => ∃ L, ∃ G : PolynomialRingsNs1390 B r L M, ∀ x₁ ∈ B.X r, ∃ (c₀ : OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ) (m : ℕ) (e : OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ → Fin m)
  (Ω : Set (ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166)) (φ : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166 → Fin m → ℂ) (H : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166 → ComplexAnalyticNs6.AbelianHeightsNs14 G.polynomial_rings_eq_lem_2166 ℂ) (X : ComplexAnalyticNs6.complexAnalyticDef_106 G.polynomial_rings_eq_lem_2166 → ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166 → ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166)
  (a : ComplexAnalyticNs6.complexAnalyticDef_106 G.polynomial_rings_eq_lem_2166 → Fin m → MvPolynomial (Fin m) ℂ) (C : ComplexAnalyticNs6.complexAnalyticDef_106 G.polynomial_rings_eq_lem_2166 → ComplexAnalyticNs6.AbelianHeightsNs14 G.polynomial_rings_eq_lem_2166 (MvPolynomial (Fin m) ℂ)) (h : B.P r → ℂ),
  h ∈ polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co L) θ) ∧ h x₁ ≠ 0 ∧ Ω = {v ∈ G.polynomial_rings_eq_lem_2166.X | h (G.IsConvexMeasureExistsPred2 v) ≠ 0} ∧ AnalyticOnNhd ℂ φ Ω ∧
  (∀ z, (∀ f, (∀ v ∈ Ω, eval (φ v) f = 0) → eval z f = 0) → z ∈ φ '' Ω) ∧ ∀ v ∈ Ω, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (G.IsConvexMeasureExistsPred2 v) c₀ ≠ 0 ∧
    φ v ∘ e = linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ (G.IsConvexMeasureExistsPred2 v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧ ComplexAnalyticNs6.CoreArithmeticNs32 v (H v)⁻¹ ∧
    (H v).toBlocks₁₂ = 0 ∧ (H v).toBlocks₂₁ = 0 ∧ (∀ z, ∃ s : ComplexAnalyticNs6.complexAnalyticDef_106 G.polynomial_rings_eq_lem_2166 → ℂ, z = ∑ k, s k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => φ v o) v (X k v) = eval (φ v) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((C k).map (eval (φ v)) * H v) p q
def IsAbsExistsPred346 : Prop := IsWittSubspaceDvdPred fun _ r M _ _ B _ _ θ => ∀ V, MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, MatrixLinearNs2372.F.Optimal (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (CoreArithmeticNs3754 M ⊥) V W → ∃ l ∈ 𝒰, ∃ x, ArtinGaloisNs1668 l x ∧
    IsLeast {Z | CoreArithmeticNs3754 M ⊥ Z ∧ W ⊆ Z} (abelian_heights_le_lem_94 M (submoduleAbsDef l x))
def IsWittSubspaceEqPred994 : Prop := G.IsMatrixLinearExistsPred448 → IsComplexAnalyticExistsPred34 → IsFinrankIffPred4 → IsAnalyticConvexDetIffPred → IsAnalyticEventuallyPred → IsWittSubspaceIffPred12 → IsMatrixLinearEqPred1630 → IsMvpolyPolyMatrixExistsPred34 → IsWittSubspaceDvdPred6 → IsWittSubspaceExistsPred196 → IsArtinGaloisExistsPred542 → IsMvpolyPolyExistsPred194 → IsAbsExistsPred346
def IsPolynomialRingsEqPred1378 : Prop := IsComplexAnalyticExistsPred34 → IsFinrankIffPred4 → IsAnalyticEventuallyPred → IsWittSubspaceIffPred12 → IsMatrixLinearEqPred1630 → IsMvpolyPolyMatrixExistsPred34 → IsAbsExistsPred346 → IsAbsExistsPred78

def IsMvpolyPolyWeightedHomogExistsPred42 : Prop := OptimalSubvarieties.PolynomialRingsNs1928 fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : AlgClosureLoc10) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ OptimalSubvarieties.absDef_574 g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    OptimalSubvarieties.MatrixLinearNs1842.hasDerivDef_8 M ∈ k → (∀ i, IsMvpolyPolyCoeffNeZeroPred (𝒟.θ T) i ∈ k) → OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs1702 M T k₁ y → OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1586 M 𝔲 T → OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticMemPred42 𝔲 V T →
    ConvexMeasureNs1494 k (OptimalSubvarieties.MatrixLinearNs1842.WittSubspaceNs24 M 𝔲 T) t → ht y ≤ C * (discrFinrankLogDef_6 k + t + Module.finrank ℚ k + ht a)
def IsValExistsPred26 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M, 0 < M → 3 ∣ M → ∃ (c : ℝ) (N : ℕ), 0 < N ∧ ∀ y ∈ D.X, ∀ (k : AlgClosureLoc10) [NumberField k]
  (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k → (∀ i, (η i : ℂ) = IsMvpolyPolyCoeffNeZeroPred (C.θ M y) i) →
  (∃ ξ, IsArtinGaloisEqPred1890 C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 →
    IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (C.θ M y)) (IsMvpolyPolyCoeffNeZeroPred (C.θ M y')) O → IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y')) O ∧
      (¬ H.ArtinGaloisNs2700 C y O → y' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {y} → y' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {y})
def IsAbelianHeightsEqPred1118 : Prop := OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticEqPred714 → OptimalSubvarieties.MatrixLinearNs1842.IsFinrankExistsPred10 → IsMvpolyPolyWeightedHomogExistsPred42 → IsFinrankSumExistsPred14 → IsValExistsPred26 → IsComplexAnalyticExistsPred34 → IsFinrankIffPred4 → IsLogNcardNormLePred → IsArtinGaloisIffPred40 → IsMatrixLinearEqPred1630 → IsAbsMemPred60 → IsCardExistsPred104 →
  ∀ S, IsWittSubspaceExistsPred40 S → IsArtinGaloisExistsPred122 S → IsArtinGaloisExistsPred198 S → IsFinrankExistsPred202 S → IsFinrankExistsPred94 S → IsArtinGaloisEqPred1432 S → IsArtinGaloisExistsPred366 S
def IsWittSubspaceEqPred624 : Prop := Z.IsComplexAnalyticEventuallyPred10 → Z.IsNormExistsPred52 → Z.CoreArithmeticNs2850 → Z.CoreArithmeticNs4000 → Z.IsPrimeValLtPred → IsFinrankSumExistsPred14 → ∀ S, IsFinrankExistsPred202 S
def CombinatoricsGraphAlgNs {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (y : IsPolynomialRingsEqPred490 D.n ℝ) (v : CoreArithmeticNs1920 D.n ℤ) : Prop :=
  ∀ σ u, C.SchemesCurvesNs244 σ y y u → ∀ M, 0 < M → MatrixLinearNs774 M (u M * v) (v * u M)
def IsSumExistsPred54 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (v w : CoreArithmeticNs1920 D.n ℤ) : Prop := ∃ (V : MatrixLinearNs1520 D.n) (N : ℕ) (p : CoreArithmeticNs1920 D.n ℤ) (q : ℚ), D.CoreArithmeticNs236 V y ∧ D.MatrixLinearNs80 V N p ∧
  w.map (Int.cast : ℤ → ℚ) = q • ∑ i, ∑ j, (p.map (Int.cast : ℤ → ℚ) * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹) i j •
    ⁅ad D.L ℚ (Pi.single i 1), ⁅ad D.L ℚ (Pi.single j 1), v.map (Int.cast : ℤ → ℚ)⁆⁆
def IsWittSubspaceEqPred1356 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) y v w, CombinatoricsGraphAlgNs C y v → IsSumExistsPred54 D y v w → CombinatoricsGraphAlgNs C y w
def IsPrimeIffPred24 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → CoreArithmeticNs1920 D.n ℤ) (B : ℝ), D.ArtinGaloisNs1668 U y → D.MatrixLinearNs80 U N v → 2 ≤ B →
  (∀ i, MatrixLinearNs2372.ComplexAnalyticNs108.AbelianHeightsNs314 B (x i)) → MatrixLinearNs1216.Stab (MatrixLinearNs1216.complexAnalyticDef_62 y y) (Set.range x) → ∃ V, D.CoreArithmeticNs236 V y ∧
    (∀ a ∈ D.pp y, a ∈ matrixLinearDef_666 V ↔ ∀ z : CoreArithmeticNs1920 D.n ℝ, (∀ i, Commute (MatrixLinearNs1216.submoduleDef_244 (x i)) z) → MatrixLinearNs1216.complexAnalyticDef_62 a a z = 0) ∧
    ((∀ a ∈ matrixLinearDef_666 V, MatrixLinearNs1216.complexAnalyticDef_62 a a (MatrixLinearNs1216.submoduleDef_244 v) = 0) ∨ ∃ (w : CoreArithmeticNs1920 D.n ℤ) (m : ℕ), IsSumExistsPred54 D y v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ i, Commute (H.matrix_linear_exists_lem_470 l (x i)) (H.matrix_linear_exists_lem_470 l w)) → l ∣ m)
end MixedShimura

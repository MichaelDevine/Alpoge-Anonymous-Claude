import Proofs.MatrixLinear.MixedShimuraMatrixDetEq
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.ArtinGalois.HEqv
import Proofs.CoreArithmetic.MatrixLinearNs1842CombinatoricsGraphNs978

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs412 ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 IsCoreArithmeticExistsPred482)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsArtinGaloisEqPred1890 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (y : IsPolynomialRingsEqPred490 D.n ℝ) (k : AlgClosureLoc10) (ξ : Fin (C.r 3) × Fin (C.r 3) → k) : Prop :=
  C.ArtinGaloisNs846 k y ∧ ∀ i, (ξ i : ℂ) = IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y) i
def IsArtinGaloisExistsPred198 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : AlgClosureLoc10) [NumberField k] ξ, IsArtinGaloisEqPred1890 (S.C D) y k ξ →
  (S.C D).ArtinGaloisNs846 k y' → H.ConvexMeasurePermNs D y (A ^ c) ∨ ConvexMeasureNs1494 k (fun O => H.ArtinGaloisNs2700 (S.C D) y O ∨
    (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y')) O ∧ y' ∉ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {y})) (ht ξ / A + A ^ c)
def IsFinrankExistsPred202 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℝ, ∀ y (k : AlgClosureLoc10) [NumberField k] ξ (t : ℝ), IsArtinGaloisEqPred1890 (S.C D) y k ξ →
  ConvexMeasureNs1494 k (H.ArtinGaloisNs2700 (S.C D) y) t → ht ξ ≤ c * (discrFinrankLogDef_6 k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def IsFinrankSumExistsPred14 : Prop := ∃ c : ℝ, ∀ (K k : AlgClosureLoc10) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3204 K ξ \ {ξ} →
  (∀ val_fld_48 ∈ T, ∀ (k' : AlgClosureLoc10) [NumberField k'], k ≤ k' → (∀ i, val_fld_48 i ∈ k') → ConvexMeasureNs1494 k' (IsAbelianHeightsExistsPred94 ξ val_fld_48) (lam val_fld_48)) →
    discrFinrankLogDef_6 k ≤ discrFinrankLogDef_6 K + c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ val_fld_48 ∈ T, lam val_fld_48
def CoreArithmeticNs1070 (D : PolynomialRingsNs280) (X : ℝ) (y y' : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  ∃ (U : MatrixLinearNs1520 D.n) (N : ℕ), D.CoreArithmeticNs236 U y ∧ U ≤ D.submoduleDef_14 y ∧ D.SchemesCurvesNs30 U N ∧ (N : ℝ) ≤ X ∧ y' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y)
def IsFinrankExistsPred94 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : AlgClosureLoc10) [NumberField k₀] [NumberField k],
  (S.C D).ArtinGaloisNs846 k₀ y → k₀ ≤ k → (S.C D).ArtinGaloisNs846 k y' → CoreArithmeticNs1070 D (A ^ c) y y' ∨
    ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y'))) (discrFinrankLogDef_6 k₀ / A + (A + Module.finrank ℚ k) ^ c)
def IsArtinGaloisEqPred2168 : Prop := IsArtinGaloisExistsPred504 → IsAbsExistsPred70 → IsFinrankExistsPred106 → MatrixLinearNs806.MatrixLinearNs14 → MatrixLinearNs806.K → MatrixLinearNs806.IsNormExistsPred54 → MatrixLinearNs806.PolynomialRingsNs120 → MatrixLinearNs806.MatrixLinearNs352 → MatrixLinearNs806.PolynomialRingsNs1402 → MatrixLinearNs806.PolynomialRingsNs736 → MatrixLinearNs806.PolynomialRingsNs16 → MatrixLinearNs806.IsMatrixLinearExistsPred296 → MatrixLinearNs806.IsMatrixLinearEqPred1416 →
  IsFinrankSumExistsPred14 → ∀ S, IsArtinGaloisExistsPred198 S → IsFinrankExistsPred202 S → IsFinrankExistsPred94 S

structure CoreArithmeticNs3622 (g : ℕ) where
  (D CoreArithmeticNs3580 E : PolynomialRingsNs280)
  ρ : IsPolynomialRingsEqPred490 CoreArithmeticNs3580.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ
  π : ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 CoreArithmeticNs3580.n ℝ
  e : Fin CoreArithmeticNs3580.n ⊕ Fin D.n ≃ Fin E.n
  sum_prod_eq_lem_184 : MatrixLinearNs806.IsInjSumIffPred CoreArithmeticNs3580 ρ π
  card_prod_le_lem_40 : MatrixLinearNs806.MatrixLinearStruct24 e
namespace CoreArithmeticNs3622
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} (B : CoreArithmeticNs3622 g)
abbrev P (r : ℕ) := ArtinGaloisNs1088 (g + r) × IsPolynomialRingsEqPred490 B.D.n ℝ
def X (r : ℕ) : Set (B.P r) := OptimalSubvarieties.absDef_574 g r ×ˢ B.D.X
def IsMatrixLinearLePred (x : B.P r) : IsPolynomialRingsEqPred490 B.E.n ℝ := MatrixLinearNs806.card_abs_prod_le_lem B.e (B.π (OptimalSubvarieties.tau_2 x.1)) x.2
abbrev L (r : ℕ) := MatrixLinearNs2372.Lie (g + r) × MatrixLinearNs1520 B.E.n
variable {B}
def submoduleAbsDef (l : B.L r) (x : B.P r) : Set (B.P r) := {z | z.1 ∈ OptimalSubvarieties.submoduleAbsDef l.1 x.1 ∧ B.IsMatrixLinearLePred z ∈ B.E.submoduleAbsDef l.2 (B.IsMatrixLinearLePred x)}
def ArtinGaloisNs1668 (l : B.L r) (x : B.P r) : Prop := OptimalSubvarieties.ArtinGaloisNs1668 l.1 x.1 ∧ B.E.ArtinGaloisNs1668 l.2 (B.IsMatrixLinearLePred x)
def ConvexMeasureNs1540 (l : B.L r) (x : B.P r) : Prop := OptimalSubvarieties.ConvexMeasureNs1540 l.1 x.1 ∧ B.E.ConvexMeasureNs1540 l.2 (B.IsMatrixLinearLePred x)
def MatrixLinearNs466 (l : B.L r) (N : ℕ) : Prop := OptimalSubvarieties.MatrixLinearNs466 l.1 N ∧ ∃ N' ≤ N, B.E.SchemesCurvesNs30 l.2 N'
def finrankDef_12 (l : B.L r) (x : B.P r) : ℕ := OptimalSubvarieties.finrankDef_12 (l.1 ⊓ LieSubalgebra.lieSpan ℚ _ {A | OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A ∧ OptimalSubvarieties.artin_galois_mem_lem_1100 A = 0}) x.1 +
  B.E.finrankDef_12 (l.2 ⊓ Submodule.span ℚ {a | ∃ A ∈ l.1, OptimalSubvarieties.artin_galois_mem_lem_1100 A = B.ρ fun i => a (B.e (.inl i))}) (B.IsMatrixLinearLePred x)
def tensorLiouvilleDef_70 (𝔲 : OptimalSubvarieties.Sub r) (x : B.P r) : B.L r := (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 x.1, B.E.submoduleDef_14 (B.IsMatrixLinearLePred x))
def abelian_heights_le_lem_94 (M : ℕ) (W : Set (B.P r)) : Set (B.P r) :=
  {z | ∃ γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ x ∈ W, z = (MatrixLinearNs2372.arithmeticAction γ.1 x.1, arithmeticAction δ x.2)}
def artin_galois_exists_lem_240 {κ κ' : Type} (θ : ArtinGaloisNs1088 (g + r) → κ → ℂ) (θ' : IsPolynomialRingsEqPred490 B.D.n ℝ → κ' → ℂ) (x : B.P r) (i : κ × κ') : ℂ := θ x.1 i.1 * θ' x.2 i.2
def PolynomialRingsNs272 (M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, ConvexMeasureNs1540 l x ∧ OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 ∧ S = abelian_heights_le_lem_94 M (submoduleAbsDef l x)
def CoreArithmeticNs3754 (M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, ArtinGaloisNs1668 l x ∧ OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 ∧ S = abelian_heights_le_lem_94 M (submoduleAbsDef l x)
def coreArithmeticDef_62 (M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (x : B.P r) : Set (B.P r) := abelian_heights_le_lem_94 M (submoduleAbsDef (tensorLiouvilleDef_70 𝔲 x) x)
def CoreArithmeticNs2664 (M : ℕ) (S : Set (B.P r)) (N : ℕ) : Prop := ∃ l x, ConvexMeasureNs1540 l x ∧ MatrixLinearNs466 l N ∧ S = abelian_heights_le_lem_94 M (submoduleAbsDef l x)
def ArtinGaloisNs2220 (x : ℂ → B.P r) : Prop := OptimalSubvarieties.IsTensorLiouvilleMemPred8 (fun t => (x t).1) ∧ MatrixLinearNs2372.ComplexAnalyticNs154 (fun t => B.D.co B.D.y₀ (x t).2) ∧
  (∀ t ∈ Metric.ball (0 : ℂ) 1, (x t).2 ∈ B.D.X) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, x t ≠ x 0
end CoreArithmeticNs3622
open CoreArithmeticNs3622
def IsArtinGaloisDvdPred (Q : ∀ (g r _M : ℕ) (_ : OptimalSubvarieties.Sub r) (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  OptimalSubvarieties.PolynomialRingsNs1928 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (artin_galois_exists_lem_240 𝒟.θ θ)
def IsArtinGaloisDvdPred2 (S : WittSubspaceNs1120) (Q : ∀ (g r _M : ℕ) (_ : OptimalSubvarieties.Sub r) (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  OptimalSubvarieties.PolynomialRingsNs1928 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : CoreArithmeticNs3622 g, Q g r M 𝔲 B _ (artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M))
def IsArtinGaloisIffPred40 : Prop := IsArtinGaloisDvdPred fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, MatrixLinearNs2372.F.ArtinGaloisNs80 (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, ConvexMeasureNs1122 (θ x) (θ z) ↔ z ∈ abelian_heights_le_lem_94 M (submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator _ 𝔲, ⊥) x)
def IsMatrixLinearEqPred1630 : Prop := IsArtinGaloisDvdPred fun g r M 𝔲 B _ _ θ => ∀ l x, ArtinGaloisNs1668 l x → OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 →
  MatrixLinearNs2372.F.Subvariety (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) ∧
    MatrixLinearNs2372.F.dim (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) + Module.finrank ℚ 𝔲 = finrankDef_12 l x
def IsArtinGaloisExistsPred542 : Prop := ∀ g, ConvexMeasureNs412 fun M => 3 ∣ M → ∀ r (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, ArtinGaloisNs2220 x → (∀ t ∈ Metric.ball (0 : ℂ) 1, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, ArtinGaloisNs1668 l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ submoduleAbsDef l (x 0)) ∧ ∀ a b,
    IsMvpolyPolyMatrixExistsPred142 a (fun t => Sum.elim (artinGaloisDef_934 (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    IsMvpolyPolyMatrixExistsPred142 b (fun t => MatrixLinearNs2372.F.linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ (x t)) → finrankDef_12 l (x 0) + 1 ≤ a + b
def IsAbsExistsPred78 : Prop := IsArtinGaloisDvdPred fun g r M 𝔲 B _ _ θ => ∀ V, MatrixLinearNs2372.F.Subvariety (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, MatrixLinearNs2372.F.Optimal (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (CoreArithmeticNs3754 M 𝔲) V W → ∃ l ∈ 𝒰, ∃ x, ArtinGaloisNs1668 l x ∧ OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 ∧
    IsLeast {Z | CoreArithmeticNs3754 M 𝔲 Z ∧ W ⊆ Z} (abelian_heights_le_lem_94 M (submoduleAbsDef l x))
def IsCardExistsPred104 : Prop := IsArtinGaloisDvdPred fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), MatrixLinearNs2372.F.Closed2 (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ MatrixLinearNs2372.F.dim (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (coreArithmeticDef_62 M 𝔲 p) = k ∧ OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticExistsPred424 𝔲 N s.1 p.1 ∧ CoreArithmeticNs1070 B.E N (B.IsMatrixLinearLePred p) (B.IsMatrixLinearLePred s)) →
    (∀ p ∈ F, ∀ q ∈ F, ConvexMeasureNs1122 (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, MatrixLinearNs2372.F.CoreArithmeticNs78 (B.X r) θ (coreArithmeticDef_62 M 𝔲) V p
def IsArtinGaloisEqPred130 : Prop := IsArtinGaloisDvdPred fun _ r M 𝔲 B _ _ θ => MatrixLinearNs2372.F.AbelianHeightsNs6 (B.X r) θ (coreArithmeticDef_62 M 𝔲) (CoreArithmeticNs2664 M)
def IsArtinGaloisExistsPred122 (S : WittSubspaceNs1120) : Prop := IsArtinGaloisDvdPred2 S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ MatrixLinearNs2372.F.Spec (B.X r) θ (PolynomialRingsNs272 M 𝔲) (coreArithmeticDef_62 M 𝔲) (CoreArithmeticNs2664 M) ζ
def IsArtinGaloisExistsPred366 (S : WittSubspaceNs1120) : Prop := IsArtinGaloisDvdPred2 S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  MatrixLinearNs2372.F.Closed2 (B.X r) (MatrixLinearNs2372.F.IsMvpolyPolyCoeffExistsPred32 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, MatrixLinearNs2372.F.PolynomialRingsDegreesNs K d (θ p) →
    ¬ MatrixLinearNs2372.F.CoreArithmeticNs78 (B.X r) θ (coreArithmeticDef_62 M 𝔲) V p → CoreArithmeticNs2664 M (coreArithmeticDef_62 M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      MatrixLinearNs2372.F.ArtinGaloisNs4 (B.X r) θ σ p p' ∧ (IsCoreArithmeticExistsPred482 𝔲 c p'.1 ∨ H.ConvexMeasurePermNs B.D p'.2 c)
def IsArtinGaloisEqPred502 (S : WittSubspaceNs1120) : Prop := IsArtinGaloisDvdPred2 S fun _ r M 𝔲 B _ _ θ => MatrixLinearNs2372.F.IsAbsEqPred30 (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (PolynomialRingsNs272 M 𝔲)
def IsArtinGaloisEqPred1064 : Prop := IsArtinGaloisIffPred40 → IsMatrixLinearEqPred1630 → IsAbsExistsPred78 → IsArtinGaloisEqPred130 → ∀ S, IsArtinGaloisExistsPred122 S → IsArtinGaloisExistsPred366 S → IsArtinGaloisEqPred502 S
def IsArtinGaloisExistsPred162 : Prop := IsArtinGaloisIffPred40 → IsMatrixLinearEqPred1630 → (∃ S, IsArtinGaloisEqPred502 S) → ZilberPink
def IsArtinGaloisExistsPred120 : Prop := (∃ S, IsPolynomialRingsEqPred S) → ZilberPink
end MixedShimura

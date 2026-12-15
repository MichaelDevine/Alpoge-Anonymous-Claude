module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770GeometryCoreArithmeticNs2718
public import Proofs.MatrixLinear.WittSubspaceNs1048ConvexMeasure112
import Proofs.MatrixLinear.WittSubspaceNs1048CountNormLt

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev artinGaloisDef_1574 : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ := fun β => β.1.2
variable {dep}
def InjSurjStruct (dep : ι → ℕ) (T : Finset ι) : Finset (WittSubspaceNs1048.ConvexMeasureNs106 dep) :=
  Finset.univ.filter fun β => β.1.1 ∈ T
def MatrixLinearNs1568 (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type :=
  {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep // WittSubspaceNs1048.matrixLinearDef_1512 p 1 a < N}
theorem matrix_linear_eq_of_prime_lem_98 (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (MatrixLinearNs1568 p dep N) :=
  Set.Finite.to_subtype (s := {a | WittSubspaceNs1048.matrixLinearDef_1512 p 1 a < N})
    ((WittSubspaceNs1048.card_ncard_abs_le_lem_4
      (w := fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => 1 / (p : ℝ) ^ β.1.2)
      (fun _ => one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.Prime.pos Fact.out)) _)) N).subset
      (Set.setOf_subset_setOf.2 fun _ => le_of_lt))
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (MatrixLinearNs1568 p dep N) :=
  @Fintype.ofFinite _ (matrix_linear_eq_of_prime_lem_98 p N)

structure PrimeStruct (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (CoreArithmeticNs2718 p) A]
    (T : WittSubspaceNs1048.CombinatoricsGraphNs4 (WittSubspaceNs1048.convexMeasureDef_112 dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep →ₗ[CoreArithmeticNs2718 p] WittSubspaceNs1048.SubmoduleStruct50 p dep (CoreArithmeticNs2718 p) N
  e : (ι → ℤ) → WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep
  ϱ : WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep →ₐ[CoreArithmeticNs2718 p] A
  μ : WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep →ₐ[CoreArithmeticNs2718 p] A
  dist : WittSubspaceNs1048.ConvexMeasureConeNs4 p dep (CoreArithmeticNs2718 p) π e
  lift : WittSubspaceNs1048.Lift p (CoreArithmeticNs2718 p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (MatrixLinearNs1568 p dep N) (CoreArithmeticNs2718 p) (WittSubspaceNs1048.SubmoduleStruct50 p dep (CoreArithmeticNs2718 p) N)
  linear_recurrence_eq_lem_400 : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure ConvexMeasureNs860 (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)
  κ : ℝ
  X : CoreArithmeticNs1034 p Ω (artinGaloisDef_1574 dep) κ
  P : ConvexMeasureNs1122
  ok : P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) κ
  mvpoly_poly_det_exists_lem_2 : ℕ
  m : TensorLiouvilleNs16 X P mvpoly_poly_det_exists_lem_2
  cut : P.R + P.Δ + 3 ≤ p
  h : PrimeStruct p (dep := dep) m.a.T mvpoly_poly_det_exists_lem_2 P.N
attribute [instance] ConvexMeasureNs860.hp

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 dep)
def prodDef_138 : ℝ := ∏ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, (S.p : ℝ) ^ β.1.2
def CoreArithmeticNs3504 : ℕ := ⌈S.P.N⌉₊
def core_arithmetic_le_lem (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) : Set (WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) :=
  {d | ∀ β, d β / S.p ^ S.mvpoly_poly_det_exists_lem_2 = t β}
def abelianHeightsDef_4 (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.core_arithmetic_prop_lem_12 (S.core_arithmetic_le_lem t)
def ConvexMeasureNs1152 (s : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (f : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.mvpoly_poly_det_exists_lem_2 • s) * f
def CoreArithmeticNs1070 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282 := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def card_eq_lem_12 : S.m.N.Sub Unit := Sub.IsMatrixLinearIffPred130 (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.CoreArithmeticNs3504))) ⊥
structure GeneralPosition (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤ C * S.P.ε * S.P.r
def coreArithmeticDef_44 : Matrix Unit (MatrixLinearNs1568 S.p dep S.P.N) S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282 :=
  fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def submoduleDef_226 (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (MatrixLinearNs1568 S.p dep S.P.N) :=
  (S.abelianHeightsDef_4 t).pow _ ⊓ Sub.matrixDef_742 S.coreArithmeticDef_44 (S.m.lift Z)
def submoduleDef_14 (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)
    (b : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)) :
    S.m.N.Sub (MatrixLinearNs1568 S.p dep S.P.N) :=
  convexMeasureDef_624 (b.map S.h.bas.equivFun.toLinearMap) (S.abelianHeightsDef_4 t)
def submoduleCardDef (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T)) 0 ((InjSurjStruct dep T).card * S.P.A - θ) ⊔
    S.X.CoreArithmeticNs16 S.P
def submoduleDef_160 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N) :=
  WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem S.p dep (CoreArithmeticNs2718 S.p) S.P.N
    (WittSubspaceNs1048.submoduleDef_36 dep (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.wittDef_82 S.p (CoreArithmeticNs2718 S.p) z)
      (WittSubspaceNs1048.wittSubspaceDef_564 T) θ)
def submoduleDef_106 (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.CoreArithmeticNs16 S.P
def submoduleDef_256 (ω : ι → ℝ≥0) (γ : ℝ) :
    Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N) :=
  WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem S.p dep (CoreArithmeticNs2718 S.p) S.P.N
    (WittSubspaceNs1048.IsSubmoduleAbsLtPred2 S.p dep (CoreArithmeticNs2718 S.p) (fun l => ω l) γ)
end ConvexMeasureNs860

def SchemesCurvesNs866 (dep : ι → ℕ) (Q : ConvexMeasureNs860 dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : ConvexMeasureNs860 dep, S.P.ε ≤ ε₀ → Q S C

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770

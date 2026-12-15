import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic2584Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1770ModMeasurableDisjointIff
import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureMeasurable
import Proofs.MatrixLinear.ConvexMeasureNs1770ArtinGalois1574
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 ConvexMeasureSitesNs polynomial_rings_prop_of_mvpoly_poly_lem_412 MatrixLinearNs1280 CoreArithmeticNs106 ConvexMeasureStruct138 CoreArithmeticNs1034 ConvexMeasureNs1122 coreArithmeticDef_584 artinGaloisDef_1574 InjSurjStruct)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CombinatoricsGraphNs4 ConvexMeasureNs106 CoreArithmeticNs16 wittDef_82 matrixLinearDef_1512 ConvexMeasureConeNs4 IsSubmoduleAbsLtPred2 submoduleDef_36 wittSubspaceDef_564)

section Blocks
variable (p : ℕ) [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
structure MeasurableExpAbsStruct (Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (j : B → ℕ) (κ : ℝ) extends CoreArithmeticNs1034 p Ω j κ where
  Ξ : B → ℝ → Ω.Sub Unit
  polynomial_rings_prop_lem_2038 : ∀ β c, C.ConvexMeasureShiftNs2 (Ξ β c)
  inf_le : ∀ β a a', C.cell {ω | a ≤ (ω β).1} ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a' ≤ Ξ β (a + a')
  tail : ∀ β (E : Set (ConvexMeasureSitesNs B)) (c s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) →
    matrixLinearDef_900 (C.cell E ⊓ Ξ β c) ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

variable {p} {j : B → ℕ} {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}
structure ConvexMeasureModuleNs {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c : ℕ} (w : CoreArithmeticNs106 M j c) (s : ℕ) (η : ℝ) where
  N : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)
  a : ConvexMeasureStruct138 N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  length : ∀ S, matrixLinearDef_900 S ≤ matrixLinearDef_900 (lift S) ∧ matrixLinearDef_900 (lift S) ≤ (1 + η) * matrixLinearDef_900 S
  IsMatrixLinearIffPred80 : ∀ S, w.G.MatrixLinearNs130 S → a.G.MatrixLinearNs130 (lift S)
  le_lift : ∀ d, a.G.core_arithmetic_prop_lem_12 {d} ≤ lift (w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s})
  lift_le : ∀ H, lift (w.G.core_arithmetic_prop_lem_12 H) ≤ a.G.core_arithmetic_prop_lem_12 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 a.T ε) ≤ lift ((w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β + s}).matrixLinearDef_58 (w.U ε).1)

structure PolynomialRingsNs26 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (η : ℝ) {N : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} (G : MatrixLinearNs1280 N (B → ℕ))
    (τ : (B → ℕ) → B → ℝ) (r : ℝ) where
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.CoreArithmeticNs98 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  prop_fld_2162 : ∀ S, lift (S ⊓ X.M P ⊔ X.CoreArithmeticNs98 P) = lift S
  length : ∀ S, matrixLinearDef_900 (lift S) - (matrixLinearDef_900 (S ⊓ X.M P) - matrixLinearDef_900 (S ⊓ X.CoreArithmeticNs98 P)) ∈ Set.Icc 0 η
  IsMatrixLinearIffPred80 : ∀ S, X.C.ConvexMeasureShiftNs2 S → G.MatrixLinearNs130 (lift S)
  top : ∀ d, G.π d ≠ 0 → ∀ β, τ d β ≤ P.R + P.Δ + r
  le_lift : ∀ d, G.core_arithmetic_prop_lem_12 {d} ≤ lift (X.C.cell (P.PolynomialRingsNs1660 ∩ {ω | ∀ β, |P.y ω β - τ d β| ≤ r}))
  lift_le : ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ G.core_arithmetic_prop_lem_12 {d | ∃ ω ∈ E ∩ P.PolynomialRingsNs1660, ∀ β, |P.y ω β - τ d β| ≤ r}

structure PrimeSumStruct (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (D : ℕ) (η : ℝ) where
  N : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)
  a : ConvexMeasureStruct138 N j
  L : PolynomialRingsNs26 X P η a.G (MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D) 2
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - MatrixLinearNs1650.ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β) →
    (a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 a.T (wittDef_82 p (CoreArithmeticNs2718 p) z)) ≤ L.lift (X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 c)
end Blocks

section PolynomialRingsNs2322
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def convexMeasureDef_572 (p : ℕ) (t : ConvexMeasureNs106 dep → ℕ) (β : ConvexMeasureNs106 dep) : ℝ := t β / (p : ℝ) ^ β.1.2
def primeSumDef_6 (p : ℕ) (ω : ι → ℝ) (t : ConvexMeasureNs106 dep → ℕ) : ℝ := ∑ β, ω β.1.1 * convexMeasureDef_572 p t β

structure ConvexMeasureBlocksNs2 (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) where
  N : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)
  G : MatrixLinearNs1280 N (ConvexMeasureNs106 dep → ℕ)
  ϱ : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep →ₐ[CoreArithmeticNs2718 p] N.toCoreArithmeticNs170.matrixLinearDef_1282
  ν : ConvexMeasureNs106 dep → N.toCoreArithmeticNs170.matrixLinearDef_1282
  r : ConvexMeasureNs106 dep → CombinatoricsGraphNs4 dep →₀ N.toCoreArithmeticNs170.matrixLinearDef_1282
  generator : ∀ β, ϱ (MvPolynomial.X β) = ν β + (r β).sum fun _ f => f
  core_arithmetic_exists_lem_1016 : ∀ β t, ν β * G.π t = G.π (t + Pi.single β 1) * ν β
  prop_fld_1000 : ∀ β s t, r β s * G.π t = G.π (t + s) * r β s
  supp_mem_fld : ∀ β, ∀ s ∈ (r β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ matrixLinearDef_1512 p 1 s = 1 / (p : ℝ) ^ β.1.2
  commute : ∀ β β' s s', Commute (ν β) (ν β') ∧ Commute (ν β) (r β' s') ∧ Commute (r β s) (r β' s')

namespace ConvexMeasureBlocksNs2
variable (Z : ConvexMeasureBlocksNs2 p dep)
def box (a a' : ℝ) : Z.N.Sub Unit := Z.G.core_arithmetic_prop_lem_12 {t | ∀ β, a ≤ convexMeasureDef_572 p t β ∧ convexMeasureDef_572 p t β < a'}
def kernel (h : ℕ) : Z.N.Sub Unit :=
  Sub.IsMatrixLinearIffPred130 ((Finset.univ : Finset (ConvexMeasureNs106 dep)).toList.map fun β => Z.ν β ^ (p ^ β.1.2 * h)).prod ⊥
structure CoreArithmeticNs2216 (h : ℕ) where
  π : CombinatoricsGraphNs4 dep →₀ Z.N.toCoreArithmeticNs170.matrixLinearDef_1282
  degree : ∀ a t, π a * Z.G.π t ≠ 0 → ∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a = ∑ β ∈ InjSurjStruct dep {l}, convexMeasureDef_572 p t β
  linear : ∀ β a, matrixLinearDef_1512 p 1 a ≤ h →
    π a * Z.ϱ (MvPolynomial.X β) = if a β = 0 then 0 else π (a - Finsupp.single β 1)
  short : ∀ (H : Set (ConvexMeasureNs106 dep → ℕ)) (S : Z.N.Sub Unit), (∀ t ∈ H, ∀ β, convexMeasureDef_572 p t β ≤ h) → S ≤ Z.G.core_arithmetic_prop_lem_12 H →
    (∀ t ∈ H, S.matrixLinearDef_58 (π (Finsupp.equivFunOnFinite.symm t)) = ⊥) → matrixLinearDef_900 S ≤ matrixLinearDef_900 (Z.G.core_arithmetic_prop_lem_12 H ⊓ Z.kernel h)
end ConvexMeasureBlocksNs2

variable {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}
structure ConvexMeasureBlocksNs (X : CoreArithmeticNs1034 p Ω (artinGaloisDef_1574 dep) κ) (P : ConvexMeasureNs1122) (η : ℝ) (e : (ι → ℤ) → CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep)
    extends ConvexMeasureBlocksNs2 p dep where
  L : PolynomialRingsNs26 X P η G (convexMeasureDef_572 p) 3
  point : ∀ (z : ι → ℤ) (T : Finset (ConvexMeasureNs106 dep)) t (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - convexMeasureDef_572 p t β) →
    (G.core_arithmetic_prop_lem_12 {t}).matrixLinearDef_58 (ϱ (e z)) ≤ L.lift (X.Y (fun β => z β.1.1) (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 c)
  last : ∀ β, ∃ f : Polynomial (CoreArithmeticNs2718 p), f.coeff 0 = 1 ∧ ∀ t (c : ℝ), c ≤ P.A + P.Δ - 6 - convexMeasureDef_572 p t β →
    (G.core_arithmetic_prop_lem_12 {t}).matrixLinearDef_58 (Polynomial.aeval (ν β ^ p ^ β.1.2) f) ≤ L.lift (X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 c)

def coreArithmeticDef_646 (X : CoreArithmeticNs1034 p Ω (artinGaloisDef_1574 dep) κ) (P : ConvexMeasureNs1122) : CoreArithmeticNs2806 ι (ι → ℤ) → Ω.Sub Unit
  | .t z T θ => X.M P ⊓ X.Y (fun β => z β.1.1) (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T)) 0 ((InjSurjStruct dep T).card * P.A - θ * P.N) ⊔ X.CoreArithmeticNs16 P
  | .c ω γ => X.M P ⊓ X.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ X.CoreArithmeticNs16 P
def ConvexMeasureBlocksNs.convexMeasureDef_26 {X : CoreArithmeticNs1034 p Ω (artinGaloisDef_1574 dep) κ} {P : ConvexMeasureNs1122} {η : ℝ} {e : (ι → ℤ) → CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep}
    (Z : ConvexMeasureBlocksNs X P η e) : CoreArithmeticNs2806 ι (ι → ℤ) → Z.N.Sub Unit
  | .t z T θ => (Z.G.core_arithmetic_prop_lem_12 {t | ∑ β ∈ InjSurjStruct dep T, (convexMeasureDef_572 p t β - P.Δ + 6) ≤ θ * P.N}).matrixLinearDef_58 (Z.ϱ (e z)) ⊔
      Z.L.lift (X.CoreArithmeticNs16 P)
  | .c ω γ => Z.L.lift (coreArithmeticDef_646 X P (.c ω γ))
def MatrixLinearNs106 : CoreArithmeticNs2806 ι (ι → ℤ) → Prop
  | .t _ T _ => T.Nonempty
  | .c ω _ => ∀ l, ω l ≤ 1
def convex_measure_le_lem_586 (e : ℝ) : CoreArithmeticNs2806 ι (ι → ℤ) → CoreArithmeticNs2806 ι (ι → ℤ)
  | .t z T θ => .t z T (θ + e)
  | .c ω γ => .c ω (γ - e)
def submoduleAbsPrimeDef (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N N' : ℝ) :
    ArtinGaloisJoinNs (CoreArithmeticNs2806 ι (ι → ℤ)) → Submodule (CoreArithmeticNs2718 p) (CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep)
  | .atom (.t z T θ) => submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) z) (wittSubspaceDef_564 T) (θ * N) ⊓ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 N'
  | .atom (.c ω γ) => IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) (fun l => (ω l : ℝ)) (γ * N) ⊓ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 N'
  | .sup x y => submoduleAbsPrimeDef p dep N N' x ⊓ submoduleAbsPrimeDef p dep N N' y
  | .inf x y => submoduleAbsPrimeDef p dep N N' x ⊔ submoduleAbsPrimeDef p dep N N' y
end PolynomialRingsNs2322

def IsMatrixCoeffMatrixEqZeroPred (b n : ℕ) (a e σ : ℝ) : ConvexMeasureNs1122 :=
  ⟨n * a * σ, e / (2 * b) / (n * a) * σ, e / (2 * b) * (e / (2 * b) / (n * a) * σ), σ ^ 2, e / (2 * b), 1, (a - 1) * σ⟩
def expCardProdDef {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : ConvexMeasureNs106 dep, Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
    ((e / (2 * Fintype.card (ConvexMeasureNs106 dep))) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1))) / 2

structure ConvexMeasureNs2232 (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  abelian_heights_eq_lem_3072 : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ 6 * (b : ℝ) ≤ Real.exp ((a - 1) ^ 2 / 4)
  abs_le_lem_2164 : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ

structure PrimeStruct122 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : ConvexMeasureNs2232 (Fintype.card (ConvexMeasureNs106 dep)) n a e σ
  prime : σ ^ 3 ≤ p
  Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)
  X : MeasurableExpAbsStruct p Ω (artinGaloisDef_1574 dep) (σ ^ 2)
  E : (ι → ℤ) → CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep
  dist : ∃ π, ConvexMeasureConeNs4 p dep (CoreArithmeticNs2718 p) π E
  Z : ConvexMeasureBlocksNs X.toCoreArithmeticNs1034 (IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ) (1 / (4 * σ)) E

def IsPrimePropPred22 (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), PrimeStruct122 p dep n a e σ → ℝ → ConvexMeasureNs1122 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : PrimeStruct122 p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (ConvexMeasureNs106 dep)) (IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ)

end Arithmetic2.EffectiveAbcEngine

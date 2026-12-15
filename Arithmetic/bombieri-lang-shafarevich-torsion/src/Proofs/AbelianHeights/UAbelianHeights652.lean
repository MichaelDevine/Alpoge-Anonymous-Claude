import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.VAbs186
import Proofs.AbelianHeights.MatrixLinearNs1640AbelianHeightsPred24

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.U

open Polynomial WeierstrassCurve.Affine UpperHalfPlane ModularForm

noncomputable section

def abelianHeightsDef_652 (L : PeriodPair) (c : ℂ) : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := c, a₃ := 0, a₄ := c ^ 2 / 3 - L.g₂ / 4,
    a₆ := c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 }

def abelianHeightsDef_238 (L : PeriodPair) (c z : ℂ) : ℂ := PeriodPair.weierstrassP L z - c / 3

def derivDef_122 (L : PeriodPair) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP L z / 2

open scoped Classical in
def abelianHeightsDef_532 (L : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) (z : ℂ) : W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (abelianHeightsDef_238 L c z) (derivDef_122 L z) then
    .some (abelianHeightsDef_238 L c z) (derivDef_122 L z) h.2
  else 0

def abelianHeightsDef_624 (L L' : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) : AddSubgroup W.toAffine.Point :=
  AddSubgroup.closure (abelianHeightsDef_532 L c W '' (L'.lattice : Set ℂ))

def IsDiscrExistsPred2 : Prop := ∀ c : ℂ, ∃ τ : ℍ, E₄ τ ^ 3 = c * ModularForm.discriminant τ

def IsRiemannZetaEqPred : Prop :=
  ∀ (L : PeriodPair) (τ : ℍ), L.ω₁ = 1 → L.ω₂ = (τ : ℂ) →
    L.G 4 = 2 * riemannZeta 4 * E₄ τ ∧ L.G 6 = 2 * riemannZeta 6 * E₆ τ

def IsAbelianHeightsNeZeroPred28 : Prop :=
  ∀ (L L' : PeriodPair) (s : ℂ), s ≠ 0 → L'.ω₁ = s * L.ω₁ → L'.ω₂ = s * L.ω₂ →
    L'.g₂ = s⁻¹ ^ 4 * L.g₂ ∧ L'.g₃ = s⁻¹ ^ 6 * L.g₃

def IsAbelianHeightsExistsPred118 : Prop :=
  ∀ L : PeriodPair, ∃ L' : PeriodPair, L'.lattice = L.lattice ∧ CombinatoricsGraphNs10 L'

def PolynomialRingsNs994 : Prop :=
  ∀ g2 coreArithmeticDef_2204 : ℂ, g2 ^ 3 ≠ 27 * coreArithmeticDef_2204 ^ 2 → ∃ L : PeriodPair, L.g₂ = g2 ∧ L.g₃ = coreArithmeticDef_2204 ∧ CombinatoricsGraphNs10 L

def IsAbelianHeightsExistsPred24 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 → ∃ L : PeriodPair, CombinatoricsGraphNs10 L ∧ polyDef_8 L (polynomial_rings_le_lem_2 l) = f l

def PolynomialRingsNs2000 : Prop :=
  ∀ (L : PeriodPair) (c : ℂ),
    (∀ a b : ℂ, abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) (a + b) = abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) a + abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) b) ∧
    (∀ z : ℂ, abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) z = 0 ↔ z ∈ L.lattice) ∧
    Function.Surjective (abelianHeightsDef_532 L c (abelianHeightsDef_652 L c))

def IsDerivMemPred6 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def IsAbelianHeightsEqPred166 : Prop :=
  ∀ (L : PeriodPair) (c w z : ℂ), w ∉ L.lattice →
    abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) z + abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) (w - z) = abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) w

def IsAbelianHeightsEqPred1186 : Prop :=
  ∀ (L : PeriodPair) (c a b : ℂ),
    abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) (a + b) = abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) a + abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) b

def IsAbelianHeightsExistsPred8 : Prop :=
  ∀ (L : PeriodPair) (x0 : ℂ), ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0

def IsAbelianHeightsLePred8 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), polyDef_8 L (polynomial_rings_le_lem_2 l) = f l → L.lattice ≤ L'.lattice →
    Finite (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) ∧
      ∀ z : ℂ, z ∉ L'.lattice →
        PeriodPair.weierstrassP L' z - polynomial_rings_le_lem_2 l / 3 =
          RatFunc.eval (RingHom.id ℂ) (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z) (V.zmodDef_102 l (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)))

def IsAbelianHeightsLePred106 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), polyDef_8 L (polynomial_rings_le_lem_2 l) = f l → L.lattice ≤ L'.lattice →
    ∀ z : ℂ, z ∉ L'.lattice →
      derivDef_122 L' z = derivDef_122 L z *
        RatFunc.eval (RingHom.id ℂ) (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z) (derivDef_24 (V.zmodDef_102 l (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l))))

def IsAbelianHeightsLePred64 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), polyDef_8 L (polynomial_rings_le_lem_2 l) = f l → L.lattice ≤ L'.lattice →
    polyDef_8 L' (polynomial_rings_le_lem_2 l) = g l (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l))

def IsMatrixDetEqPred6 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ), polyDef_8 L (polynomial_rings_le_lem_2 l) = f l →
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
      nat_deg_exists_lem l (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) = M.det.natAbs

def IsMatrixDetExistsPred14 : Prop :=
  ∀ (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ),
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
    (∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) →
      ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1

def PolynomialRingsNs1746 : Prop := IsAbelianHeightsLePred8 ∧ IsAbelianHeightsLePred106 ∧ IsAbelianHeightsLePred64 ∧ IsMatrixDetEqPred6 ∧ IsMatrixDetExistsPred14

def IsAbelianHeightsMemPred2 : Prop :=
  ∀ (L : PeriodPair) (β : ℂ), (∀ z ∈ L.lattice, β * z ∈ L.lattice) → IsIntegral ℤ β

def IsAbelianHeightsExistsPred250 : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), polyDef_8 L (polynomial_rings_le_lem_2 l) = f l → ∀ β : ℂ, β ≠ 0 →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∃ φ : (CoreArithmeticNs2748 l).toAffine.Point →+ (CoreArithmeticNs2748 l).toAffine.Point,
      (∀ z : ℂ, φ (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z) = abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (β * z)) ∧
      ∃ a b : ℂ[X], b ≠ 0 ∧
        ∀ (x y : ℂ) (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y), b.eval x ≠ 0 →
          ∃ (y' : ℂ) (h' : (CoreArithmeticNs2748 l).toAffine.Nonsingular (a.eval x / b.eval x) y'),
            φ (.some x y h) = .some (a.eval x / b.eval x) y' h'

def IsAbelianHeightsNeZeroPred90 : Prop :=
  ∀ (l : ℂ), IsAlgebraic ℚ l → ∀ (x y : ℂ) (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y),
    addOrderOf (Point.some x y h : (CoreArithmeticNs2748 l).toAffine.Point) ≠ 0 →
      IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y

def ArtinGaloisNs1026 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), IsAbelianHeightsPropPred24 W l →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair), polyDef_8 L (polynomial_rings_le_lem_2 (ι l)) = f (ι l) →
    ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → (∀ n : ℤ, β ≠ n) → IsAbelianHeightsExistsPred60 W

theorem abelian_heights_eq_lem_2520 (L : PeriodPair) (l : ℂ) (h : polyDef_8 L (polynomial_rings_le_lem_2 l) = f l) :
    abelianHeightsDef_652 L (polynomial_rings_le_lem_2 l) = CoreArithmeticNs2748 l := by
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm := congrArg (Polynomial.eval (-1)) h
  simp only [polyDef_8, f, polynomial_rings_le_lem_2, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at h0 h1 hm
  simp only [abelianHeightsDef_652, CoreArithmeticNs2748, polynomial_rings_le_lem_2, WeierstrassCurve.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · linear_combination (h1 - hm) / 2
  · linear_combination h0

end

end AbelianHeightsNs446.MatrixLinearNs1640.U

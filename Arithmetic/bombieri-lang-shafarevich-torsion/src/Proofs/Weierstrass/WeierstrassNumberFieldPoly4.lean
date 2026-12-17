import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.U

open Polynomial WeierstrassCurve.Affine UpperHalfPlane ModularForm

noncomputable section

def weierstrassComplexDef_29 (L : PeriodPair) (c : ℂ) : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := c, a₃ := 0, a₄ := c ^ 2 / 3 - L.g₂ / 4,
    a₆ := c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 }

def aux_sym_2846 (L : PeriodPair) (c z : ℂ) : ℂ := PeriodPair.weierstrassP L z - c / 3

def aux_sym_10031 (L : PeriodPair) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP L z / 2

open scoped Classical in
def weierstrassComplexDef_20 (L : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) (z : ℂ) : W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (aux_sym_2846 L c z) (aux_sym_10031 L z) then
    .some (aux_sym_2846 L c z) (aux_sym_10031 L z) h.2
  else 0

def weierstrassComplexDef_26 (L L' : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) : AddSubgroup W.toAffine.Point :=
  AddSubgroup.closure (weierstrassComplexDef_20 L c W '' (L'.lattice : Set ℂ))

def complexDef_490 : Prop := ∀ c : ℂ, ∃ τ : ℍ, E₄ τ ^ 3 = c * ModularForm.discriminant τ

def complexDef_374 : Prop :=
  ∀ (L : PeriodPair) (τ : ℍ), L.ω₁ = 1 → L.ω₂ = (τ : ℂ) →
    L.G 4 = 2 * riemannZeta 4 * E₄ τ ∧ L.G 6 = 2 * riemannZeta 6 * E₆ τ

def complexDef_173 : Prop :=
  ∀ (L L' : PeriodPair) (s : ℂ), s ≠ 0 → L'.ω₁ = s * L.ω₁ → L'.ω₂ = s * L.ω₂ →
    L'.g₂ = s⁻¹ ^ 4 * L.g₂ ∧ L'.g₃ = s⁻¹ ^ 6 * L.g₃

def auxDef_6140 : Prop :=
  ∀ L : PeriodPair, ∃ L' : PeriodPair, L'.lattice = L.lattice ∧ AuxNs143 L'

def aux_sym_4540 : Prop :=
  ∀ g2 aux_sym_8244 : ℂ, g2 ^ 3 ≠ 27 * aux_sym_8244 ^ 2 → ∃ L : PeriodPair, L.g₂ = g2 ∧ L.g₃ = aux_sym_8244 ∧ AuxNs143 L

def complexDef_67 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 → ∃ L : PeriodPair, AuxNs143 L ∧ aux_sym_1134 L (aux_decl_67 l) = f l

def aux_sym_9513 : Prop :=
  ∀ (L : PeriodPair) (c : ℂ),
    (∀ a b : ℂ, weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) (a + b) = weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) a + weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) b) ∧
    (∀ z : ℂ, weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) z = 0 ↔ z ∈ L.lattice) ∧
    Function.Surjective (weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c))

def weierstrassComplexDef_22 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def complexDef_103 : Prop :=
  ∀ (L : PeriodPair) (c w z : ℂ), w ∉ L.lattice →
    weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) z + weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) (w - z) = weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) w

def complexDef_649 : Prop :=
  ∀ (L : PeriodPair) (c a b : ℂ),
    weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) (a + b) = weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) a + weierstrassComplexDef_20 L c (weierstrassComplexDef_29 L c) b

def weierstrassComplexDef_2 : Prop :=
  ∀ (L : PeriodPair) (x0 : ℂ), ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0

def weierstrassRingHomComplexDef : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), aux_sym_1134 L (aux_decl_67 l) = f l → L.lattice ≤ L'.lattice →
    Finite (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)) ∧
      ∀ z : ℂ, z ∉ L'.lattice →
        PeriodPair.weierstrassP L' z - aux_decl_67 l / 3 =
          RatFunc.eval (RingHom.id ℂ) (aux_sym_2846 L (aux_decl_67 l) z) (V.aux_sym_3073 l (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)))

def ringHomComplexEvalDef_5 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), aux_sym_1134 L (aux_decl_67 l) = f l → L.lattice ≤ L'.lattice →
    ∀ z : ℂ, z ∉ L'.lattice →
      aux_sym_10031 L' z = aux_sym_10031 L z *
        RatFunc.eval (RingHom.id ℂ) (aux_sym_2846 L (aux_decl_67 l) z) (polyAlgHomDef (V.aux_sym_3073 l (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l))))

def complexDef_367 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), aux_sym_1134 L (aux_decl_67 l) = f l → L.lattice ≤ L'.lattice →
    aux_sym_1134 L' (aux_decl_67 l) = g l (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l))

def matrixDetComplexDef_56 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ), aux_sym_1134 L (aux_decl_67 l) = f l →
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
      aux_sym_61 l (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)) = M.det.natAbs

def matrixDetComplexDef_15 : Prop :=
  ∀ (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ),
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
    (∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) →
      ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1

def aux_sym_8256 : Prop := weierstrassRingHomComplexDef ∧ ringHomComplexEvalDef_5 ∧ complexDef_367 ∧ matrixDetComplexDef_56 ∧ matrixDetComplexDef_15

def complexDef_299 : Prop :=
  ∀ (L : PeriodPair) (β : ℂ), (∀ z ∈ L.lattice, β * z ∈ L.lattice) → IsIntegral ℤ β

def polyComplexEvalDef_5 : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), aux_sym_1134 L (aux_decl_67 l) = f l → ∀ β : ℂ, β ≠ 0 →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∃ φ : (aux_sym_7379 l).toAffine.Point →+ (aux_sym_7379 l).toAffine.Point,
      (∀ z : ℂ, φ (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z) = weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (β * z)) ∧
      ∃ a b : ℂ[X], b ≠ 0 ∧
        ∀ (x y : ℂ) (h : (aux_sym_7379 l).toAffine.Nonsingular x y), b.eval x ≠ 0 →
          ∃ (y' : ℂ) (h' : (aux_sym_7379 l).toAffine.Nonsingular (a.eval x / b.eval x) y'),
            φ (.some x y h) = .some (a.eval x / b.eval x) y' h'

def complexDef_602 : Prop :=
  ∀ (l : ℂ), IsAlgebraic ℚ l → ∀ (x y : ℂ) (h : (aux_sym_7379 l).toAffine.Nonsingular x y),
    addOrderOf (Point.some x y h : (aux_sym_7379 l).toAffine.Point) ≠ 0 →
      IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y

def aux_sym_3476 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), weierstrassDef_63 W l →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair), aux_sym_1134 L (aux_decl_67 (ι l)) = f (ι l) →
    ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → (∀ n : ℤ, β ≠ n) → weierstrassEvalDef W

theorem eq_of_complex_lem_876 (L : PeriodPair) (l : ℂ) (h : aux_sym_1134 L (aux_decl_67 l) = f l) :
    weierstrassComplexDef_29 L (aux_decl_67 l) = aux_sym_7379 l := by
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm := congrArg (Polynomial.eval (-1)) h
  simp only [aux_sym_1134, f, aux_decl_67, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at h0 h1 hm
  simp only [weierstrassComplexDef_29, aux_sym_7379, aux_decl_67, WeierstrassCurve.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · linear_combination (h1 - hm) / 2
  · linear_combination h0

end

end aux_sym_8266.aux_sym_6392.U

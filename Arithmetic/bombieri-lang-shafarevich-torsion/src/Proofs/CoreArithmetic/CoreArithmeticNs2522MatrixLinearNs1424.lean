import Proofs.CoreArithmetic.CoreArithmeticNs2522SchemesCurvesNs338
import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (PolynomialRingsStruct384 (Fin g)))

def MatrixLinearNs1424 (q : ℕ) (F : V (Fin g) → ℂ) : Prop := ComplexAnalyticNs154 Ω q F ∧ ∀ l ∈ L, mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem l) F = F

noncomputable def wittSubspaceDef_16 (r : ℕ) (t : PolynomialRingsStruct384 (Fin g)) (a : V (Fin g)) : ℂ := mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem t) (CoreArithmeticNs1748 Ω) ((r : ℝ) • a)

variable {L}

def ConvexMeasureNs1152 (u : AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ L)) (n : ℕ) (a a' : PolynomialRingsStruct384 (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : PolynomialRingsStruct384 (Fin g)) = ((n : ℚ)⁻¹ • a' : PolynomialRingsStruct384 (Fin g))

def CoreArithmeticNs1308 (σ : RingAut ℂ) (u : AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ L)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', ConvexMeasureNs1152 u n a a' → σ (F (linear_recurrence_eq_of_computable_lem a)) = F' (linear_recurrence_eq_of_computable_lem a')

end

structure PolynomialRingsNs1366 (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (PolynomialRingsStruct384 (Fin g))
  action : Γ →* AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ lattice)
  absDef_314 : MatrixLinearNs1282 Ω
  ne_zero : k ≠ 0
  le : lattice ≤ MatrixLinearNs2444 _
  exponent : ∀ l ∈ MatrixLinearNs2444 _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', ConvexMeasureNs1152 (action σ) n a a' → ConvexMeasureNs1152 (action σ) n b b' →
    σ.1 (ex (IsMatrixSumEqPred2 a b : ℚ)) = ex (IsMatrixSumEqPred2 a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', MatrixLinearNs1424 Ω lattice (r ^ 2) F ∧ MatrixLinearNs1424 Ω lattice (r ^ 2) F' ∧
    CoreArithmeticNs1308 σ.1 (action σ) F F'

namespace PolynomialRingsNs1366
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : PolynomialRingsNs1366 g k Γ)

def finrank_abs_zmod_ne_zero_lem : Set (PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def ArtinGaloisNs3030 (r : ℕ) : Prop := ∀ F, MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F →
  (∀ a : PolynomialRingsStruct384 (Fin g), (a : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem → F (linear_recurrence_eq_of_computable_lem a) = 0) → F = 0

structure MatrixStruct114 (p : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem (p a)) = N *ᵥ convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem a)
  adjoint : ∀ a b, IsMatrixSumEqPred2 (p a) b = IsMatrixSumEqPred2 a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  schemes_curves_eq_lem_248 : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end PolynomialRingsNs1366

def IsFinrankComputableNcardExistsPred : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K),
  dim A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : PolynomialRingsNs1366 (8 * dim A) 1 Γ), Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : CoreArithmeticNs1034 A | IsOfFinAddOrder P ∧ ∀ s : CoreArithmeticNs92 K, s • P = P}.encard ≤ X.finrank_abs_zmod_ne_zero_lem.encard

def IsNcardExistsPred26 : Prop := ∀ g Γ (X : PolynomialRingsNs1366 g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : PolynomialRingsNs1366 (g * Γ.index) 1 ⊤, X.finrank_abs_zmod_ne_zero_lem.encard ≤ Y.finrank_abs_zmod_ne_zero_lem.encard

def IsPrimeSuppAbsExistsPred : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : PolynomialRingsNs1366 g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.ArtinGaloisNs3030 r → ∃ p, X.MatrixStruct114 p (H t).factorial ∧
    ∀ y ∈ X.finrank_abs_zmod_ne_zero_lem, ∃ a, (H t).factorial • y = (p a : PolynomialRingsStruct384 (Fin g))

def IsNcardAbsExistsPred18 : Prop := ∀ g k c Γ (X : PolynomialRingsNs1366 g k Γ) p, c ≠ 0 → X.MatrixStruct114 p c →
  ∃ g' < g, ∃ Y : PolynomialRingsNs1366 g' (k * k * c) Γ,
    {y ∈ X.finrank_abs_zmod_ne_zero_lem | ∃ a, y = (p a : PolynomialRingsStruct384 (Fin g))}.encard ≤ Y.finrank_abs_zmod_ne_zero_lem.encard

def IsComputableNcardExistsPred : Prop := ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → ∃ r B : ℕ → ℕ,
  (Computable e → Computable₂ C → Computable r ∧ Computable B) ∧ ∀ t, r t ≠ 0 ∧ Even (r t) ∧
    ∀ g k (X : PolynomialRingsNs1366 g k ⊤), g + k ≤ t → X.ArtinGaloisNs3030 (r t) → X.finrank_abs_zmod_ne_zero_lem.encard ≤ B t

end CoreArithmeticNs2522

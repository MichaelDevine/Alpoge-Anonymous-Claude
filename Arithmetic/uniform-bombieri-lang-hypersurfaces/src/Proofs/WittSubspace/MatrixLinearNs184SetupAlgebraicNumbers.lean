import Proofs.PolynomialRings.MatrixLinearNs184PolyNatDeg
import Proofs.WittSubspace.MatrixLinearNs184FinrankSubmoduleMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184
open Polynomial NumberField Height Module
open Polynomial.Bivariate (swap)

abbrev AlgebraicNumbers : Type := AlgebraicClosure ℚ

section Curves
variable {L : Type} [Field L]

def ev (G : L[X][X]) (z : L × L) : L := evalEval z.1 z.2 G

def submoduleDef_96 (L : Type) [Field L] (p q : ℕ) : Submodule L (L × L → L) :=
  Submodule.span L (ev '' (box p q : Set L[X][X]))

def artinGaloisDef_56 {ArtinGaloisNs1088 : Type} (V : Submodule L (ArtinGaloisNs1088 → L)) (Z : Finset ArtinGaloisNs1088) : ℕ :=
  finrank L (V.map (LinearMap.funLeft L L (Subtype.val : Z → ArtinGaloisNs1088)))

def convex_measure_eq_lem_120 (G : L[X][X]) (x : L) : L[X] := G.map (evalRingHom x)

open Classical in
def matrix_linear_nonempty_lem_12 (G : L[X][X]) (x : L) : Finset L := (convex_measure_eq_lem_120 G x).roots.toFinset

def CoreArithmeticNs24 (O₁ O₂ : L[X][X]) (x x' : L) : Prop := ∃ y ∈ matrix_linear_nonempty_lem_12 O₁ x, x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y

def Full (O₁ O₂ : L[X][X]) (x : L) : Prop :=
  (matrix_linear_nonempty_lem_12 O₁ x).card = natDegDef_22 O₁ ∧ ∀ y ∈ matrix_linear_nonempty_lem_12 O₁ x, (matrix_linear_nonempty_lem_12 (swap O₂) y).card = polyNatDegDef O₂

def absDef_232 (O₁ O₂ : L[X][X]) (x : L) : L :=
  ((natDegDef_22 O₁ * polyNatDegDef O₂ : ℕ) : L) * x - ∑ y ∈ matrix_linear_nonempty_lem_12 O₁ x, ∑ x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y, x'

def IsMatrixLinearPropPred40 (G : L[X][X]) (n : ℕ) : L → Prop :=
  Nat.rec (motive := fun _ => L → Prop) (fun _ => True)
    (fun _ ih v => (convex_measure_eq_lem_120 G v).Splits ∧ (convex_measure_eq_lem_120 (swap G) v).Splits ∧ (∀ r ∈ matrix_linear_nonempty_lem_12 G v, ih r) ∧ ∀ r ∈ matrix_linear_nonempty_lem_12 (swap G) v, ih r) n

theorem witt_subspace_iff_lem_110 (G : L[X][X]) (v : L) : IsMatrixLinearPropPred40 G 0 v := trivial

theorem witt_subspace_iff_lem_22 (G : L[X][X]) (n : ℕ) (v : L) : IsMatrixLinearPropPred40 G (n + 1) v ↔ (convex_measure_eq_lem_120 G v).Splits ∧ (convex_measure_eq_lem_120 (swap G) v).Splits ∧
    (∀ r ∈ matrix_linear_nonempty_lem_12 G v, IsMatrixLinearPropPred40 G n r) ∧ ∀ r ∈ matrix_linear_nonempty_lem_12 (swap G) v, IsMatrixLinearPropPred40 G n r := Iff.rfl

def defect {r : ℕ} (v : AbsoluteValue L ℝ) (M : Matrix (Fin r) (Fin r) L) : ℝ :=
  ∑ i, Real.log (⨆ l, v (M i l)) - Real.log (v M.det)

end Curves

section WittSubspaceNs360
variable {K L : Type} [Field K] [Field L] [NumberField L]

structure CoreArithmeticNs2200 (s s' : K →+* L) (p₀ : ℕ) where
  S : Finset (FinitePlace L)
  p : FinitePlace L → ℕ
  prime : ∀ w ∈ S, (p w).Prime
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ w ∈ S, p₀ < p w
  small : ∀ w ∈ S, w ((p w : ℕ) : L) < 1
  law : ∀ w ∈ S, ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

variable {s s' : K →+* L} {p₀ : ℕ}

def CoreArithmeticNs2200.core_arithmetic_mem_lem_6 (Λ : CoreArithmeticNs2200 s s' p₀) (w : FinitePlace L) : ℝ := -Real.log (w ((Λ.p w : ℕ) : L))

def CoreArithmeticNs2200.wt (Λ : CoreArithmeticNs2200 s s' p₀) : ℝ := ∑ w ∈ Λ.S, Λ.core_arithmetic_mem_lem_6 w

def CoreArithmeticNs2200.convex_measure_eq_zero_lem_24 (Λ : CoreArithmeticNs2200 s s' p₀) (D : ℕ) (c c' : FinitePlace L → L) : ℝ :=
  ∑ w ∈ Λ.S, logFinPlaceDef D w (Λ.p w) ![c w, 1] ![c' w, 1]

structure WittSubspaceSetupNs (K L : Type) [Field K] [Field L] [NumberField L] where
  a : FinitePlace L → K
  c : FinitePlace L → K
  ne : ∀ w, c w ≠ 0

def WittSubspaceSetupNs.u (τ : WittSubspaceSetupNs K L) (s : K →+* L) (x : L) : FinitePlace L → L := fun w => (x - s (τ.a w)) / s (τ.c w)

def MatrixLinearReductionNs (σ σ' : K →+* AlgebraicNumbers) (p₀ : ℕ) (θ : ℝ) : Prop :=
  ∀ Y : Finset AlgebraicNumbers, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* AlgebraicNumbers) (s s' : K →+* L),
    j.comp s = σ ∧ j.comp s' = σ' ∧ (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : CoreArithmeticNs2200 s s' p₀, θ * finrank ℚ L ≤ Λ.wt

def ConvexMeasureNs1754 (U : ℝ) (n : ℕ) (A : Set L) : Prop :=
  ∃ g : Fin (n ^ 2) → L[X], Submodule.span L (Set.range g) = degreeLT L (n ^ 2) ∧
    ∀ x ∈ A, logHeight (fun a => (g a).eval x) ≤ 2 * n * U

end WittSubspaceNs360

structure ConvexMeasureNs1122 where
  (D Q s₀ m j₀ M M' T s₁ j₁ E N p₀ : ℕ)
  hD : 1 ≤ D
  hQ : 1 ≤ Q
  hm : s₀ ^ 2 = m + 1
  prop_fld_212 : 3 ≤ m
  prop_fld_236 : 8 * j₀ * D ≤ m + 1
  val_fld_1218 : 64 * Q * s₀ < j₀
  hM : 6 * (m + 1) + 1 ≤ M
  hM' : 5760 * m ^ 2 * Q * D ≤ M'
  hT : 3456 * M' * m ^ 4 ≤ T
  hj₁ : 4 * T * j₁ * D ≤ s₁ ^ 2
  val_fld_666 : 32 * T * Q * s₁ < j₁
  hs₁ : 2 * (m + 1) ≤ s₁
  hE : 60 * m ^ 3 * (44 * m ^ 4 * M ^ 2) * s₁ ≤ E
  hN : 4096 * m ^ 2 * M' * (3 * m ^ 2 * (16 * m ^ 4 * M * E + 8 * m ^ 2 * s₁ ^ 2 + 8 * m ^ 3)) ≤ N
  hp : 4 * m * s₁ ^ 2 + 2 ≤ p₀

namespace ConvexMeasureNs1122
variable (P : ConvexMeasureNs1122)
def PolynomialRingsNs2238 : ℕ := 44 * P.m ^ 4 * P.M ^ 2
def coreArithmeticDef_1150 : ℕ := 16 * P.m ^ 4 * P.M * P.E + 8 * P.m ^ 2 * P.s₁ ^ 2 + 8 * P.m ^ 3
def fail : ℕ := 3 * P.m ^ 2 * P.coreArithmeticDef_1150
def core_arithmetic_le_lem_90 : ℝ := P.M / (P.M - 1)
end ConvexMeasureNs1122

section Setup
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

structure SchemesCurvesNs40 (L : Type) [Field L] [NumberField L] (P : ConvexMeasureNs1122) (U : ℝ) where
  hh : L → ℝ
  nonneg : ∀ x, 0 ≤ hh x
  close : ∀ x, |hh x - logHeight₁ x| ≤ U
  B₀ : L[X]
  B₁ : L[X]
  convexMeasureDef_172 : B₀.natDegree ≤ P.E
  logDef_28 : B₁.natDegree ≤ P.E
  val_fld_1588 : B₁ ≠ 0
  prop_fld_266 : ∀ c : L, B₀ - C c * B₁ ≠ 0
  mul : ∀ x, B₁.eval x ≠ 0 → hh (B₀.eval x / B₁.eval x) = P.E * hh x
  abs_le_fld_14 : ConvexMeasureNs1754 U P.s₀ {x | P.s₀ * hh x ≤ U}
  abs_le_fld_2 : ConvexMeasureNs1754 U P.s₁ {x | P.s₁ * hh x ≤ U}

def SchemesCurvesNs40.MatrixLinearNs364 {P : ConvexMeasureNs1122} {U : ℝ} (A : SchemesCurvesNs40 L P U) (s : K →+* L) (X : Finset K) (t : K → K) : Prop :=
  ∀ x ∈ X, A.B₁.eval (s x) ≠ 0 ∧ s (t x) = A.B₀.eval (s x) / A.B₁.eval (s x) ∧ P.E * P.s₀ * A.hh (s x) ≤ U

structure ConvexMeasureNs30 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] where
  P : ConvexMeasureNs1122
  U : ℝ
  s : K →+* L
  s' : K →+* L
  Λ : CoreArithmeticNs2200 s s' P.p₀
  A : SchemesCurvesNs40 L P U
  A' : SchemesCurvesNs40 L P U
  X : Finset K
  t : K → K
  hD : finrank ℚ K ^ 2 ≤ P.D
  hU : (finrank ℚ L : ℝ) ≤ U
  hwt : U ≤ P.Q * Λ.wt
  hX : P.m + 1 ≤ X.card
  convex_measure_eq_zero_lem_160 : A.MatrixLinearNs364 s X t
  fits' : A'.MatrixLinearNs364 s' X t

namespace ConvexMeasureNs30
variable (S : ConvexMeasureNs30 K L)

def matrix_linear_le_lem_12 (x : K) : L × L := (S.s x, S.s' x)

def artinGaloisDef_44 (τ : WittSubspaceSetupNs K L) (z : L × L) : ℝ := S.Λ.convex_measure_eq_zero_lem_24 S.P.D (τ.u S.s z.1) (τ.u S.s' z.2)

def wittSubspaceDef_366 (τ : WittSubspaceSetupNs K L) (x x' : L) : ℝ := S.Λ.convex_measure_eq_zero_lem_24 S.P.D (τ.u S.s x) (τ.u S.s x')

open Classical in
def on (G : L[X][X]) : Finset K := S.X.filter fun x => ev G (S.matrix_linear_le_lem_12 x) = 0

open Classical in
def IsCardLePred12 (τ : WittSubspaceSetupNs K L) (A : Finset K) : Prop :=
  A ⊆ S.X ∧ A.card = S.P.m + 1 ∧
    ∀ w ∈ S.Λ.S, ∀ c : L, 2 * (A.filter fun a => complex_analytic_eq_lem_4 w ![τ.u S.s (S.s a) w, 1] ![c, 1] < 1).card ≤ A.card

def IsFinPlaceCardLePred (τ : WittSubspaceSetupNs K L) : Prop :=
  ∀ (c : FinitePlace L → L) (T : Finset L),
    (∀ x ∈ T, S.P.s₀ * S.A.hh x ≤ S.U ∧ 8 * S.Λ.convex_measure_eq_zero_lem_24 S.P.D (τ.u S.s x) c ≤ S.Λ.wt) → T.card ≤ S.P.m

def IsMvpolyPolyNeZeroPred8 (CoreArithmeticNs1748 : L[X][X]) : Prop :=
  CoreArithmeticNs1748 ≠ 0 ∧ CoreArithmeticNs1748 ∈ box S.P.m S.P.m ∧ ∀ x ∈ S.X, ev CoreArithmeticNs1748 (S.matrix_linear_le_lem_12 x) = 0 ∧ ev CoreArithmeticNs1748 (S.matrix_linear_le_lem_12 (S.t x)) = 0

def CombinatoricsGraphNs34 (CoreArithmeticNs1748 : L[X][X]) : Prop :=
  S.IsMvpolyPolyNeZeroPred8 CoreArithmeticNs1748 ∧ ∀ x ∈ S.X, IsMatrixLinearPropPred40 CoreArithmeticNs1748 (2 * S.P.m + 2) (S.s x) ∧ IsMatrixLinearPropPred40 CoreArithmeticNs1748 (2 * S.P.m + 2) (S.s' x)

def IsCardLtPred4 (CoreArithmeticNs1748 towerBound : L[X][X]) : Prop := MatrixLinearNs232 S.P.m towerBound ∧ towerBound ∣ CoreArithmeticNs1748 ∧ S.P.N < (S.on towerBound).card

def SchemesCurvesNs522 (ρ : ℝ) (z : L × L) : Prop :=
  S.P.E * S.A'.hh z.2 ≤ ρ * S.P.core_arithmetic_le_lem_90 * (S.P.E * S.A.hh z.1) + 2 * S.P.PolynomialRingsNs2238 * S.U ∧
    S.P.E * S.A.hh z.1 ≤ ρ⁻¹ * S.P.core_arithmetic_le_lem_90 * (S.P.E * S.A'.hh z.2) + 2 * S.P.PolynomialRingsNs2238 * S.U

def IsIdealExistsPred32 (towerBound : L[X][X]) (ρ : ℝ) : Prop :=
  1 ≤ S.P.m * ρ ∧ ρ ≤ S.P.m ∧ ∃ WittSubspaceNs304 : Finset (L × L), WittSubspaceNs304.card ≤ 8 * S.P.m ^ 4 * S.P.M * S.P.E ∧
    ∀ z, ev towerBound z = 0 → z ∉ WittSubspaceNs304 → S.SchemesCurvesNs522 ρ z

def ConvexMeasureFlatNs (CoreArithmeticNs1748 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) : Prop :=
  S.CombinatoricsGraphNs34 CoreArithmeticNs1748 ∧ S.IsCardLtPred4 CoreArithmeticNs1748 O₁ ∧ S.IsCardLtPred4 CoreArithmeticNs1748 O₂ ∧ S.IsIdealExistsPred32 O₁ ρ₁ ∧ S.IsIdealExistsPred32 O₂ ρ₂ ∧ ρ₁ ≤ ρ₂ ∧
    polyNatDegDef O₁ * natDegDef_22 O₂ ≤ natDegDef_22 O₁ * polyNatDegDef O₂ ∧ ¬ (polyNatDegDef O₂ = 1 ∧ Associated O₁ O₂)

def IsWittSubspaceLePred130 (τ₁ τ₂ : WittSubspaceSetupNs K L) (ρ : ℝ) (z : L × L) : Prop :=
  S.SchemesCurvesNs522 ρ z ∧ (S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U →
    S.P.T * S.artinGaloisDef_44 τ₁ z ≤ S.Λ.wt ∧ S.P.T * S.artinGaloisDef_44 τ₂ z ≤ S.Λ.wt)

def absDef_4 (O₁ O₂ : L[X][X]) (τ : WittSubspaceSetupNs K L) (x : L) (ConvexMeasureGenNs : Finset L) : Prop :=
  (∀ v, v ∈ ConvexMeasureGenNs ↔ Relation.ReflTransGen (CoreArithmeticNs24 O₁ O₂) x v) ∧ ConvexMeasureGenNs.card ≤ S.P.m ∧
    ∀ v ∈ ConvexMeasureGenNs, Full O₁ O₂ v ∧ (∃ v', CoreArithmeticNs24 O₁ O₂ v v' ∧ v' ≠ v) ∧ S.P.T * S.wittSubspaceDef_366 τ x v ≤ 2 * S.P.m * S.Λ.wt

end ConvexMeasureNs30
end Setup
end MatrixLinearNs184

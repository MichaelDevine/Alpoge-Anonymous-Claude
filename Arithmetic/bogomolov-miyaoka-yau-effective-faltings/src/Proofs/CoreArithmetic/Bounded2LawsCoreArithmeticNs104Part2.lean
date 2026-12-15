import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspacePoints
import Proofs.AbelianHeights.AllDegreesFormSumStruct134

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 IsCoreArithmeticExistsPred358)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

structure CoreArithmeticNs104 (A : ConvexMeasureReductionNs) (n : ℕ) where
  S : CoreArithmeticNs106 A n
  r : ℕ
  mon : Finset (Fin r) → A.CoreArithmeticNs16
  prop_fld_1396 : mon ∅ = 1
  x : ℝ
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  val_fld_6270 : ℝ
  val_fld_610 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ

class WittSubspaceNs18 (σ : Type) where
  int : σ → Bool
def CombinatoricsGraphNs820 {X : Type} [MetricSpace X] [MulAction SchemesCurvesNs400 X] {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 φ Z) p ∧ dist (g • pt) pt ≤ δ
def coreArithmeticDef_2408 {σ : Type} {r : ℕ} (φ : (σ → ℤ) → σ → ℤ) (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => if l.2 = ∅ then φ (fun α => v (α, ∅)) l.1 else v l
def coreArithmeticDef_478 {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
def coreArithmeticDef_2272 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace CoreArithmeticNs104
variable {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def coreArithmeticDef_1504 (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.CoreArithmeticNs16 := if b then (if I = ∅ then 1 else 0) else K.mon I
def val (c : K.C → ℤ) : A.CoreArithmeticNs16 := ∑ I, (c I : A.CoreArithmeticNs16) * K.mon I
def polynomial_rings_eq_lem_4394 (σ : Type) [DecidableEq σ] [WittSubspaceNs18 σ] (α : σ) (l : σ × K.C) : A.CoreArithmeticNs16 := if l.1 = α then K.row (WittSubspaceNs18.int α) l.2 else 0
def IsTensorLiouvilleLtPred (I : K.C) : ℝ := if I = ∅ then 0 else K.x
def r₀ : ℕ := ⌈2 * K.x / K.L⌉₊
def IsMatrixLinearLePred {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := max K.val_fld_6270 (z l.1 - K.IsTensorLiouvilleLtPred l.2)
def PolynomialRingsNs10 (b : Bool) (z : ℝ) : Prop :=
  (b = true ∧ z = K.val_fld_6270) ∨ ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ (b = false → K.r₀ ≤ i) ∧ z = K.val_fld_610 + i * K.L
def exp_eventually_lem_18 (t : ℝ) (I : K.C) : ℝ := if 3 * K.x ≤ t then K.J / (K.Q : ℝ) ^ 12 - K.IsTensorLiouvilleLtPred I else -3 * K.J
def ConvexMeasureNs408 (c : ℕ) (y : A.M.F) : Prop := A.ConvexMeasureNs4 (c * K.ρ) (c * K.D₀) y
def TensorLiouvilleNs118 (y : A.M.F) : Prop := A.ConvexMeasureNs4 K.ρ₀ K.D₁ y
def CoreArithmeticNs2922 (y : A.M.F) : Prop := A.ConvexMeasureNs4 (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def CoreArithmeticNs3162 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.ConvexMeasureNs408 c y ∧ K.S.MatrixLinearCommNs Z w a y e (i * K.π) (c * K.μ)
def affineHeight {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Heights.mass_2 n K.S.κ (fun j => a (α, j)) * z α

structure CoreArithmeticNs1444 : Prop where
  prop_fld_278 : 100 ≤ K.Q
  core_arithmetic_le_lem_538 : 0 < n
  inj_le_lem_42 : n ≤ K.Q
  combinatorics_graph_le_lem_480 : (K.Q : ℝ) ^ 60 ≤ K.J
  convex_measure_le_lem_2478 : (K.Q : ℝ) ^ 60 ≤ K.lam
  ackermannBound : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.mvpoly_poly_eq_lem_4 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  coreArithmeticDef_2634 : K.S.coreArithmeticDef_2634 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.CombinatoricsGraphNs470 ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.AbelianHeightsNs490 ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  coreArithmeticDef_1400 : 0 ≤ K.S.coreArithmeticDef_1400 ∧ (K.Q : ℝ) ^ 20 * K.S.coreArithmeticDef_1400 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  exp_eventually_lem_18 : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  normDef_24 : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) ≤ K.π
  IsSchemesCurvesNeZeroPred10 : 1 ≤ K.val_fld_6270 ∧ 0 ≤ K.S.artinGaloisDef_1300 ∧ K.val_fld_6270 + K.S.artinGaloisDef_1300 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.val_fld_6270 ≤ K.val_fld_610 ∧ K.val_fld_610 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  coreArithmeticDef_804 : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.val_fld_6270 ∧
    logDef_84 K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  card_eq_lem_318 : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.coreArithmeticDef_1504 60
  field : finrankLogDef_16 A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, logHeightFinrankDef_2 (K.mon I) ≤ K.IsTensorLiouvilleLtPred I
  flat : 3 * K.x ≤ idealFinrankLogDef_2 n A.F ∧ 3 * K.x ≤ K.J
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
def IsCoreArithmeticExistsPred502 : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → convexMeasureDef_52), K.PolynomialRingsNs10 b z →
  ConvexMeasureNs2086 V (fun I => max K.val_fld_6270 (z - K.IsTensorLiouvilleLtPred I)) 0 →
  ∃ y, A.ConvexMeasureNs4 K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.coreArithmeticDef_1504 90 * K.lam * K.J) y ∧
    K.S.MatrixLinearCommNs V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.coreArithmeticDef_1504 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
def ExpCardAbsStruct : Prop := ∀ (y : A.CoreArithmeticNs16) (z : ℝ), SumStruct134 n y → logHeightFinrankDef_2 y ≤ z → 2 * K.x ≤ z → ∃ c : K.C → ℤ, y = K.val c ∧
  (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + K.J / (K.Q : ℝ) ^ 13 - K.x)
structure Std : Prop where
  num : K.CoreArithmeticNs1444
  one : K.IsCoreArithmeticExistsPred502
  val_fld_6678 : K.ExpCardAbsStruct
end CoreArithmeticNs104

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : WittSubspaceNs18 (MatrixLinearNs1586 dep) := ⟨Prod.snd⟩
structure WittSubspaceNs8 (K : CoreArithmeticNs104 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  prop_fld_1332 : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (WittSubspaceNs122 dep) ≤ K.Q

section h_step_hyp_6914
variable (K : CoreArithmeticNs104 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev CoreArithmeticStruct12 : Type := WittSubspaceNs122 dep × Fin (K.Q ^ 13 + 1)
abbrev MatrixLinearNs1568 : Type := CoreArithmeticStruct12 K dep ⊕ MatrixLinearNs1586 dep
def core_arithmetic_le_lem_14 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def top (l : ι) : ℕ := max (core_arithmetic_le_lem_14 K τ l) K.r₀
def IsConvexMeasureEqZeroPred14 (β : WittSubspaceNs122 dep) : ℕ → MatrixLinearNs1568 K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) - (i + 1)))
def matrix_linear_le_lem_4 : MatrixLinearNs1568 K dep → ℝ
  | .inl x => K.val_fld_610 + ((top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1) - x.2 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.val_fld_610
  | .inr (_, true) => K.val_fld_6270
def IsAbsLePred194 (x : CoreArithmeticStruct12 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) < top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1.1) then IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 x.1.1) (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1.1) - x.1.2) x.2 else 0
def absDef_20 : MatrixLinearNs1568 K dep × Fin n → ℝ≥0
  | (.inl x, j) => IsAbsLePred194 K dep τ (x, j)
  | (.inr _, _) => 0
def absAbsDef_14 : MatrixLinearNs1568 K dep × Fin n → ℝ≥0
  | (.inl x, j) => IsAbsLePred194 K dep τ (x, j)
  | (.inr (β, false), j) => IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) 0 j
  | (.inr (_, true), _) => 0
def ArtinGaloisStruct12 : MatrixLinearNs1586 dep → MatrixLinearNs1568 K dep
  | (β, false) => IsConvexMeasureEqZeroPred14 K dep τ β (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))
  | (β, true) => .inr (β, true)
def mvpolyPolyDef_720 (ω : ι → ℝ≥0) : MatrixLinearNs1586 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) then IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) j else 0
  | ((_, false), _) => 0
def absSumDef_18 (ω : ι → ℝ≥0) : MatrixLinearNs1568 K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => mvpolyPolyDef_720 K dep τ ω (x, j)
def absSumDef_8 (u : ℤ) (v : MatrixLinearNs1568 K dep → ℤ) : MatrixLinearNs1568 K dep → ℤ
  | .inl x => if (x.2 : ℕ) < top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1) then ∑ k ∈ Finset.range (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1) - x.2 + 1),
      u ^ (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1) - x.2 - k) * v (IsConvexMeasureEqZeroPred14 K dep τ x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

instance : WittSubspaceNs18 (CoreArithmeticStruct12 K dep) := ⟨fun x => decide ((x.2 : ℕ) ≠ 0)⟩
instance : WittSubspaceNs18 (MatrixLinearNs1568 K dep) := ⟨Sum.elim WittSubspaceNs18.int fun _ => true⟩
def coreArithmeticDef_1942 (z : ι → K.C → ℤ) : (MatrixLinearNs1568 K dep × K.C → ℤ) → MatrixLinearNs1568 K dep × K.C → ℤ :=
  coreArithmeticDef_2272 (fun β : WittSubspaceNs122 dep => ArtinGaloisStruct12 K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
def coreArithmeticDef_2810 (y : ι → K.C → ℤ) : (MatrixLinearNs1568 K dep × K.C → ℤ) → MatrixLinearNs1568 K dep × K.C → ℤ :=
  coreArithmeticDef_2272 (fun β : WittSubspaceNs122 dep => (Sum.inr (β, false) : MatrixLinearNs1568 K dep)) (fun β => .inr (β, true)) fun β => y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
def coreArithmeticDef_356 (z : ι → K.C → ℤ) : (MatrixLinearNs1586 dep × K.C → ℤ) → MatrixLinearNs1586 dep × K.C → ℤ :=
  coreArithmeticDef_2272 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep)) (fun β => (β, true)) fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
def coreArithmeticDef_1100 (z : ι → K.C → ℤ) : MatrixLinearNs1586 dep → MatrixLinearNs1586 dep × K.C → A.CoreArithmeticNs16 := G.matrix_linear_exists_lem dep (fun l => K.val (z l)) (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))

structure CoreArithmeticLawsNs where
  I₀ : Finset CombinatoricsGraphNs16
  I : Finset CombinatoricsGraphNs16
  I' : Finset CombinatoricsGraphNs16
  Z : MatrixLinearNs1568 K dep × K.C → convexMeasureDef_52
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → SchemesCurvesNs400
  lin_indep_submodule_disjoint_exists_lem : Disjoint I I'
  prop_fld_648 : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set CombinatoricsGraphNs16)
  prop_fld_2392 : ∀ x, DependsOn (Z (.inr x, ∅)) (I' : Set CombinatoricsGraphNs16)
  side : I₀ ⊆ I ∧ (∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set CombinatoricsGraphNs16)) ∧ ∀ l, WittSubspacePointsNs4 I₀ (h l)
  val_fld_160 : ConvexMeasureNs2086 Z (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep τ)) 0
  val_fld_3420 : ConvexMeasureNs2086 (Z ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep τ ∘ ArtinGaloisStruct12 K dep τ)) 0
  val_fld_2600 : K.CoreArithmeticNs3162 (Z ∘ Prod.map Sum.inl id) (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep)) (IsAbsLePred194 K dep τ) y₀ (K.coreArithmeticDef_1504 60) 100 1
  val_fld_4074 : K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ) y₀ (K.coreArithmeticDef_1504 60) 100 1
  detDef_6 : K.TensorLiouvilleNs118 yp ∧ K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 _) (absAbsDef_14 K dep τ) yp (K.coreArithmeticDef_1504 60) 100 1
  prop_fld : ∀ ω, K.CoreArithmeticNs3162 (Z ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (mvpolyPolyDef_720 K dep τ ω) (Θ ω) (K.coreArithmeticDef_1504 60) 100 1
  prop_fld_1918 : ∀ ω, K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 _) (absSumDef_18 K dep τ ω) (Θ ω) (K.coreArithmeticDef_1504 60) 100 1
  card_eq_lem_300 : U 0 = y₀ ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧ ∀ l ≤ K.j₀, K.ConvexMeasureNs408 (K.Q ^ 43) (U l) ∧
    norm_integral_eq_of_measurable_lem (U l).matrix_linear_eq_lem_3254 ≤ √2 ^ l * tac_step_4 K.S (absDef_20 K dep τ) 0 + 2 ^ l * (2 * K.coreArithmeticDef_1504 60)
variable {K dep τ}
def CoreArithmeticLawsNs.F (R : CoreArithmeticLawsNs K dep τ) : MatrixLinearNs1586 dep × K.C → convexMeasureDef_52 := R.Z ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id
def CoreArithmeticLawsNs.IsConvexMeasureExistsPred2 (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • R.y₀)
def CoreArithmeticLawsNs.primePrimeDef_28 (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure CoreArithmeticNs3170 (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.val_fld_6270
  step : ∀ (β : WittSubspaceNs122 dep) (i : ℕ), i + 1 ≤ top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) → CombinatoricsGraphNs820 (X := A.X q) R.Z ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • R.yp))
    (coreArithmeticDef_2408 (coreArithmeticDef_478 (IsConvexMeasureEqZeroPred14 K dep τ β (i + 1)) (IsConvexMeasureEqZeroPred14 K dep τ β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.coreArithmeticDef_1504 59)
  merge : ∀ l < K.j₀, A.B.suppSumDef q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.suppSumDef q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
def CoreArithmeticLawsNs.CoreArithmeticNs130 (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.suppSumDef q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def CoreArithmeticLawsNs.IsPrimePrimeEqPred (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  CombinatoricsGraphNs820 R.Z (R.IsConvexMeasureExistsPred2 q m) (coreArithmeticDef_2408 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end h_step_hyp_6914

section Laws
variable (K : CoreArithmeticNs104 A n) {dep : ι → ℕ} (q : Nat.Primes) (CombinatoricsGraphNs978 : ι → ℕ) (Λ : A.X q) (F : MatrixLinearNs1586 dep × K.C → convexMeasureDef_52)
def IsExpAbsLePred8 (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ CombinatoricsGraphNs978 l * Real.exp (K.exp_eventually_lem_18 (CombinatoricsGraphNs978 l * Real.log (q : ℕ)) I))
def IsExpAbsExistsPred16 (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ,
  (∀ l I, |(y l I : ℝ)| ≤ if I = ∅ then Real.exp (K.exp_eventually_lem_18 (CombinatoricsGraphNs978 l * Real.log (q : ℕ)) ∅) else 0) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ CombinatoricsGraphNs978 l
def IsLogLePred8 : Prop := Real.log (q : ℕ) * dist Λ Chain2.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def IsCoreArithmeticLePred394 : Prop := ∀ (y : A.M.F) (e : ℝ), K.CoreArithmeticNs2922 y → 0 ≤ e → K.S.IsMvpolyPolyPropPred200 F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.logPrimeDef_12 q Λ y ≤ K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.coreArithmeticDef_1504 40 * K.J
def IsLogLePred16 (IsMatrixLinearExistsPred640 : MatrixLinearNs1586 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : WittSubspaceNs122 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.CoreArithmeticNs3162 F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.coreArithmeticDef_1504 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight IsMatrixLinearExistsPred640 (G.wt dep s t) - K.coreArithmeticDef_1504 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.mvpoly_poly_coeff_ne_zero_lem q).b y Λ
def IsLogExistsPred28 : Prop := ∀ z, IsExpAbsExistsPred16 K q CombinatoricsGraphNs978 z →
  ∃ h : SchemesCurvesNs400, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.coreArithmeticDef_1504 10 * K.J ∧ MatrixLinearNs2764 (convexMeasureDef_90 h F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) F) K.π
def IsLogLePred22 (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.CoreArithmeticNs3162 F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) x (K.coreArithmeticDef_1504 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + K.coreArithmeticDef_1504 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.mvpoly_poly_coeff_ne_zero_lem q).b v Λ + K.J * tensorLiouvilleDef_126 v.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 ≤ Real.log (q : ℕ) * (A.mvpoly_poly_coeff_ne_zero_lem q).b v p
end Laws

structure CoreArithmeticLawsNs2 (K : CoreArithmeticNs104 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : MatrixLinearNs1586 dep × K.C → convexMeasureDef_52
  IsMatrixLinearExistsPred640 : MatrixLinearNs1586 dep → ℝ
  CombinatoricsGraphNs978 : ι → ℕ
  mv : (ι → K.C → ℤ) → SchemesCurvesNs400
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  convex_measure_eq_lem_7024 : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 Λ = 0
  val_fld_160 : ConvexMeasureNs2086 F (K.IsMatrixLinearLePred IsMatrixLinearExistsPred640) 0
  size : ∀ α, K.PolynomialRingsNs10 α.2 (IsMatrixLinearExistsPred640 α) ∧ K.val_fld_6270 ≤ IsMatrixLinearExistsPred640 α
  IsMatrixLinearLePred76 : ∀ l, τ l * K.J ≤ CombinatoricsGraphNs978 l * Real.log (q : ℕ) ∧ CombinatoricsGraphNs978 l * Real.log (q : ℕ) ≤ 2 * K.J
  convex_measure_eq_zero_lem_490 : mv 0 = 1
  prop_fld_1470 : ∀ z, IsExpAbsLePred8 K q CombinatoricsGraphNs978 2 z → MatrixLinearNs2764 (convexMeasureDef_90 (mv z) F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) F) K.π
  IsSumZmodLePred8 : IsLogLePred8 K q Λ
  top : IsCoreArithmeticLePred394 K q Λ F
  wittSubspaceDef_534 : IsLogLePred16 K q Λ F IsMatrixLinearExistsPred640
  small : IsLogExistsPred28 K q CombinatoricsGraphNs978 Λ F

abbrev coreArithmeticDef_328 (K : CoreArithmeticNs104 A n) (dep : ι → ℕ) := ∀ P : A.CoreArithmeticInjNs2, ConvexMeasureNs1482 A n P (MatrixLinearNs1586 dep × K.C) → (A.tensor_liouville_le_lem_2 P).M.Sub Unit
def abs_sum_eq_lem_10 (K : CoreArithmeticNs104 A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : WittSubspaceNs122 dep → ℝ≥0) (b : ℝ) : coreArithmeticDef_328 K dep :=
  fun P E => (K.S.IsConvexMeasureExistsPred2 (coreArithmeticDef_1100 K dep z) (G.wt dep s t) P E).step b
def IsCoreArithmeticMemPred4 {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} (U : coreArithmeticDef_328 K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, MatrixLinearNs1134 (fun ω α => E α ω) →
  ∀ h : SchemesCurvesNs400, (∀ α, convex_measure_eq_lem_1760 h (E α) = E α) → ((A.tensor_liouville_le_lem_2 P).act.hom h).app Unit (U P E) = U P E

namespace CoreArithmeticLawsNs2
variable {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ)
abbrev ConvexMeasureNs1540 (z : ι → K.C → ℤ) : Prop := IsExpAbsLePred8 K a.q a.CombinatoricsGraphNs978 1 z
def IsLogExistsPred52 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.mvpoly_poly_coeff_ne_zero_lem a.q).convex_measure_eq_lem_7024 p = 0 ∧ IsLogLePred22 K a.q a.Λ a.F ω p ∧
  ∀ z, a.ConvexMeasureNs1540 z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.coreArithmeticDef_1504 10 * K.J
def ConvexMeasureSitesNs2 (x : G.CoreArithmeticModNs dep (ι → K.C → ℤ)) : Prop := a.ConvexMeasureNs1540 x.y ∧ IsCoreArithmeticExistsPred358 x.s x.t
def coreArithmeticDef_44 (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.MatrixLinearNs1182 a.q (a.mv z • a.Λ) T
def MatrixLinearNs310 (T : A.M.Sub Unit) (U : coreArithmeticDef_328 K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.ConvexMeasureNs104 T ∧ -A.deg_ne_lem T + 4 ≤ c * K.D₀ ∧ K.S.ConvexMeasureNs2124 (c * K.μ) fun P =>
    ∀ E, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P T) (U P E) ≤ ϱ
structure CoreArithmeticLawsNs8 where
  x : (WittSubspaceNs122 dep → ℝ≥0) → (WittSubspaceNs122 dep → ℝ≥0) → A.M.F
  core_arithmetic_eq_of_matrix_lem_476 : (WittSubspaceNs122 dep → ℝ≥0) → (WittSubspaceNs122 dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.ConvexMeasureReductionNs2 (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.TensorLiouvilleNs118 (x s t) ∧ K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep s t) (x s t) (K.coreArithmeticDef_1504 60) 100 1 ∧
    A.D (x s t) ≤ K.affineHeight a.IsMatrixLinearExistsPred640 (G.wt dep s t) + K.coreArithmeticDef_1504 60 * K.lam * K.J ∧ norm_integral_eq_of_measurable_lem (x s t).matrix_linear_eq_lem_3254 ≤ K.Q * K.lam ∧
    A.logPrimeDef_12 a.q a.Λ (x s t) ≤ 2 * K.coreArithmeticDef_1504 9 * K.lam * K.J
  coreArithmeticDef_804 : ∀ s t b, b * K.sig ≤ core_arithmetic_eq_of_matrix_lem_476 s t b ∧ core_arithmetic_eq_of_matrix_lem_476 s t b ≤ b * K.sig + 2 * K.coreArithmeticDef_1504 4
  matrix_linear_eq_zero_lem_1696 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.coreArithmeticDef_1504 4 * K.J) ≤ A.MatrixLinearNs1182 a.q a.Λ ((x s t).step (core_arithmetic_eq_of_matrix_lem_476 s t b))
variable {a}
def CoreArithmeticLawsNs8.val (V : a.CoreArithmeticLawsNs8) (x : G.CoreArithmeticModNs dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.convexMeasureDef_344 (a.mv x.y) ((V.x x.s x.t).step (V.core_arithmetic_eq_of_matrix_lem_476 x.s x.t x.β))
def CoreArithmeticLawsNs8.coreArithmeticDef_826 (V : a.CoreArithmeticLawsNs8) (x : G.CoreArithmeticModNs dep (ι → K.C → ℤ)) : coreArithmeticDef_328 K dep := abs_sum_eq_lem_10 K x.y x.s x.t (V.core_arithmetic_eq_of_matrix_lem_476 x.s x.t x.β)
end CoreArithmeticLawsNs2

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

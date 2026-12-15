module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix262Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

structure Closed2 extends ConvexMeasureNs1682.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toCoreArithmeticNs170.Sub ι)
  prop_fld_1106 : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  matrix_mem_fld_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  convex_measure_prop_of_matrix_lem_4 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.tensorLiouvilleDef_10 t ∈ C ι
  prop_fld_1370 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.convex_measure_eq_lem_4092 T ∈ C (ι ⊕ κ)
  tensorPower : ℝ → ∀ {ι : Type} [Fintype ι], toCoreArithmeticNs170.Sub ι → toCoreArithmeticNs170.Sub ι
  submodule_lt_lem_10 : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, tensorPower t S ∈ C ι
  prop_fld_156 : ∀ t {ι} [Fintype ι] (A : L ι), tensorPower t A.1 = (shift (-t) ι A).1
  polynomial_rings_le_lem_388 : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, tensorPower t S ≤ S
  core_arithmetic_eq_lem_20178 : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, tensorPower t S ⊔ tensorPower φ (o.pow ι) = tensorPower t (S ⊔ tensorPower (φ - t) (o.pow ι))
  prop_fld_1992 : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ tensorPower φ (o.pow ι) ∈ L ι
  card_eq_of_matrix_lem_10 : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ tensorPower φ (o.pow ι)) (T ⊔ tensorPower φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toCoreArithmeticNs170.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ tensorPower n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ tensorPower n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (tensorPower (-φ) (o.pow ι)) + rel (tensorPower φ (o.pow ι)) A) atTop (𝓝 0)

namespace Closed2
variable (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub (ι : Type) := T.toCoreArithmeticNs170.Sub ι
abbrev X := T.toConvexMeasureNs1682.X
def ConvexMeasureNs26 (S : T.toCoreArithmeticNs170.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.tensorPower t (T.o.pow ι) = T.tensorPower t S
def artinGaloisDef_56 (S : T.toCoreArithmeticNs170.Sub ι) : ℝ := (T.rel S (T.tensorPower 1 (T.o.pow ι))).toReal
def IsArtinGaloisLtPred2 (S S' : T.toCoreArithmeticNs170.Sub ι) : ℝ := (T.rel S S').toReal - (T.rel S' S).toReal
def coreArithmeticDef_804 (φ : ℝ) (S : T.Sub ι) : T.Sub ι := S ⊔ T.tensorPower φ (T.o.pow ι)
def coeffAbsSumDef (S : T.Sub ι) (φ : ℝ) : ℝ := (T.rel S (T.tensorPower φ (T.o.pow ι))).toReal
def CoreArithmeticNs2624 (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
def ConvexMeasureNs488 (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
def IsWittSubspaceExistsPred284 (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.CoreArithmeticNs2624 s S then h.choose else ⊥
open Classical in
def IsWittSubspaceExistsPred (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.ConvexMeasureNs488 s S then h.choose else ⊥
def IsAbsExistsPred10 (S : T.Sub ι) : T.Sub ι := T.IsWittSubspaceExistsPred (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.tensorPower (-t) S)
def MatrixLinearNs (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  CoreArithmeticNs170.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.tensorPower (padicValInt ℓ q) S
def MatrixStruct90 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  CoreArithmeticNs170.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end Closed2

end PlacedTensorLiouville

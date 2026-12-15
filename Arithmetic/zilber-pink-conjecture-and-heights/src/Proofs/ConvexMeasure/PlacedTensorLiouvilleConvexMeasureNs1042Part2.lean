module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticExistsPart3
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearNs1334Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace MatrixLinearNs110
open MatrixLinearNs2678
variable (A : MatrixLinearNs110) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]


def ConvexMeasureNs1042 (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.IsAbsExistsPred4) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.ConvexMeasureNs846 (ι ⊕ μ) (matrix_linear_prop_lem_1388 S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.sumDef_354 U a₀ ≤ y' ∧
        A.ConvexMeasureNs846 (Fin n ⊕ μ) (matrix_linear_prop_lem_1388 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) S') (Sum.elim a₀ a') 0 X' y'

def ConvexMeasureNs1416 (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ),
    (∀ j, U j ∈ A.IsAbsExistsPred4) ∧
    A.ConvexMeasureNs846 (ι ⊕ Fin n) (matrix_linear_prop_lem_1388 S (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.sumDef_354 U a)

variable {A}
private theorem convex_measure_iff_lem_156 {S : A.M.Sub ι} {B : ℝ} : A.ConvexMeasureNs1042 S B ↔ A.MatrixLinearNs1334 S B := by
  constructor
  · rintro ⟨n, U, a₀, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a₀, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc⟩
  · rintro ⟨ν, _, U, a₀, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a₀ ∘ e.symm, fun _ => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := ((h S' a').trans (ConvexMeasureNs16.left (b := a₀ ∘ e.symm) e
      (MatrixLinearNs2678.matrix_linear_eq_lem_11688 e U) fun i => congrArg a₀ (e.symm_apply_apply i))) X y hc
    have := core_arithmetic_eq_lem_21462 (A := A) e.symm U a₀
    exact ⟨X', y', hX, by linarith, hc⟩

private theorem convex_measure_prop_lem_738 {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.IsAbsExistsPred4)
    (hc : A.ConvexMeasureNs846 (ι ⊕ μ) (matrix_linear_prop_lem_1388 S (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.sumDef_354 U a) : A.ConvexMeasureNs1416 S α s := by
  let e := Fintype.equivFin μ
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X, y, fun _ => hU _, hc.tensor_liouville_eq_of_matrix_lem ((Equiv.refl ι).sumCongr e)
    (by rw [MatrixLinearNs2678.matrix_linear_eq_lem_11850, MatrixLinearNs2678.matrix_linear_eq_lem_1576, MatrixLinearNs2678.matrix_linear_eq_lem_11688]) (by simp), ?_⟩
  rw [core_arithmetic_eq_lem_21462]
  exact (em (X = ∞)).imp_right hs

theorem convex_measure_exists_lem_542 {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : ∃ B, A.ConvexMeasureNs1042 S B :=
  (core_arithmetic_exists_lem_58 h).imp fun _ => convex_measure_iff_lem_156.2

theorem ConvexMeasureNs1042.le {S : A.M.Sub ι} {B : ℝ} (h : A.ConvexMeasureNs1042 S B) (n : ℕ) {s : ℝ}
    (hs : A.ConvexMeasureNs1416 (card_eq_lem_300 n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, U, a, X, y, hU, hc, hs⟩ := hs
  obtain ⟨hX, hb⟩ := ((convex_measure_iff_lem_156.1 h).card_eq_lem_300 n).bound hU hc
  exact hs.elim (absurd · hX) fun hs => by linarith

theorem matrix_linear_ne_of_matrix_lem (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : A.logPrimeSumDef_10 t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := core_arithmetic_exists_lem_58 h
  obtain ⟨B', hB'⟩ := hB.IsAbsExistsPred156 (g := Matrix.fromRows t 1) fun v w hvw => by
    have := congrArg (· ∘ Sum.inr) hvw
    simp only [Matrix.fromRows_mulVec, Sum.elim_comp_inr] at this
    convert this using 1 <;> exact (Matrix.one_mulVec _).symm
  exact ne_top_of_le_ne_top hB'.core_arithmetic_ne_lem_22 (matrix_le_lem_12 t S)

variable {α s s' : ℝ}
theorem ConvexMeasureNs1416.mono {S : A.M.Sub ι} (h : A.ConvexMeasureNs1416 S α s) (hs : s' ≤ s) :
    A.ConvexMeasureNs1416 S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, h.imp_right hs.trans⟩

theorem ConvexMeasureNs1416.combinatoricsGraphDef_24 {S : A.M.Sub ι} (h : A.ConvexMeasureNs1416 S α s) (e : ι ≃ κ) :
    A.ConvexMeasureNs1416 (combinatoricsGraphDef_24 e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc.tensor_liouville_eq_of_matrix_lem (e.sumCongr (Equiv.refl _))
    (by rw [MatrixLinearNs2678.matrix_linear_eq_lem_11850, MatrixLinearNs2678.matrix_linear_eq_lem_1576]) (by simp), h⟩

theorem ConvexMeasureNs1416.matrix_log_inj_exists_lem (S : A.M.Sub ι) (α : ℝ) : A.ConvexMeasureNs1416 S α (α * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  obtain ⟨X, hc⟩ := ConvexMeasureNs846.matrix_log_inj_exists_lem S α
  refine ⟨0, Fin.elim0, Fin.elim0, X, _, fun j => j.elim0, hc.tensor_liouville_eq_of_matrix_lem
    (Equiv.sumEmpty ι (Fin 0)).symm (MatrixLinearNs2678.matrix_linear_eq_lem_11524 MatrixLinearNs2678.matrix_linear_eq_lem_10230) fun _ => rfl, .inr ?_⟩
  rw [core_arithmetic_eq_zero_lem_354]
  linarith [ENNReal.toReal_nonneg (a := X)]

theorem ConvexMeasureNs1416.core_arithmetic_exists_lem_4 {S : A.M.Sub (ι ⊕ κ)} (h' : A.ConvexMeasureNs1416 (flat S) α s')
    (h : A.ConvexMeasureNs1416 (core_arithmetic_eq_lem_20108 S) α s) :
    A.ConvexMeasureNs1416 S α (s + s' + (A.logPrimeSumDef_10 (matrixDef_212 ι κ) S).toReal) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨X'', hX, prop_fld_290⟩ := ConvexMeasureNs846.core_arithmetic_exists_lem_976 hc' hc
  rw [← MatrixLinearNs2678.matrix_linear_eq_lem_8098, Sum.elim_lam_const_lam_const] at prop_fld_290
  refine convex_measure_prop_lem_738 (U := Sum.elim U U') (a := Sum.elim a a') (Sum.forall.2 ⟨hU, hU'⟩) prop_fld_290
    fun hfin => ?_
  obtain ⟨h12, h0⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 h12
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h12 h0, ENNReal.toReal_add h1 h2] at this
  rw [core_arithmetic_eq_lem_1212]
  linarith [hs.resolve_left h0, hs'.resolve_left h1]

theorem ConvexMeasureNs1416.core_arithmetic_prop_of_matrix_log_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {β : ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β)
    (h : A.ConvexMeasureNs1416 (IsAbsExistsPred156 g S) β s) :
    A.ConvexMeasureNs1416 S α (s + (A.logPrimeSumDef_10 g S).toReal - matrixLogPrimeDef g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := ConvexMeasureNs846.core_arithmetic_prop_of_matrix_log_lem (a := fun _ => α) (b := fun _ => β) hg hab hc
  refine convex_measure_prop_lem_738 (U := Sum.elim (fun _ : κ => ⊥) U) (a := Sum.elim (fun _ => β) a)
    (Sum.forall.2 ⟨fun _ => A.convex_measure_mem_lem_250, hU⟩) (hc'.tensor_liouville_eq_of_matrix_lem (Equiv.sumAssoc ι κ (Fin n))
      (by rw [MatrixLinearNs2678.matrix_linear_eq_lem_9680, MatrixLinearNs2678.matrix_linear_eq_lem_8098, MatrixLinearNs2678.matrix_linear_eq_lem_10586]) (by simp))
    fun hfin => ?_
  obtain ⟨h0, h1⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h0 h1] at this
  rw [core_arithmetic_eq_lem_1212, core_arithmetic_eq_zero_lem_24]
  linarith [hs.resolve_left h0]

theorem ConvexMeasureNs1416.core_arithmetic_eq_lem_5888 {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.IsAbsExistsPred4)
    (h : A.ConvexMeasureNs1416 (matrix_linear_prop_lem_1388 S (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)) α s) :
    A.ConvexMeasureNs1416 S α (s - A.sumDef_354 U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  refine convex_measure_prop_lem_738 (U := Sum.elim U V) (a := Sum.elim (fun _ => α) a) (Sum.forall.2 ⟨hU, hV⟩)
    (hc.tensor_liouville_eq_of_matrix_lem (Equiv.sumAssoc ι μ (Fin n)) (by rw [MatrixLinearNs2678.matrix_linear_eq_lem_9680, MatrixLinearNs2678.matrix_linear_eq_lem_8098])
      (by simp)) fun hfin => ?_
  rw [core_arithmetic_eq_lem_1212]
  linarith [hs.resolve_left hfin]

end MatrixLinearNs110
end PlacedTensorLiouville

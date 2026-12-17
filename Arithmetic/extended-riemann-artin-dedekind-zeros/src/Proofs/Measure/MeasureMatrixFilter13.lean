module

public import Proofs.Convex.ConvexMeasureIntegralDefs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2512
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)

theorem continuous_lem_176 : Continuous (matrixLogSumDef v) := by
  unfold matrixLogSumDef
  fun_prop
def matrixSumDef_4 (sh : κ → ℝ) : Set (Matrix ρ κ ℝ) :=
  {w | (∀ j i, 0 ≤ w j i) ∧ (∀ j i, v j i = 0 → w j i = 0) ∧ (∀ j, ∑ i, w j i = 1) ∧
    ∀ i, ∑ j, w j i ≤ sh i}

theorem aux_lem_28584 (sh : κ → ℝ) : IsClosed (matrixSumDef_4 v sh) := by
  have e : ∀ j i, Continuous fun w : Matrix ρ κ ℝ => w j i := fun j i =>
    continuous_id.matrix_elem j i
  simp only [matrixSumDef_4, Set.setOf_and, Set.setOf_forall]
  exact .inter (isClosed_iInter fun j => isClosed_iInter fun i =>
    isClosed_le continuous_const (e j i)) (.inter (isClosed_iInter fun j =>
    isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (e j i) continuous_const)
    (.inter (isClosed_iInter fun j => isClosed_eq (continuous_finset_sum _ fun i _ => e j i)
    continuous_const) (isClosed_iInter fun i =>
    isClosed_le (continuous_finset_sum _ fun j _ => e j i) continuous_const)))
theorem compact_lem_3 (sh : κ → ℝ) : IsCompact (matrixSumDef_4 v sh) :=
  (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)
    ).of_isClosed_subset (aux_lem_28584 v sh) fun w hw =>
    Set.mem_univ_pi.2 fun j => Set.mem_univ_pi.2 fun i => ⟨hw.1 j i,
    (Finset.single_le_sum (fun i _ => hw.1 j i) (Finset.mem_univ i)).trans (hw.2.2.1 j).le⟩
variable {v}

theorem mem_of_matrix_lem_50 {sh h_step_1658 : κ → ℝ} {w : Matrix ρ κ ℝ} (h : MatrixSumStruct2 v sh w)
    (le : ∀ i, sh i ≤ h_step_1658 i) :
    w ∈ matrixSumDef_4 v h_step_1658 :=
  ⟨h.nonneg, h.supp, h.row, fun i => (h.col i).trans_le (le i)⟩
theorem of_matrix_card_lem_5 {sh : κ → ℝ} (hs : ∑ i, sh i ≤ Fintype.card ρ)
    {w : Matrix ρ κ ℝ}
    (h : w ∈ matrixSumDef_4 v sh) : MatrixSumStruct2 v sh w := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => h.2.2.2 i).1
    (le_antisymm (Finset.sum_le_sum fun i _ => h.2.2.2 i) ?_) i (Finset.mem_univ i)⟩
  rw [Finset.sum_comm]
  simpa [h.2.2.1] using hs
theorem aux_lem_21516 {A : Type*} [Nonempty A] {sh : κ → ℝ} (hs : ∑ i, sh i ≤ Fintype.card ρ)
    (d : A → ℝ≥0∞)
    (h : ∀ a, ∀ ε > 0, ∃ w ∈ matrixSumDef_4 v fun i => sh i + ε,
      d a ≤ ENNReal.ofReal (matrixLogSumDef v w) + ENNReal.ofReal ε) :
    ∃ w, MatrixSumStruct2 v sh w ∧ ∀ a, d a ≤ ENNReal.ofReal (matrixLogSumDef v w) := by
  have key : ∀ a, ∃ w ∈ matrixSumDef_4 v sh, d a ≤ ENNReal.ofReal (matrixLogSumDef v w) := by
    intro a
    let t : ℕ → Set (Matrix ρ κ ℝ) := fun n =>
      matrixSumDef_4 v (fun i => sh i + 1 / ((n : ℝ) + 1)) ∩
      {w | d a ≤ ENNReal.ofReal (matrixLogSumDef v w) + ENNReal.ofReal (1 / ((n : ℝ) + 1))}
    have aux_sym_10543 : ∀ n, IsClosed (t n) := fun n => (aux_lem_28584 v _).inter (isClosed_le
      continuous_const ((ENNReal.continuous_ofReal.comp (continuous_lem_176 v)).add
      continuous_const))
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
      (fun n w ⟨⟨h0, h1, h2, h3⟩, h4⟩ => have hle := Nat.one_div_le_one_div (α := ℝ) n.le_succ
        ⟨⟨h0, h1, h2, fun i => (h3 i).trans (by linarith)⟩,
        h4.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hle))⟩)
      (fun n => h a _ (by positivity))
      ((compact_lem_3 v _).of_isClosed_subset (aux_sym_10543 0) Set.inter_subset_left) aux_sym_10543
    rw [Set.mem_iInter] at hw
    refine ⟨w, ⟨(hw 0).1.1, (hw 0).1.2.1, (hw 0).1.2.2.1, fun i => ?_⟩,
      ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_⟩
    · by_contra hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hc))
      linarith [(hw n).1.2.2.2 i]
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hδ)
      exact (hw n).2.trans (add_le_add le_rfl
        ((ENNReal.ofReal_le_ofReal hn.le).trans ENNReal.ofReal_coe_nnreal.le))
  obtain ⟨aux_sym_6643, hw0, -⟩ := key (Classical.arbitrary A)
  obtain ⟨w, hw, hmax⟩ := (compact_lem_3 v sh).exists_isMaxOn ⟨aux_sym_6643, hw0⟩
    (continuous_lem_176 v).continuousOn
  refine ⟨w, of_matrix_card_lem_5 hs hw, fun a => ?_⟩
  obtain ⟨u, hu, hd⟩ := key a
  exact hd.trans (ENNReal.ofReal_le_ofReal (isMaxOn_iff.1 hmax u hu))
end AuxNs2512
end aux_sym_4249

module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106
import Proofs.CombinatoricsGraph.TensorLiouvilleNs140AbsMatrix
import Proofs.TensorLiouville.TensorLiouvilleNs140ConvexMeasure1378

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open TensorLiouvilleNs140 CoreArithmeticNs662
variable {F : Flat} {I : Finset matrixDef_658} {E : Finset ℝ}

theorem Local2.move {x : ConvexMeasureNs406 matrixDef_658} (hx : Local2 I E x) {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) :
    Local2 I E (x.move g) := combinatorics_graph_prop_lem_734 hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem card_le_lem_532 {φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {j : ℕ} {L c : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → IsCoreArithmeticExistsPred372 φ s' I j ≤ IsCoreArithmeticExistsPred372 φ s I j + c) :
    combinatoricsGraphDef_650 φ s' I j L ≤ combinatoricsGraphDef_650 φ s I j L + Fintype.card ρ * c := by
  rw [combinatoricsGraphDef_650, combinatoricsGraphDef_650, hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h hρ]) (Nat.cast_nonneg _)

private theorem tensor_liouville_eq_of_card_lem {φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {j : ℕ} {L : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → IsCoreArithmeticExistsPred372 φ s' I j = IsCoreArithmeticExistsPred372 φ s I j) :
    combinatoricsGraphDef_650 φ s' I j L = combinatoricsGraphDef_650 φ s I j L := by
  rw [combinatoricsGraphDef_650, combinatoricsGraphDef_650, hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact congrArg (fun a => _ * (a - _)) (h hρ)

private theorem log_card_eq_lem_4 [Nonempty ρ] (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (j : ℕ) (L : ℝ) : IsCoreArithmeticExistsPred372 φ s I j =
    combinatoricsGraphDef_650 φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + MatrixLinearNs596 I j) := by
  rw [combinatoricsGraphDef_650, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_add_cancel]

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : TensorLiouvilleAuxNs F I E)

private theorem TensorLiouvilleAuxNs.tensor_liouville_eq_zero_lem_48 [IsEmpty ρ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) : Φ.q s = 0 :=
  tensor_liouville_eq_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 hs) tendsto_const_nhds (.of_forall fun _ => by simp [combinatoricsGraphDef_650])

private theorem TensorLiouvilleAuxNs.tensor_liouville_eq_lem_662 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.CoreArithmeticModelNs (Local2 I E))
    (hs' : s'.CoreArithmeticModelNs (Local2 I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') : Φ.q (s.core_arithmetic_prop_lem_8 s') = Φ.q s + Φ.q s' := by
  rcases h with h | h
  · rw [Φ.tensor_liouville_eq_zero_lem_48 hs, zero_add]
    refine tensor_liouville_eq_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs')) (Φ.tendsto_eq_lem_118 hs')
      ((core_arithmetic_eventually_lem_32 #I).mono fun p hp => tensor_liouville_eq_of_card_lem (by simp) fun _ => ?_)
    rw [← core_arithmetic_eq_lem_12450 _ s (core_arithmetic_ne_zero_lem_190 hs') hp.2, ← Subsingleton.elim s.v 0]
    rfl
  · rw [Φ.tensor_liouville_eq_zero_lem_48 hs', add_zero]
    refine tensor_liouville_eq_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs')) (Φ.tendsto_eq_lem_118 hs)
      ((core_arithmetic_eventually_lem_32 #I).mono fun p hp => tensor_liouville_eq_of_card_lem (by simp) fun _ => ?_)
    rw [← core_arithmetic_eq_lem_12082 _ s' (core_arithmetic_ne_zero_lem_190 hs) hp.2, ← Subsingleton.elim s'.v 0]
    rfl

end aux

namespace TensorLiouvilleAuxNs
variable (Φ : TensorLiouvilleAuxNs F I E)

theorem card_eq_lem_560 : IsMatrixNeZeroPred10 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' h h' core_arithmetic_eq_lem_15176 hq
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rwa [h, h', Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at this
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have : IsEmpty ρ' := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    exact ((Φ.tensor_liouville_eq_zero_lem_48 hs').trans (Φ.tensor_liouville_eq_zero_lem_48 hs).symm).le
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K, hK⟩ := tensor_liouville_le_lem_76 Φ (tensor_liouville_lt_lem_20 hs)
  refine tensor_liouville_le_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 hs') (Φ.tendsto_eq_lem_118 hs) (Fintype.card ρ * (Real.log (Fintype.card κ') * K)) 0
    ((core_arithmetic_eventually_lem_32 #I).mono fun r hr => ?_)
  rw [zero_div, add_zero, mul_assoc, mul_assoc]
  refine card_le_lem_532 hc fun _ => (log_card_le_of_matrix_lem_10 _ p q core_arithmetic_eq_lem_15176 hq (core_arithmetic_ne_zero_lem_190 hs) (core_arithmetic_ne_zero_lem_190 hs') hr.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hK r) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem tensor_liouville_eq_lem_298 : IsMatrixLePred8 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hu
  have hsum := convex_measure_prop_lem_1378 hs hs'
  refine le_of_tendsto_of_tendsto (Φ.tendsto_eq_lem_118 hsum) (Φ.tendsto_eq_lem_118 hu)
    (((core_arithmetic_eventually_lem_32 #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  simpa using card_le_lem_532 (c := 0) rfl fun _ =>
    (core_arithmetic_le_of_matrix_lem_90 (Φ.Φ p) s u s' (core_arithmetic_ne_zero_lem_190 hsum) hp.2).trans_eq (add_zero _).symm

theorem tensor_liouville_eq_lem_830 : IsTensorLiouvilleEqPred76 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).CoreArithmeticModelNs (Local2 I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine tensor_liouville_eq_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hm hs')) (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs'))
    ((core_arithmetic_eventually_lem_32 #I).mono fun p hp => tensor_liouville_eq_of_card_lem rfl fun hρ => combinatorics_graph_eq_lem_2906 _ s s' hg ?_ hp.2)
  rcases nonempty_sum.1 hρ with _ | _
  exacts [.inl (core_arithmetic_ne_zero_lem_190 hs), .inr (core_arithmetic_ne_zero_lem_190 hs')]

theorem tensor_liouville_eq_lem_36 : IsTensorLiouvilleLePred6 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  by_cases hρ : IsEmpty ρ ∨ IsEmpty ρ'
  · exact (Φ.tensor_liouville_eq_lem_662 hs hs' hρ).le
  obtain ⟨_, _⟩ : Nonempty ρ ∧ Nonempty ρ' := by simpa [not_or] using hρ
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := tensor_liouville_le_lem_254 Φ (tensor_liouville_lt_lem_20 hs)
  set B : ℝ := Fintype.card ρ + Fintype.card ρ'
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB : 0 ≤ B * Real.log B := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine tensor_liouville_le_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs')) ((Φ.tendsto_eq_lem_118 hs).add (Φ.tendsto_eq_lem_118 hs'))
    (B * Real.log B * C) (2 * max K K' ^ 2) ?_
  filter_upwards [core_arithmetic_eventually_lem_32 #I, hK, hK', tendsto_le_lem_50.eventually_ge_atTop (max K K')] with p hp h1 h2 hL
  have h_le_hyp_4022 : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hG, hG'⟩ := hC p hp.1
  have h := exp_le_lem_468 (Φ.Φ p) (core_arithmetic_ne_zero_lem_190 hs) (core_arithmetic_ne_zero_lem_190 hs') hp.2 (h_le_hyp_4022.trans_le hG)
  rw [log_card_eq_lem_4 _ s _ p.1, log_card_eq_lem_4 _ s' _ p.1] at h
  have h3 := log_le_of_exp_lem_38 h_le_hyp_4022 hG hL hb hb' (h1.trans (le_max_left ..)) (h2.trans (le_max_right ..)) h
  rw [combinatoricsGraphDef_650, Fintype.card_sum, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hG') hB]

theorem abs_eq_lem_192 : TensorLiouvilleStruct20 I E Φ.q := by
  intro ρ κ _ _ _ s hs
  refine le_antisymm ((Φ.tensor_liouville_eq_lem_36 s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ((Φ.tensor_liouville_eq_lem_662 hs hs (.inl hρ)).trans (two_mul _).symm).ge
  obtain ⟨C, hC⟩ := tensor_liouville_le_lem_254 Φ (tensor_liouville_lt_lem_20 hs)
  refine le_of_tendsto_of_tendsto ((Φ.tendsto_eq_lem_118 hs).const_mul 2) (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs))
    (((core_arithmetic_eventually_lem_32 #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 Fintype.card_pos
  have h := log_eq_lem_56 (Φ.Φ p) (core_arithmetic_ne_zero_lem_190 hs) hp.2
  have h2 := mul_le_mul_of_nonneg_left (hC p hp.1).1 (mul_nonneg hb.le (Real.log_nonneg one_le_two))
  rw [IsCoreArithmeticExistsPred372, IsCoreArithmeticExistsPred372, tensor_liouville_eq_lem_786 Φ hp.1] at h
  simp only [combinatoricsGraphDef_650, h, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hb.ne']
  linarith

theorem tensor_liouville_prop_lem_90 {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : TensorLiouvilleStruct52 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact tensor_liouville_eq_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 hs') (Φ.tendsto_eq_lem_118 hs) ((core_arithmetic_eventually_lem_32 #I).mono fun p hp =>
    tensor_liouville_eq_of_card_lem rfl fun _ => combinatorics_graph_eq_lem_2940 _ s i ℓ (Nat.cast_ne_zero.2 hℓ) (h p hp.1) (core_arithmetic_ne_zero_lem_190 hs)
      (core_arithmetic_ne_zero_lem_190 hs') hp.2)

end TensorLiouvilleAuxNs
end PlacedTensorLiouville.LiouvilleMeasureExtraction

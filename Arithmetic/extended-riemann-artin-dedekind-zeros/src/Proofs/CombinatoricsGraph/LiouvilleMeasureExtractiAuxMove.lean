module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106Part2
import Proofs.CombinatoricsGraph.TensorLiouvilleNs140AbsMatrixPart2
import Proofs.TensorLiouville.TensorLiouvilleNs140ConvexMeasure1378Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open TensorLiouvilleNs140 CoreArithmeticNs662
variable {F : Flat} {I : Finset matrixDef_658} {E : Finset ℝ}

theorem Local2.move {x : ConvexMeasureNs406 matrixDef_658} (hx : Local2 I E x) {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)}
    (hg : Renaming g I) :
    Local2 I E (x.move g) :=
  combinatorics_graph_prop_lem_734 hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem card_le_lem_532 {φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {j : ℕ}
    {L c : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → IsCoreArithmeticExistsPred372 φ s' I j ≤ IsCoreArithmeticExistsPred372 φ s I j + c) :
    combinatoricsGraphDef_650 φ s' I j L ≤ combinatoricsGraphDef_650 φ s I j L + Fintype.card ρ * c := by
  unfold combinatoricsGraphDef_650
  rw [hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · have := h hρ
    dsimp only [IsCoreArithmeticExistsPred372] at this
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private theorem tensor_liouville_eq_of_card_lem {φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {j : ℕ}
    {L : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → IsCoreArithmeticExistsPred372 φ s' I j = IsCoreArithmeticExistsPred372 φ s I j) :
    combinatoricsGraphDef_650 φ s' I j L = combinatoricsGraphDef_650 φ s I j L := by
  unfold combinatoricsGraphDef_650
  rw [hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · congr 2
    exact h hρ

private theorem log_card_eq_lem_4 [Nonempty ρ] (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (j : ℕ) (L : ℝ) :
    IsCoreArithmeticExistsPred372 φ s I j =
    combinatoricsGraphDef_650 φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + MatrixLinearNs596 I j) := by
  rw [combinatoricsGraphDef_650, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  ring

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : TensorLiouvilleAuxNs F I E)

private theorem TensorLiouvilleAuxNs.tensor_liouville_eq_zero_lem_48 [IsEmpty ρ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) :
    Φ.q s = 0 :=
  tensor_liouville_eq_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 hs) tendsto_const_nhds (.of_forall fun _ => by simp [combinatoricsGraphDef_650])

private theorem TensorLiouvilleAuxNs.tensor_liouville_eq_lem_662 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'}
    (hs : s.CoreArithmeticModelNs (Local2 I E)) (hs' : s'.CoreArithmeticModelNs (Local2 I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') :
    Φ.q (s.core_arithmetic_prop_lem_8 s') = Φ.q s + Φ.q s' := by
  have hss := convex_measure_prop_lem_1378 hs hs'
  rcases h with hρ | hρ
  · have core_arithmetic_eq_lem_15176 : s.v = 0 := Subsingleton.elim _ _
    rw [Φ.tensor_liouville_eq_zero_lem_48 hs, zero_add]
    refine tensor_liouville_eq_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 hss) (Φ.tendsto_eq_lem_118 hs') ?_
    filter_upwards [core_arithmetic_eventually_lem_32 #I] with p hp
    refine tensor_liouville_eq_of_card_lem (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← core_arithmetic_eq_lem_12450 _ s (core_arithmetic_ne_zero_lem_190 hs') hp.2, ← core_arithmetic_eq_lem_15176]
    rfl
  · have core_arithmetic_eq_lem_15176 : s'.v = 0 := Subsingleton.elim _ _
    rw [Φ.tensor_liouville_eq_zero_lem_48 hs', add_zero]
    refine tensor_liouville_eq_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 hss) (Φ.tendsto_eq_lem_118 hs) ?_
    filter_upwards [core_arithmetic_eventually_lem_32 #I] with p hp
    refine tensor_liouville_eq_of_card_lem (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← core_arithmetic_eq_lem_12082 _ s' (core_arithmetic_ne_zero_lem_190 hs) hp.2, ← core_arithmetic_eq_lem_15176]
    rfl

end aux

namespace TensorLiouvilleAuxNs
variable (Φ : TensorLiouvilleAuxNs F I E)

theorem card_eq_lem_560 : IsMatrixNeZeroPred10 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' hpp hpp' core_arithmetic_eq_lem_15176 hq
  beta_reduce
  have hc := Matrix.square_of_invertible p p' hpp hpp'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    rw [Φ.tensor_liouville_eq_zero_lem_48 hs', Φ.tensor_liouville_eq_zero_lem_48 hs]
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K₀, hK₀⟩ := tensor_liouville_le_lem_76 Φ (tensor_liouville_lt_lem_20 hs)
  refine tensor_liouville_le_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 hs') (Φ.tendsto_eq_lem_118 hs)
    (Fintype.card ρ * (Real.log (Fintype.card κ') * K₀)) 0 ?_
  filter_upwards [core_arithmetic_eventually_lem_32 #I] with n hp
  have := card_le_lem_532 (L := n.1) hc fun _ =>
    log_card_le_of_matrix_lem_10 (Φ.Φ n) p q core_arithmetic_eq_lem_15176 hq (core_arithmetic_ne_zero_lem_190 hs) (core_arithmetic_ne_zero_lem_190 hs') hp.2
  rw [zero_div, add_zero]
  nlinarith [hK₀ n,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem tensor_liouville_eq_lem_298 : IsMatrixLePred8 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hb
  refine tensor_liouville_le_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs')) (Φ.tendsto_eq_lem_118 hb) 0 0 ?_
  filter_upwards [core_arithmetic_eventually_lem_32 #I] with p hp
  have := card_le_lem_532 (c := 0) (L := p.1) rfl fun _ =>
    (core_arithmetic_le_of_matrix_lem_90 (Φ.Φ p) s u s' (core_arithmetic_ne_zero_lem_190 (convex_measure_prop_lem_1378 hs hs')) hp.2).trans_eq (add_zero _).symm
  rw [zero_div]
  linarith

theorem tensor_liouville_eq_lem_830 : IsTensorLiouvilleEqPred76 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).CoreArithmeticModelNs (Local2 I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine tensor_liouville_eq_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hm hs')) (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs')) ?_
  filter_upwards [core_arithmetic_eventually_lem_32 #I] with p hp
  refine tensor_liouville_eq_of_card_lem rfl fun hn => combinatorics_graph_eq_lem_2906 _ s s' hg ?_ hp.2
  rcases nonempty_sum.1 hn with h | h
  exacts [.inl (core_arithmetic_ne_zero_lem_190 hs), .inr (core_arithmetic_ne_zero_lem_190 hs')]

theorem tensor_liouville_eq_lem_36 : IsTensorLiouvilleLePred6 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact (Φ.tensor_liouville_eq_lem_662 hs hs' (.inl hρ)).le
  rcases isEmpty_or_nonempty ρ' with h_le_hyp_10960 | h_le_hyp_10960
  · exact (Φ.tensor_liouville_eq_lem_662 hs hs' (.inr h_le_hyp_10960)).le
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := tensor_liouville_le_lem_254 Φ (tensor_liouville_lt_lem_20 hs)
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB := Real.mul_log_nonneg (show (1 : ℝ) ≤ Fintype.card ρ + Fintype.card ρ' by linarith)
  refine tensor_liouville_le_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs'))
    ((Φ.tendsto_eq_lem_118 hs).add (Φ.tendsto_eq_lem_118 hs'))
    (((Fintype.card ρ : ℝ) + Fintype.card ρ') *
      Real.log ((Fintype.card ρ : ℝ) + Fintype.card ρ') * C) (2 * max K K' ^ 2) ?_
  filter_upwards [core_arithmetic_eventually_lem_32 #I, hK, hK', tendsto_le_lem_50.eventually_ge_atTop (max K K')]
    with p hp ht ht' hM
  have hL : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨h_eq_hyp_4060, val_fld_656⟩ := hC p hp.1
  have matrix_linear_eq_lem_5150 :=
    exp_le_lem_468 (Φ.Φ p) (core_arithmetic_ne_zero_lem_190 hs) (core_arithmetic_ne_zero_lem_190 hs') hp.2 (hL.trans_le h_eq_hyp_4060)
  rw [log_card_eq_lem_4 _ s _ p.1, log_card_eq_lem_4 _ s' _ p.1] at matrix_linear_eq_lem_5150
  have key := log_le_of_exp_lem_38 hL h_eq_hyp_4060 hM hb hb' (ht.trans (le_max_left _ _))
    (ht'.trans (le_max_right _ _)) matrix_linear_eq_lem_5150
  dsimp only [IsCoreArithmeticExistsPred372] at key
  rw [combinatoricsGraphDef_650, Fintype.card_sum, Nat.cast_add]
  linarith [mul_nonneg hB (sub_nonneg.2 val_fld_656)]

theorem abs_eq_lem_192 : TensorLiouvilleStruct20 I E Φ.q := by
  intro ρ κ _ _ _ s hs
  beta_reduce
  refine le_antisymm ((Φ.tensor_liouville_eq_lem_36 s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Φ.tensor_liouville_eq_lem_662 hs hs (.inl hρ), two_mul]
  obtain ⟨C, hC⟩ := tensor_liouville_le_lem_254 Φ (tensor_liouville_lt_lem_20 hs)
  refine tensor_liouville_le_of_tendsto_lem_4 ((Φ.tendsto_eq_lem_118 hs).const_mul 2) (Φ.tendsto_eq_lem_118 (convex_measure_prop_lem_1378 hs hs)) 0 0 ?_
  filter_upwards [core_arithmetic_eventually_lem_32 #I] with p hp
  have hd := log_eq_lem_56 (Φ.Φ p) (core_arithmetic_ne_zero_lem_190 hs) hp.2
  rw [tensor_liouville_eq_lem_786 Φ hp.1] at hd
  dsimp only [IsCoreArithmeticExistsPred372] at hd
  rw [combinatoricsGraphDef_650, combinatoricsGraphDef_650, Fintype.card_sum, hd, zero_div, zero_mul, add_zero, add_zero, Nat.cast_add,
    ← two_mul, Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  nlinarith [(hC p hp.1).1,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_nonneg one_le_two)]

theorem tensor_liouville_prop_lem_90 {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ),
      T ≠ 0 → (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : TensorLiouvilleStruct52 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  refine tensor_liouville_eq_of_tendsto_lem_4 (Φ.tendsto_eq_lem_118 hs') (Φ.tendsto_eq_lem_118 hs) ?_
  filter_upwards [core_arithmetic_eventually_lem_32 #I] with p hp
  refine tensor_liouville_eq_of_card_lem rfl fun _ => combinatorics_graph_eq_lem_2940 _ s i ℓ (by exact_mod_cast hℓ) (fun T hT => ?_)
    (core_arithmetic_ne_zero_lem_190 hs) (core_arithmetic_ne_zero_lem_190 hs') hp.2
  rw [Int.cast_natCast]
  exact h p hp.1 T hT

end TensorLiouvilleAuxNs
end PlacedTensorLiouville.LiouvilleMeasureExtraction

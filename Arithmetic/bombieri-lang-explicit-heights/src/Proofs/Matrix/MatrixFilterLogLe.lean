module

public import Proofs.Matrix.MatrixTendstoEventually2
import Proofs.Matrix.MatrixLogFinsetEq
import Proofs.Topology.TendstoEventuallyNhds4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs4474 AuxNs1256
variable {F : Flat} {I : Finset auxDef_9505} {E : Finset ℝ}

theorem aux_sym_141.move {x : aux_sym_1917 auxDef_9505} (hx : aux_sym_141 I E x) {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) :
    aux_sym_141 I E (x.move g) := aux_lem_15804 hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem card_le_lem_192 {φ : AuxNs2581 (finsetDef_450 E)} {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} {j : ℕ} {L c : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → finsetDef_315 φ s' I j ≤ finsetDef_315 φ s I j + c) :
    logFinsetCardDef_15 φ s' I j L ≤ logFinsetCardDef_15 φ s I j L + Fintype.card ρ * c := by
  rw [logFinsetCardDef_15, logFinsetCardDef_15, hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h hρ]) (Nat.cast_nonneg _)

private theorem eq_of_card_lem_3 {φ : AuxNs2581 (finsetDef_450 E)} {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} {j : ℕ} {L : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → finsetDef_315 φ s' I j = finsetDef_315 φ s I j) :
    logFinsetCardDef_15 φ s' I j L = logFinsetCardDef_15 φ s I j L := by
  rw [logFinsetCardDef_15, logFinsetCardDef_15, hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact congrArg (fun a => _ * (a - _)) (h hρ)

private theorem log_card_lem_3 [Nonempty ρ] (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (j : ℕ) (L : ℝ) : finsetDef_315 φ s I j =
    logFinsetCardDef_15 φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + aux_sym_2064 I j) := by
  rw [logFinsetCardDef_15, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_add_cancel]

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : AuxNs6462 F I E)

private theorem AuxNs6462.aux_eq_zero_lem_1216 [IsEmpty ρ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) : Φ.q s = 0 :=
  eq_of_tendsto_eventually_lem_3 (Φ.tendsto_nhds_of_finset_lem_2 hs) tendsto_const_nhds (.of_forall fun _ => by simp [logFinsetCardDef_15])

private theorem AuxNs6462.aux_eq_lem_11251 {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.AuxNs91 (aux_sym_141 I E))
    (hs' : s'.AuxNs91 (aux_sym_141 I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') : Φ.q (s.aux_sym_39 s') = Φ.q s + Φ.q s' := by
  rcases h with h | h
  · rw [Φ.aux_eq_zero_lem_1216 hs, zero_add]
    refine eq_of_tendsto_eventually_lem_3 (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs')) (Φ.tendsto_nhds_of_finset_lem_2 hs')
      ((eventually_le_lem_15 #I).mono fun p hp => eq_of_card_lem_3 (by simp) fun _ => ?_)
    rw [← aux_eq_lem_8044 _ s (aux_ne_zero_lem_257 hs') hp.2, ← Subsingleton.elim s.v 0]
    rfl
  · rw [Φ.aux_eq_zero_lem_1216 hs', add_zero]
    refine eq_of_tendsto_eventually_lem_3 (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs')) (Φ.tendsto_nhds_of_finset_lem_2 hs)
      ((eventually_le_lem_15 #I).mono fun p hp => eq_of_card_lem_3 (by simp) fun _ => ?_)
    rw [← aux_eq_lem_7768 _ s' (aux_ne_zero_lem_257 hs) hp.2, ← Subsingleton.elim s'.v 0]
    rfl

end aux

namespace AuxNs6462
variable (Φ : AuxNs6462 F I E)

theorem aux_lem_27985 : matrixDef_257 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' h h' aux_sym_6589 hq
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rwa [h, h', Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at this
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have : IsEmpty ρ' := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    exact ((Φ.aux_eq_zero_lem_1216 hs').trans (Φ.aux_eq_zero_lem_1216 hs).symm).le
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K, hK⟩ := aux_le_lem_2589 Φ (aux_lt_lem_681 hs)
  refine le_of_tendsto_eventually_lem_10 (Φ.tendsto_nhds_of_finset_lem_2 hs') (Φ.tendsto_nhds_of_finset_lem_2 hs) (Fintype.card ρ * (Real.log (Fintype.card κ') * K)) 0
    ((eventually_le_lem_15 #I).mono fun r hr => ?_)
  rw [zero_div, add_zero, mul_assoc, mul_assoc]
  refine card_le_lem_192 hc fun _ => (log_card_le_of_matrix_lem_5 _ p q aux_sym_6589 hq (aux_ne_zero_lem_257 hs) (aux_ne_zero_lem_257 hs') hr.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hK r) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem aux_lem_10726 : matrixDef_71 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hu
  have hsum := aux_lem_26103 hs hs'
  refine le_of_tendsto_of_tendsto (Φ.tendsto_nhds_of_finset_lem_2 hsum) (Φ.tendsto_nhds_of_finset_lem_2 hu)
    (((eventually_le_lem_15 #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  simpa using card_le_lem_192 (c := 0) rfl fun _ =>
    (le_of_matrix_lem_179 (Φ.Φ p) s u s' (aux_ne_zero_lem_257 hsum) hp.2).trans_eq (add_zero _).symm

theorem aux_lem_28255 : auxDef_13628 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.auxDef_11642 (aux_sym_1917.move g)).AuxNs91 (aux_sym_141 I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine eq_of_tendsto_eventually_lem_3 (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hm hs')) (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs'))
    ((eventually_le_lem_15 #I).mono fun p hp => eq_of_card_lem_3 rfl fun hρ => aux_eq_lem_7807 _ s s' hg ?_ hp.2)
  rcases nonempty_sum.1 hρ with _ | _
  exacts [.inl (aux_ne_zero_lem_257 hs), .inr (aux_ne_zero_lem_257 hs')]

theorem aux_lem_975 : auxDef_11615 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  by_cases hρ : IsEmpty ρ ∨ IsEmpty ρ'
  · exact (Φ.aux_eq_lem_11251 hs hs' hρ).le
  obtain ⟨_, _⟩ : Nonempty ρ ∧ Nonempty ρ' := by simpa [not_or] using hρ
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := aux_le_lem_9700 Φ (aux_lt_lem_681 hs)
  set B : ℝ := Fintype.card ρ + Fintype.card ρ'
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB : 0 ≤ B * Real.log B := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine le_of_tendsto_eventually_lem_10 (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs')) ((Φ.tendsto_nhds_of_finset_lem_2 hs).add (Φ.tendsto_nhds_of_finset_lem_2 hs'))
    (B * Real.log B * C) (2 * max K K' ^ 2) ?_
  filter_upwards [eventually_le_lem_15 #I, hK, hK', tendsto_filter_lem_12.eventually_ge_atTop (max K K')] with p hp h1 h2 hL
  have h_step_14704 : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hG, hG'⟩ := hC p hp.1
  have h := exp_le_lem_243 (Φ.Φ p) (aux_ne_zero_lem_257 hs) (aux_ne_zero_lem_257 hs') hp.2 (h_step_14704.trans_le hG)
  rw [log_card_lem_3 _ s _ p.1, log_card_lem_3 _ s' _ p.1] at h
  have h3 := log_le_of_exp_lem_24 h_step_14704 hG hL hb hb' (h1.trans (le_max_left ..)) (h2.trans (le_max_right ..)) h
  rw [logFinsetCardDef_15, Fintype.card_sum, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hG') hB]

theorem aux_lem_3918 : auxDef_4622 I E Φ.q := by
  intro ρ κ _ _ _ s hs
  refine le_antisymm ((Φ.aux_lem_975 s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ((Φ.aux_eq_lem_11251 hs hs (.inl hρ)).trans (two_mul _).symm).ge
  obtain ⟨C, hC⟩ := aux_le_lem_9700 Φ (aux_lt_lem_681 hs)
  refine le_of_tendsto_of_tendsto ((Φ.tendsto_nhds_of_finset_lem_2 hs).const_mul 2) (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs))
    (((eventually_le_lem_15 #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 Fintype.card_pos
  have h := log_eq_lem_31 (Φ.Φ p) (aux_ne_zero_lem_257 hs) hp.2
  have h2 := mul_le_mul_of_nonneg_left (hC p hp.1).1 (mul_nonneg hb.le (Real.log_nonneg one_le_two))
  rw [finsetDef_315, finsetDef_315, aux_eq_lem_13317 Φ hp.1] at h
  simp only [logFinsetCardDef_15, h, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hb.ne']
  linarith

theorem aux_lem_10318 {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : auxDef_13423 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact eq_of_tendsto_eventually_lem_3 (Φ.tendsto_nhds_of_finset_lem_2 hs') (Φ.tendsto_nhds_of_finset_lem_2 hs) ((eventually_le_lem_15 #I).mono fun p hp =>
    eq_of_card_lem_3 rfl fun _ => aux_eq_lem_7909 _ s i ℓ (Nat.cast_ne_zero.2 hℓ) (h p hp.1) (aux_ne_zero_lem_257 hs)
      (aux_ne_zero_lem_257 hs') hp.2)

end AuxNs6462
end aux_sym_4249.AuxNs65

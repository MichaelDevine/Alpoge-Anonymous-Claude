module

public import Proofs.Matrix.MatrixTendstoEventually11
import Proofs.Matrix.MatrixLogFinsetEq4
import Proofs.Topology.TendstoEventuallyNhds16

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs4474 AuxNs1256
variable {F : Flat} {I : Finset auxDef_9505} {E : Finset ℝ}

theorem aux_sym_141.move {x : aux_sym_1917 auxDef_9505} (hx : aux_sym_141 I E x) {g : Equiv.Perm (auxDef_77 auxDef_9505)}
    (hg : Renaming g I) :
    aux_sym_141 I E (x.move g) :=
  aux_lem_15804 hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem card_le_lem_192 {φ : AuxNs2581 (finsetDef_450 E)} {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} {j : ℕ}
    {L c : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → finsetDef_315 φ s' I j ≤ finsetDef_315 φ s I j + c) :
    logFinsetCardDef_15 φ s' I j L ≤ logFinsetCardDef_15 φ s I j L + Fintype.card ρ * c := by
  unfold logFinsetCardDef_15
  rw [hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · have := h hρ
    dsimp only [finsetDef_315] at this
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private theorem eq_of_card_lem_3 {φ : AuxNs2581 (finsetDef_450 E)} {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} {j : ℕ}
    {L : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → finsetDef_315 φ s' I j = finsetDef_315 φ s I j) :
    logFinsetCardDef_15 φ s' I j L = logFinsetCardDef_15 φ s I j L := by
  unfold logFinsetCardDef_15
  rw [hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · congr 2
    exact h hρ

private theorem log_card_lem_3 [Nonempty ρ] (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (j : ℕ) (L : ℝ) :
    finsetDef_315 φ s I j =
    logFinsetCardDef_15 φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + aux_sym_2064 I j) := by
  rw [logFinsetCardDef_15, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  ring

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : AuxNs6462 F I E)

private theorem AuxNs6462.aux_eq_zero_lem_1216 [IsEmpty ρ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) :
    Φ.q s = 0 :=
  eq_of_tendsto_eventually_lem_3 (Φ.tendsto_nhds_of_finset_lem_2 hs) tendsto_const_nhds (.of_forall fun _ => by simp [logFinsetCardDef_15])

private theorem AuxNs6462.aux_eq_lem_11251 {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'}
    (hs : s.AuxNs91 (aux_sym_141 I E)) (hs' : s'.AuxNs91 (aux_sym_141 I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') :
    Φ.q (s.aux_sym_39 s') = Φ.q s + Φ.q s' := by
  have hss := aux_lem_26103 hs hs'
  rcases h with hρ | hρ
  · have aux_sym_6589 : s.v = 0 := Subsingleton.elim _ _
    rw [Φ.aux_eq_zero_lem_1216 hs, zero_add]
    refine eq_of_tendsto_eventually_lem_3 (Φ.tendsto_nhds_of_finset_lem_2 hss) (Φ.tendsto_nhds_of_finset_lem_2 hs') ?_
    filter_upwards [eventually_le_lem_15 #I] with p hp
    refine eq_of_card_lem_3 (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← aux_eq_lem_8044 _ s (aux_ne_zero_lem_257 hs') hp.2, ← aux_sym_6589]
    rfl
  · have aux_sym_6589 : s'.v = 0 := Subsingleton.elim _ _
    rw [Φ.aux_eq_zero_lem_1216 hs', add_zero]
    refine eq_of_tendsto_eventually_lem_3 (Φ.tendsto_nhds_of_finset_lem_2 hss) (Φ.tendsto_nhds_of_finset_lem_2 hs) ?_
    filter_upwards [eventually_le_lem_15 #I] with p hp
    refine eq_of_card_lem_3 (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← aux_eq_lem_7768 _ s' (aux_ne_zero_lem_257 hs) hp.2, ← aux_sym_6589]
    rfl

end aux

namespace AuxNs6462
variable (Φ : AuxNs6462 F I E)

theorem aux_lem_27985 : matrixDef_257 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' hpp hpp' aux_sym_6589 hq
  beta_reduce
  have hc := Matrix.square_of_invertible p p' hpp hpp'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    rw [Φ.aux_eq_zero_lem_1216 hs', Φ.aux_eq_zero_lem_1216 hs]
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K₀, hK₀⟩ := aux_le_lem_2589 Φ (aux_lt_lem_681 hs)
  refine le_of_tendsto_eventually_lem_10 (Φ.tendsto_nhds_of_finset_lem_2 hs') (Φ.tendsto_nhds_of_finset_lem_2 hs)
    (Fintype.card ρ * (Real.log (Fintype.card κ') * K₀)) 0 ?_
  filter_upwards [eventually_le_lem_15 #I] with n hp
  have := card_le_lem_192 (L := n.1) hc fun _ =>
    log_card_le_of_matrix_lem_5 (Φ.Φ n) p q aux_sym_6589 hq (aux_ne_zero_lem_257 hs) (aux_ne_zero_lem_257 hs') hp.2
  rw [zero_div, add_zero]
  nlinarith [hK₀ n,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem aux_lem_10726 : matrixDef_71 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hb
  refine le_of_tendsto_eventually_lem_10 (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs')) (Φ.tendsto_nhds_of_finset_lem_2 hb) 0 0 ?_
  filter_upwards [eventually_le_lem_15 #I] with p hp
  have := card_le_lem_192 (c := 0) (L := p.1) rfl fun _ =>
    (le_of_matrix_lem_179 (Φ.Φ p) s u s' (aux_ne_zero_lem_257 (aux_lem_26103 hs hs')) hp.2).trans_eq (add_zero _).symm
  rw [zero_div]
  linarith

theorem aux_lem_28255 : auxDef_13628 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.auxDef_11642 (aux_sym_1917.move g)).AuxNs91 (aux_sym_141 I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine eq_of_tendsto_eventually_lem_3 (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hm hs')) (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs')) ?_
  filter_upwards [eventually_le_lem_15 #I] with p hp
  refine eq_of_card_lem_3 rfl fun hn => aux_eq_lem_7807 _ s s' hg ?_ hp.2
  rcases nonempty_sum.1 hn with h | h
  exacts [.inl (aux_ne_zero_lem_257 hs), .inr (aux_ne_zero_lem_257 hs')]

theorem aux_lem_975 : auxDef_11615 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact (Φ.aux_eq_lem_11251 hs hs' (.inl hρ)).le
  rcases isEmpty_or_nonempty ρ' with h_step_39170 | h_step_39170
  · exact (Φ.aux_eq_lem_11251 hs hs' (.inr h_step_39170)).le
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := aux_le_lem_9700 Φ (aux_lt_lem_681 hs)
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB := Real.mul_log_nonneg (show (1 : ℝ) ≤ Fintype.card ρ + Fintype.card ρ' by linarith)
  refine le_of_tendsto_eventually_lem_10 (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs'))
    ((Φ.tendsto_nhds_of_finset_lem_2 hs).add (Φ.tendsto_nhds_of_finset_lem_2 hs'))
    (((Fintype.card ρ : ℝ) + Fintype.card ρ') *
      Real.log ((Fintype.card ρ : ℝ) + Fintype.card ρ') * C) (2 * max K K' ^ 2) ?_
  filter_upwards [eventually_le_lem_15 #I, hK, hK', tendsto_filter_lem_12.eventually_ge_atTop (max K K')]
    with p hp ht ht' hM
  have hL : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨h_step_22934, aux_sym_1388⟩ := hC p hp.1
  have aux_sym_4200 :=
    exp_le_lem_243 (Φ.Φ p) (aux_ne_zero_lem_257 hs) (aux_ne_zero_lem_257 hs') hp.2 (hL.trans_le h_step_22934)
  rw [log_card_lem_3 _ s _ p.1, log_card_lem_3 _ s' _ p.1] at aux_sym_4200
  have key := log_le_of_exp_lem_24 hL h_step_22934 hM hb hb' (ht.trans (le_max_left _ _))
    (ht'.trans (le_max_right _ _)) aux_sym_4200
  dsimp only [finsetDef_315] at key
  rw [logFinsetCardDef_15, Fintype.card_sum, Nat.cast_add]
  linarith [mul_nonneg hB (sub_nonneg.2 aux_sym_1388)]

theorem aux_lem_3918 : auxDef_4622 I E Φ.q := by
  intro ρ κ _ _ _ s hs
  beta_reduce
  refine le_antisymm ((Φ.aux_lem_975 s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Φ.aux_eq_lem_11251 hs hs (.inl hρ), two_mul]
  obtain ⟨C, hC⟩ := aux_le_lem_9700 Φ (aux_lt_lem_681 hs)
  refine le_of_tendsto_eventually_lem_10 ((Φ.tendsto_nhds_of_finset_lem_2 hs).const_mul 2) (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs)) 0 0 ?_
  filter_upwards [eventually_le_lem_15 #I] with p hp
  have hd := log_eq_lem_31 (Φ.Φ p) (aux_ne_zero_lem_257 hs) hp.2
  rw [aux_eq_lem_13317 Φ hp.1] at hd
  dsimp only [finsetDef_315] at hd
  rw [logFinsetCardDef_15, logFinsetCardDef_15, Fintype.card_sum, hd, zero_div, zero_mul, add_zero, add_zero, Nat.cast_add,
    ← two_mul, Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  nlinarith [(hC p hp.1).1,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_nonneg one_le_two)]

theorem aux_lem_10318 {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ),
      T ≠ 0 → (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : auxDef_13423 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  refine eq_of_tendsto_eventually_lem_3 (Φ.tendsto_nhds_of_finset_lem_2 hs') (Φ.tendsto_nhds_of_finset_lem_2 hs) ?_
  filter_upwards [eventually_le_lem_15 #I] with p hp
  refine eq_of_card_lem_3 rfl fun _ => aux_eq_lem_7909 _ s i ℓ (by exact_mod_cast hℓ) (fun T hT => ?_)
    (aux_ne_zero_lem_257 hs) (aux_ne_zero_lem_257 hs') hp.2
  rw [Int.cast_natCast]
  exact h p hp.1 T hT

end AuxNs6462
end aux_sym_4249.AuxNs65

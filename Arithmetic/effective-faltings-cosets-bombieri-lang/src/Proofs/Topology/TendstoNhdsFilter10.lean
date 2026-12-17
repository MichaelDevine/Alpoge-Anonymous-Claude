module

public import Proofs.Matrix.MatrixTendstoEventually2
public import Proofs.Topology.FilterLogFinsetInjective
import Proofs.Matrix.MatrixTendstoEventuallyInjective

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {F : Flat} {I : Finset auxDef_9505} {E : Finset ℝ}

section context
open AuxNs1256
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem aux_lem_26103 {Q : aux_sym_1917 auxDef_9505 → Prop} {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.AuxNs91 Q)
    (hs' : s'.AuxNs91 Q) : (s.aux_sym_39 s').AuxNs91 Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩

private theorem aux_lem_5263 (hE : ∀ a ∈ E, 0 < a) : aux_sym_141 I E aux_sym_1917.aux_sym_256 :=
  ⟨⟨⟨∅, AuxNs2836.aux_lem_14245⟩, fun t ht => by rw [AuxNs2836.aux_sym_24, ite_eq_left ht]⟩,
    AuxNs2836.aux_lem_14577 AuxNs2836.aux_lem_14245 (empty_subset _), hE, fun s t hs hst _ => by
      rw [AuxNs2836.aux_sym_24, AuxNs2836.aux_sym_24, ite_eq_right hs.not_ge, ite_eq_right (hs.trans_le hst).not_ge]⟩

private theorem aux_eq_lem_6917 (x : aux_sym_1917 auxDef_9505) : x.add aux_sym_1917.aux_sym_256 = x := funext fun t => by
  rw [aux_sym_1917.add, AuxNs2836.aux_sym_24]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]

private theorem AuxNs6462.aux_lem_6953 (Φ : AuxNs6462 F I E) (p : ℕ × ℕ) : AuxNs4902 (Φ.Φ p) p.2 p.1 := fun S hS =>
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  (Φ.aux_sym_3134 p S).trans (F.aux_eq_lem_6618 _)

private theorem AuxNs6462.tendsto_nhds_of_finset_lem_3 {I₁ I₂ : Finset auxDef_9505} (hd : Disjoint I₁ I₂) (Φ : AuxNs6462 F (I₁ ∪ I₂) E)
    {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.AuxNs91 (aux_sym_141 (I₁ ∪ I₂) E)) (hs' : s'.AuxNs91 (aux_sym_141 (I₁ ∪ I₂) E))
    (h : s.aux_sym_7508 I₁) {x' x'' : aux_sym_1917 auxDef_9505} (hx' : aux_sym_141 (I₁ ∪ I₂) E x') (h' : x'.AuxNs6217 I₂)
    (hx'' : aux_sym_141 (I₁ ∪ I₂) E x'') (h'' : x''.AuxNs6217 I₂) :
    Tendsto (fun p : ℕ × ℕ => logFinsetCardDef_15 (Φ.Φ p) ((s.auxDef_11642 fun x => x.add x').aux_sym_39 s') (I₁ ∪ I₂) p.2 p.1 -
      logFinsetCardDef_15 (Φ.Φ p) ((s.auxDef_11642 fun x => x.add x'').aux_sym_39 s') (I₁ ∪ I₂) p.2 p.1) aux_sym_7389 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
  · simp only [logFinsetCardDef_15, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_zero, tendsto_const_nhds]
  obtain ⟨K₁, K₁', h₁⟩ := aux_le_lem_700 (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := aux_le_lem_700 (ρ := ρ) hd hs.1 hx'' h h''
  have h_step_1806 := ((tendsto_nhds_lem_63 K₁ K₁').add (tendsto_nhds_lem_63 K₂ K₂')).const_mul (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at h_step_1806
  refine squeeze_zero_norm' ((eventually_le_lem_15 (#(I₁ ∪ I₂) + 1)).mono fun p ⟨hL, hj⟩ => ?_) h_step_1806
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  have aux_sym_8036 : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (aux_sym_3600 s' (I₁ ∪ I₂) E p.2).c u ≠ 0 := by
    obtain ⟨r | r⟩ := hρ
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (aux_sym_8238.aux_nonempty_lem hj').some), by simp [aux_sym_3600, hi]⟩
  have e₁ := h₁ p.2 p.1 (aux_sym_4967 (Φ.Φ p) s.v s' _ p.2 aux_sym_8036) s.β hj (by exact_mod_cast hL) (Φ.aux_lem_6953 p)
  have e₂ := h₂ p.2 p.1 (aux_sym_4967 (Φ.Φ p) s.v s' _ p.2 aux_sym_8036) s.β hj (by exact_mod_cast hL) (Φ.aux_lem_6953 p)
  rw [logFinsetCardDef_15, logFinsetCardDef_15, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
    aux_lem_27698 _ (s.auxDef_11642 _) s' hj' aux_sym_8036, aux_lem_27698 _ (s.auxDef_11642 _) s' hj' aux_sym_8036]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add e₁ ((abs_sub_comm ..).trans_le e₂)))
    (Nat.cast_nonneg _)

end context

theorem AuxNs6462.aux_lem_4057 (Φ : AuxNs6462 F I E) : finsetDef_429 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h₁ h₂
  obtain ⟨I', hI', hd', rfl⟩ : ∃ I', I₁ ⊆ I' ∧ Disjoint I' I₂ ∧ I' ∪ I₂ = I :=
    ⟨I \ I₂, subset_sdiff.2 ⟨h₁, hd⟩, sdiff_disjoint, sdiff_union_of_subset h₂⟩
  have h0 := Φ.tendsto_nhds_of_finset_lem_3 hd' hs hs' (fun i => AuxNs2836.aux_lem_14577 (h i) hI') hx' h' (aux_lem_5263 hx'.2.2.1)
    (AuxNs2836.aux_lem_14577 AuxNs2836.aux_lem_14245 (empty_subset _))
  have aux_sym_6647 : (s.auxDef_11642 fun x => x.add aux_sym_1917.aux_sym_256) = s := by simp only [aux_eq_lem_6917, aux_sym_10109.auxDef_11642]
  have aux_sym_6589 : (s.auxDef_11642 fun x => x.add x').AuxNs91 (aux_sym_141 (I' ∪ I₂) E) := ⟨fun i => aux_lem_18312 (hs.1 i) hx', hs.2⟩
  rw [aux_sym_6647] at h0
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 aux_sym_6589 hs')).sub (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_26103 hs hs')))
    (h0.mono_left (Ultrafilter.of_le _)))

end aux_sym_4249.AuxNs65

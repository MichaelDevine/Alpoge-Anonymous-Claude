module

public import Mathlib

@[expose] public section

namespace aux_sym_4249.AuxNs4964

variable {V : Type*} [AddCommGroup V]

def AuxNs5116 (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem AuxNs5116.aux_lem_48 {S : AddSubmonoid (V × ℝ)} (hS : AuxNs5116 S) :
    ∃ M, S ≤ M ∧ Maximal AuxNs5116 M := by
  refine zorn_le_nonempty₀ {M | AuxNs5116 M} (fun C hC hchain M hM => ?_) S hS
  refine ⟨sSup C, fun t ht => ?_, fun N hN => le_sSup hN⟩
  obtain ⟨N, hN, h_step_10498⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨M, hM⟩ hchain.directedOn).1 ht
  exact hC hN t h_step_10498

theorem aux_lt_lem_63 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AuxNs5116 M) {x : V × ℝ} (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have h_step_9445 : ¬ AuxNs5116 (M ⊔ AddSubmonoid.multiples x) := fun h =>
    hx (hM.le_of_ge h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.mem_multiples x)))
  simp only [AuxNs5116, not_forall, not_le] at h_step_9445
  obtain ⟨ε, hmem, hε⟩ := h_step_9445
  obtain ⟨s, hs, y, ⟨k, rfl⟩, hsum⟩ := AddSubmonoid.mem_sup.1 hmem
  refine ⟨s, hs, k, Nat.pos_of_ne_zero ?_, ε, hε, hsum⟩
  rintro rfl
  have hs0 : s = (0, ε) := by simpa using hsum
  exact absurd (hM.prop ε (hs0 ▸ hs)) (not_le.2 hε)

theorem aux_sym_914 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AuxNs5116 M) (x : V × ℝ) : x ∈ M ∨ -x ∈ M := by
  by_contra hnot
  obtain ⟨hx, hx'⟩ := not_or.1 hnot
  obtain ⟨s, hs, k, hk, ε, hε, h⟩ := aux_lt_lem_63 hM hx
  obtain ⟨s', hs', k', hk', ε', hε', h'⟩ := aux_lt_lem_63 hM hx'
  have hsum : k' • s + k • s' = (0, k' * ε + k * ε') := by
    calc k' • s + k • s' = k' • (s + k • x) + k • (s' + k' • -x) := by
          rw [smul_add, smul_add, smul_neg, smul_neg, smul_comm k k' x]; abel
      _ = (0, k' * ε + k * ε') := by rw [h, h']; simp
  have hle := hM.prop _ (hsum ▸ M.add_mem (M.nsmul_mem hs k') (M.nsmul_mem hs' k))
  have hpos : (0 : ℝ) < k' * ε + k * ε' := by positivity
  exact absurd hle (not_le.2 hpos)

theorem AuxNs5116.aux_le_lem_106 {M : AddSubmonoid (V × ℝ)} (hM : AuxNs5116 M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using M.add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : AuxNs5116 M) (aux_sym_3246 : ∀ v, ∃ t, (v, t) ∈ M)
include hM aux_sym_3246

theorem aux_le_lem_6653 {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := aux_sym_3246 (-v)
  exact le_csSup ⟨-t', fun u hu => by linarith [hM.aux_le_lem_106 hu ht']⟩ h

omit hM in
theorem aux_le_lem_3814 {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  have aux_sym_6589 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le (aux_sym_3246 v) fun t ht => by linarith [h t t' ht ht']
  have hw : top M w ≤ r - top M v := csSup_le (aux_sym_3246 w) fun t' ht' => by linarith [aux_sym_6589 t' ht']
  linarith

theorem aux_le_lem_9863 (v w : V) : top M v + top M w ≤ top M (v + w) :=
  aux_le_lem_3814 aux_sym_3246 fun _ _ h h' => aux_le_lem_6653 hM aux_sym_3246 (M.add_mem h h')

end Top

theorem aux_eq_lem_5519 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AuxNs5116 M) (aux_sym_3246 : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 := aux_le_lem_3814 aux_sym_3246 fun _ _ h h' => hM.prop.aux_le_lem_106 h h'
  have aux_sym_1561 : -top M (-v) ≤ top M v := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases aux_sym_914 hM (v, t) with h | h
    · exact absurd (aux_le_lem_6653 hM.prop aux_sym_3246 h) (not_le.2 ht)
    · linarith [aux_le_lem_6653 hM.prop aux_sym_3246 (v := -v) (t := -t) h]
  linarith

theorem AuxNs5116.aux_lem_29288 {S : AddSubmonoid (V × ℝ)} (hS : AuxNs5116 S) (aux_sym_3246 : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.aux_lem_48
  have h_step_14550 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (aux_sym_3246 v).imp fun t ht => hSM ht
  have aux_sym_1264 : ∀ v w, top M (v + w) = top M v + top M w := fun v w => by
    have h₁ := aux_le_lem_9863 hM.prop h_step_14550 v w
    have h₂ := aux_le_lem_9863 hM.prop h_step_14550 (-v) (-w)
    rw [← neg_add, aux_eq_lem_5519 hM h_step_14550, aux_eq_lem_5519 hM h_step_14550, aux_eq_lem_5519 hM h_step_14550] at h₂
    linarith
  exact ⟨AddMonoidHom.mk' (top M) aux_sym_1264, fun v t h => aux_le_lem_6653 hM.prop h_step_14550 (hSM h)⟩

end aux_sym_4249.AuxNs4964

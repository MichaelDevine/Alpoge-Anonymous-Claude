module

public import Mathlib

@[expose] public section

namespace aux_sym_4249.AuxNs4964

variable {V : Type*} [AddCommGroup V]

def AuxNs5116 (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem AuxNs5116.aux_lem_48 {S : AddSubmonoid (V × ℝ)} (hS : AuxNs5116 S) :
    ∃ M, S ≤ M ∧ Maximal AuxNs5116 M := by
  refine zorn_le_nonempty₀ {M : AddSubmonoid (V × ℝ) | AuxNs5116 M} ?_ S hS
  intro c hc hch N hN
  refine ⟨sSup c, fun t ht => ?_, fun _ hP => le_sSup hP⟩
  obtain ⟨P, hP, htP⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨N, hN⟩ hch.directedOn).1 ht
  exact hc hP t htP

theorem aux_lt_lem_63 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AuxNs5116 M) {x : V × ℝ}
    (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have hng : ¬ AuxNs5116 (M ⊔ AddSubmonoid.closure {x}) := fun h =>
    hx (hM.2 h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)))
  simp only [AuxNs5116, not_forall, not_le] at hng
  obtain ⟨t, ht, hpos⟩ := hng
  obtain ⟨s, hs, y, hy, hsum⟩ := AddSubmonoid.mem_sup.1 ht
  obtain ⟨k, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hy
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_smul, add_zero] at hsum
    exact absurd (hM.1 t (hsum ▸ hs)) (not_le.2 hpos)
  · exact ⟨s, hs, k, hk, t, hpos, hsum⟩

theorem aux_sym_914 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AuxNs5116 M) (x : V × ℝ) :
    x ∈ M ∨ -x ∈ M := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨s, hs, k, hk, ε, hε, h1⟩ := aux_lt_lem_63 hM hc.1
  obtain ⟨s', hs', k', hk', ε', hε', h2⟩ := aux_lt_lem_63 hM hc.2
  have hmem : k' • s + k • s' ∈ M := add_mem (nsmul_mem hs _) (nsmul_mem hs' _)
  have heq : k' • s + k • s' = ((0 : V), (k' * ε + k * ε' : ℝ)) := by
    have : k' • (s + k • x) + k • (s' + k' • -x) = k' • s + k • s' := by
      simp only [smul_add, smul_neg]
      rw [smul_comm k' k x]
      abel
    rw [← this, h1, h2]
    ext <;> simp
  have hle := hM.1 _ (heq ▸ hmem)
  have aux_sym_6640 : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_969 : (0 : ℝ) < k' := by exact_mod_cast hk'
  nlinarith [mul_pos aux_sym_969 hε, mul_pos aux_sym_6640 hε']

theorem AuxNs5116.aux_le_lem_106 {M : AddSubmonoid (V × ℝ)} (hM : AuxNs5116 M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : AuxNs5116 M) (aux_sym_3246 : ∀ v, ∃ t, (v, t) ∈ M)
include hM aux_sym_3246

theorem aux_le_lem_6653 {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := aux_sym_3246 (-v)
  exact le_csSup ⟨-t', fun s (hs : (v, s) ∈ M) => by linarith [hM.aux_le_lem_106 hs ht']⟩ h

omit hM in
theorem aux_le_lem_3814 {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  obtain ⟨a, ha⟩ := aux_sym_3246 v
  obtain ⟨b, hb⟩ := aux_sym_3246 w
  have h1 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le ⟨a, ha⟩ fun t (ht : (v, t) ∈ M) => by linarith [h t t' ht ht']
  have h2 : top M w ≤ r - top M v :=
    csSup_le ⟨b, hb⟩ fun t' (ht' : (w, t') ∈ M) => by linarith [h1 t' ht']
  linarith

theorem aux_le_lem_9863 (v w : V) : top M v + top M w ≤ top M (v + w) :=
  aux_le_lem_3814 aux_sym_3246 fun _ _ ht ht' => aux_le_lem_6653 hM aux_sym_3246 (add_mem ht ht')

end Top

theorem aux_eq_lem_5519 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AuxNs5116 M)
    (aux_sym_3246 : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 :=
    aux_le_lem_3814 aux_sym_3246 fun _ _ ht ht' => hM.1.aux_le_lem_106 ht ht'
  refine le_antisymm (by linarith) (le_of_not_gt fun hlt => ?_)
  obtain ⟨t, h1, h2⟩ := exists_between (show top M v < -top M (-v) by linarith)
  rcases aux_sym_914 hM (v, t) with h | h
  · linarith [aux_le_lem_6653 hM.1 aux_sym_3246 h]
  · linarith [aux_le_lem_6653 hM.1 aux_sym_3246 (show (-v, -t) ∈ M from h)]

theorem AuxNs5116.aux_lem_29288 {S : AddSubmonoid (V × ℝ)} (hS : AuxNs5116 S)
    (aux_sym_3246 : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.aux_lem_48
  have h_step_50504 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (aux_sym_3246 v).imp fun _ h => hSM h
  have aux_sym_1264 : ∀ v w, top M (v + w) = top M v + top M w := by
    intro v w
    have h1 := aux_le_lem_9863 hM.1 h_step_50504 v w
    have h2 := aux_le_lem_9863 hM.1 h_step_50504 (-v) (-w)
    rw [← neg_add, aux_eq_lem_5519 hM h_step_50504, aux_eq_lem_5519 hM h_step_50504, aux_eq_lem_5519 hM h_step_50504] at h2
    linarith
  exact ⟨AddMonoidHom.mk' (top M) aux_sym_1264, fun v t h => aux_le_lem_6653 hM.1 h_step_50504 (hSM h)⟩

end aux_sym_4249.AuxNs4964

module

public import Mathlib

@[expose] public section

namespace PlacedTensorLiouville.CoreArithmeticTopNs

variable {V : Type*} [AddCommGroup V]

def CoreArithmeticTopNs2 (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem CoreArithmeticTopNs2.combinatorics_graph_exists_of_matrix_lem {S : AddSubmonoid (V × ℝ)} (hS : CoreArithmeticTopNs2 S) :
    ∃ M, S ≤ M ∧ Maximal CoreArithmeticTopNs2 M := by
  refine zorn_le_nonempty₀ {M | CoreArithmeticTopNs2 M} (fun C hC hchain M hM => ?_) S hS
  refine ⟨sSup C, fun t ht => ?_, fun N hN => le_sSup hN⟩
  obtain ⟨N, hN, h_eq_hyp_1834⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨M, hM⟩ hchain.directedOn).1 ht
  exact hC hN t h_eq_hyp_1834

theorem core_arithmetic_lt_lem_28 {M : AddSubmonoid (V × ℝ)} (hM : Maximal CoreArithmeticTopNs2 M) {x : V × ℝ} (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have h_eq_hyp_1620 : ¬ CoreArithmeticTopNs2 (M ⊔ AddSubmonoid.multiples x) := fun h =>
    hx (hM.le_of_ge h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.mem_multiples x)))
  simp only [CoreArithmeticTopNs2, not_forall, not_le] at h_eq_hyp_1620
  obtain ⟨ε, hmem, hε⟩ := h_eq_hyp_1620
  obtain ⟨s, hs, y, ⟨k, rfl⟩, hsum⟩ := AddSubmonoid.mem_sup.1 hmem
  refine ⟨s, hs, k, Nat.pos_of_ne_zero ?_, ε, hε, hsum⟩
  rintro rfl
  have hs0 : s = (0, ε) := by simpa using hsum
  exact absurd (hM.prop ε (hs0 ▸ hs)) (not_le.2 hε)

theorem core_arithmetic_mem_lem_104 {M : AddSubmonoid (V × ℝ)} (hM : Maximal CoreArithmeticTopNs2 M) (x : V × ℝ) : x ∈ M ∨ -x ∈ M := by
  by_contra hnot
  obtain ⟨hx, hx'⟩ := not_or.1 hnot
  obtain ⟨s, hs, k, hk, ε, hε, h⟩ := core_arithmetic_lt_lem_28 hM hx
  obtain ⟨s', hs', k', hk', ε', hε', h'⟩ := core_arithmetic_lt_lem_28 hM hx'
  have hsum : k' • s + k • s' = (0, k' * ε + k * ε') := by
    calc k' • s + k • s' = k' • (s + k • x) + k • (s' + k' • -x) := by
          rw [smul_add, smul_add, smul_neg, smul_neg, smul_comm k k' x]; abel
      _ = (0, k' * ε + k * ε') := by rw [h, h']; simp
  have hle := hM.prop _ (hsum ▸ M.add_mem (M.nsmul_mem hs k') (M.nsmul_mem hs' k))
  have hpos : (0 : ℝ) < k' * ε + k * ε' := by positivity
  exact absurd hle (not_le.2 hpos)

theorem CoreArithmeticTopNs2.core_arithmetic_le_lem_96 {M : AddSubmonoid (V × ℝ)} (hM : CoreArithmeticTopNs2 M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using M.add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : CoreArithmeticTopNs2 M) (core_arithmetic_eq_lem_7230 : ∀ v, ∃ t, (v, t) ∈ M)
include hM core_arithmetic_eq_lem_7230

theorem measurable_exists_lem_8 {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := core_arithmetic_eq_lem_7230 (-v)
  exact le_csSup ⟨-t', fun u hu => by linarith [hM.core_arithmetic_le_lem_96 hu ht']⟩ h

omit hM in
theorem core_arithmetic_le_lem_2536 {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  have core_arithmetic_eq_lem_15176 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le (core_arithmetic_eq_lem_7230 v) fun t ht => by linarith [h t t' ht ht']
  have hw : top M w ≤ r - top M v := csSup_le (core_arithmetic_eq_lem_7230 w) fun t' ht' => by linarith [core_arithmetic_eq_lem_15176 t' ht']
  linarith

theorem core_arithmetic_exists_lem_1282 (v w : V) : top M v + top M w ≤ top M (v + w) :=
  core_arithmetic_le_lem_2536 core_arithmetic_eq_lem_7230 fun _ _ h h' => measurable_exists_lem_8 hM core_arithmetic_eq_lem_7230 (M.add_mem h h')

end Top

theorem core_arithmetic_eq_lem_8616 {M : AddSubmonoid (V × ℝ)} (hM : Maximal CoreArithmeticTopNs2 M) (core_arithmetic_eq_lem_7230 : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 := core_arithmetic_le_lem_2536 core_arithmetic_eq_lem_7230 fun _ _ h h' => hM.prop.core_arithmetic_le_lem_96 h h'
  have IsSumExistsPred28 : -top M (-v) ≤ top M v := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases core_arithmetic_mem_lem_104 hM (v, t) with h | h
    · exact absurd (measurable_exists_lem_8 hM.prop core_arithmetic_eq_lem_7230 h) (not_le.2 ht)
    · linarith [measurable_exists_lem_8 hM.prop core_arithmetic_eq_lem_7230 (v := -v) (t := -t) h]
  linarith

theorem CoreArithmeticTopNs2.core_arithmetic_mem_of_prime_lem_6 {S : AddSubmonoid (V × ℝ)} (hS : CoreArithmeticTopNs2 S) (core_arithmetic_eq_lem_7230 : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.combinatorics_graph_exists_of_matrix_lem
  have h_exists_hyp_132 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (core_arithmetic_eq_lem_7230 v).imp fun t ht => hSM ht
  have matrix_linear_le_lem_250 : ∀ v w, top M (v + w) = top M v + top M w := fun v w => by
    have h₁ := core_arithmetic_exists_lem_1282 hM.prop h_exists_hyp_132 v w
    have h₂ := core_arithmetic_exists_lem_1282 hM.prop h_exists_hyp_132 (-v) (-w)
    rw [← neg_add, core_arithmetic_eq_lem_8616 hM h_exists_hyp_132, core_arithmetic_eq_lem_8616 hM h_exists_hyp_132, core_arithmetic_eq_lem_8616 hM h_exists_hyp_132] at h₂
    linarith
  exact ⟨AddMonoidHom.mk' (top M) matrix_linear_le_lem_250, fun v t h => measurable_exists_lem_8 hM.prop h_exists_hyp_132 (hSM h)⟩

end PlacedTensorLiouville.CoreArithmeticTopNs

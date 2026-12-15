module

public import Mathlib

@[expose] public section

namespace PlacedTensorLiouville.CoreArithmeticTopNs

variable {V : Type*} [AddCommGroup V]

def CoreArithmeticTopNs2 (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem CoreArithmeticTopNs2.combinatorics_graph_exists_of_matrix_lem {S : AddSubmonoid (V × ℝ)} (hS : CoreArithmeticTopNs2 S) :
    ∃ M, S ≤ M ∧ Maximal CoreArithmeticTopNs2 M := by
  refine zorn_le_nonempty₀ {M : AddSubmonoid (V × ℝ) | CoreArithmeticTopNs2 M} ?_ S hS
  intro c hc hch N hN
  refine ⟨sSup c, fun t ht => ?_, fun _ hP => le_sSup hP⟩
  obtain ⟨P, hP, htP⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨N, hN⟩ hch.directedOn).1 ht
  exact hc hP t htP

theorem core_arithmetic_lt_lem_28 {M : AddSubmonoid (V × ℝ)} (hM : Maximal CoreArithmeticTopNs2 M) {x : V × ℝ}
    (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have hng : ¬ CoreArithmeticTopNs2 (M ⊔ AddSubmonoid.closure {x}) := fun h =>
    hx (hM.2 h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)))
  simp only [CoreArithmeticTopNs2, not_forall, not_le] at hng
  obtain ⟨t, ht, hpos⟩ := hng
  obtain ⟨s, hs, y, hy, hsum⟩ := AddSubmonoid.mem_sup.1 ht
  obtain ⟨k, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hy
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_smul, add_zero] at hsum
    exact absurd (hM.1 t (hsum ▸ hs)) (not_le.2 hpos)
  · exact ⟨s, hs, k, hk, t, hpos, hsum⟩

theorem core_arithmetic_mem_lem_104 {M : AddSubmonoid (V × ℝ)} (hM : Maximal CoreArithmeticTopNs2 M) (x : V × ℝ) :
    x ∈ M ∨ -x ∈ M := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨s, hs, k, hk, ε, hε, h1⟩ := core_arithmetic_lt_lem_28 hM hc.1
  obtain ⟨s', hs', k', hk', ε', hε', h2⟩ := core_arithmetic_lt_lem_28 hM hc.2
  have hmem : k' • s + k • s' ∈ M := add_mem (nsmul_mem hs _) (nsmul_mem hs' _)
  have heq : k' • s + k • s' = ((0 : V), (k' * ε + k * ε' : ℝ)) := by
    have : k' • (s + k • x) + k • (s' + k' • -x) = k' • s + k • s' := by
      simp only [smul_add, smul_neg]
      rw [smul_comm k' k x]
      abel
    rw [← this, h1, h2]
    ext <;> simp
  have hle := hM.1 _ (heq ▸ hmem)
  have schemes_curves_mem_lem_272 : (0 : ℝ) < k := by exact_mod_cast hk
  have core_arithmetic_eq_lem_1694 : (0 : ℝ) < k' := by exact_mod_cast hk'
  nlinarith [mul_pos core_arithmetic_eq_lem_1694 hε, mul_pos schemes_curves_mem_lem_272 hε']

theorem CoreArithmeticTopNs2.core_arithmetic_le_lem_96 {M : AddSubmonoid (V × ℝ)} (hM : CoreArithmeticTopNs2 M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : CoreArithmeticTopNs2 M) (core_arithmetic_eq_lem_7230 : ∀ v, ∃ t, (v, t) ∈ M)
include hM core_arithmetic_eq_lem_7230

theorem measurable_exists_lem_8 {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := core_arithmetic_eq_lem_7230 (-v)
  exact le_csSup ⟨-t', fun s (hs : (v, s) ∈ M) => by linarith [hM.core_arithmetic_le_lem_96 hs ht']⟩ h

omit hM in
theorem core_arithmetic_le_lem_2536 {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_7230 v
  obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_7230 w
  have h1 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le ⟨a, ha⟩ fun t (ht : (v, t) ∈ M) => by linarith [h t t' ht ht']
  have h2 : top M w ≤ r - top M v :=
    csSup_le ⟨b, hb⟩ fun t' (ht' : (w, t') ∈ M) => by linarith [h1 t' ht']
  linarith

theorem core_arithmetic_exists_lem_1282 (v w : V) : top M v + top M w ≤ top M (v + w) :=
  core_arithmetic_le_lem_2536 core_arithmetic_eq_lem_7230 fun _ _ ht ht' => measurable_exists_lem_8 hM core_arithmetic_eq_lem_7230 (add_mem ht ht')

end Top

theorem core_arithmetic_eq_lem_8616 {M : AddSubmonoid (V × ℝ)} (hM : Maximal CoreArithmeticTopNs2 M)
    (core_arithmetic_eq_lem_7230 : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 :=
    core_arithmetic_le_lem_2536 core_arithmetic_eq_lem_7230 fun _ _ ht ht' => hM.1.core_arithmetic_le_lem_96 ht ht'
  refine le_antisymm (by linarith) (le_of_not_gt fun hlt => ?_)
  obtain ⟨t, h1, h2⟩ := exists_between (show top M v < -top M (-v) by linarith)
  rcases core_arithmetic_mem_lem_104 hM (v, t) with h | h
  · linarith [measurable_exists_lem_8 hM.1 core_arithmetic_eq_lem_7230 h]
  · linarith [measurable_exists_lem_8 hM.1 core_arithmetic_eq_lem_7230 (show (-v, -t) ∈ M from h)]

theorem CoreArithmeticTopNs2.core_arithmetic_mem_of_prime_lem_6 {S : AddSubmonoid (V × ℝ)} (hS : CoreArithmeticTopNs2 S)
    (core_arithmetic_eq_lem_7230 : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.combinatorics_graph_exists_of_matrix_lem
  have h_poly_mem_hyp_8 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (core_arithmetic_eq_lem_7230 v).imp fun _ h => hSM h
  have matrix_linear_le_lem_250 : ∀ v w, top M (v + w) = top M v + top M w := by
    intro v w
    have h1 := core_arithmetic_exists_lem_1282 hM.1 h_poly_mem_hyp_8 v w
    have h2 := core_arithmetic_exists_lem_1282 hM.1 h_poly_mem_hyp_8 (-v) (-w)
    rw [← neg_add, core_arithmetic_eq_lem_8616 hM h_poly_mem_hyp_8, core_arithmetic_eq_lem_8616 hM h_poly_mem_hyp_8, core_arithmetic_eq_lem_8616 hM h_poly_mem_hyp_8] at h2
    linarith
  exact ⟨AddMonoidHom.mk' (top M) matrix_linear_le_lem_250, fun v t h => measurable_exists_lem_8 hM.1 h_poly_mem_hyp_8 (hSM h)⟩

end PlacedTensorLiouville.CoreArithmeticTopNs

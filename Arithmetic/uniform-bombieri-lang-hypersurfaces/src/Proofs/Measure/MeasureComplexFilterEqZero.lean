import Proofs.Measure.MeasureIntermediateFieldMvpoly8

open MeasureTheory Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Core

section
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma eq_zero_of_complex_lem_83 {U : aux_sym_2191 X n} {f : X → ℂ} {x : X} {m : ℕ} (hx : x ∈ U.Ω)
    (hm : 0 < m) (h : U.AuxNs4283 f x m) : f x = 0 := by
  obtain ⟨C, hC⟩ := h
  have hle := hC.self_of_nhdsWithin hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at hle
  exact norm_le_zero_iff.mp hle

private lemma ne_zero_of_measure_complex_lem (aux_sym_8186 : AuxNs263) {U : aux_sym_2191 X n} (hU : U.auxDef_10289)
    {φ : X → ℝ} {σ : X → ℂ} (hσ : σ ∈ U.aux_decl_379 φ) (h_step_41279 : σ ≠ 0) {S : Set X} (hS : S ⊆ U.Ω)
    (hvol : volume (U.p '' S) ≠ 0) : ∃ w ∈ S, σ w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hx : ∃ x ∈ U.Ω, σ x ≠ 0 := by
    by_contra h
    push Not at h
    apply h_step_41279
    funext x
    by_cases hx : x ∈ U.Ω
    · exact h x hx
    · exact hσ.2.1 x hx
  have h_step_30039 := ((aux_sym_8186.aux_sym_8886 n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hx).2
  exact hvol (measure_mono_null (image_mono (t := {x ∈ U.Ω | σ x = 0}) fun w hw => ⟨hS hw, hcon w hw⟩) h_step_30039)

end

theorem aux_lem_31980 : auxDef_13388 := by
  classical
  intro aux_sym_8186 _ hbound n c μ t X _ U Λ hU hΛ hμ ht hvol
  let Chain : ℕ → Prop := fun r => ∃ x : Fin r → X, ∀ i, x i ∈ U.Ω ∧ U.AuxNs1114 c (x i) (t * μ) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.aux_decl_379 ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.AuxNs4283 σ (x j) (k * μ)
  set N := ⌈U.aux_sym_10069 (Λ + (c / t : ℝ) • U.α)⌉₊
  have hle : ∀ r, Chain r → r ≤ N := by
    rintro r ⟨x, hx⟩
    have hb := hbound n c μ t r X U Λ x hU hΛ ht hx
    have aux_sym_5406 : (1 : ℝ) ≤ (μ : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast hμ)
    have hr : (r : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg r) aux_sym_5406) (hb.trans (Nat.le_ceil _))
    exact_mod_cast hr
  have h0 : Chain 0 := ⟨Fin.elim0, fun i => i.elim0⟩
  obtain ⟨r, h_step_19755⟩ : ∃ r, r = Nat.findGreatest Chain N := ⟨_, rfl⟩
  have hr : Chain r := h_step_19755 ▸ Nat.findGreatest_spec (Nat.zero_le N) h0
  obtain ⟨x, hx⟩ := hr
  refine ⟨r, x, ?_, fun i => (hx i).1, hbound n c μ t r X U Λ x hU hΛ ht hx, ?_⟩
  · intro i j hij
    by_contra aux_sym_8036
    have key : ∀ a b : Fin r, a < b → x a ≠ x b := by
      intro a b hab heq
      obtain ⟨-, -, k, hk, σ, -, h_step_20271, h_step_17180⟩ := hx b
      have := eq_zero_of_complex_lem_83 (hx a).1 (Nat.mul_pos hk hμ) (h_step_17180 a hab)
      exact h_step_20271 (heq ▸ this)
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ aux_sym_3246
    by_contra h_step_41279
    obtain ⟨w, ⟨h_step_45681, h_step_54908⟩, hw⟩ :=
      ne_zero_of_measure_complex_lem aux_sym_8186 hU hσ h_step_41279 (fun w hw => hw.1) hvol
    have hnext : Chain (r + 1) := by
      refine ⟨fun i => if h : (i : ℕ) < r then x ⟨i, h⟩ else w, fun i => ?_⟩
      by_cases hi : (i : ℕ) < r
      · obtain ⟨hm, hj, k', hk', σ', hσ', aux_sym_8036, h_step_17180⟩ := hx ⟨i, hi⟩
        simp only [hi, ↓reduceDIte]
        refine ⟨hm, hj, k', hk', σ', hσ', aux_sym_8036, fun j hj => ?_⟩
        have hji : (j : ℕ) < i := hj
        have h_step_39101 : (j : ℕ) < r := hji.trans hi
        simp only [h_step_39101, ↓reduceDIte]
        exact h_step_17180 ⟨j, h_step_39101⟩ hji
      · simp only [hi, ↓reduceDIte]
        refine ⟨h_step_45681, h_step_54908, k, hk, σ, hσ, hw, fun j hj => ?_⟩
        have h_step_39101 : (j : ℕ) < r := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp i.isLt)
        simp only [h_step_39101, ↓reduceDIte]
        exact aux_sym_3246 ⟨j, h_step_39101⟩
    exact Nat.findGreatest_is_greatest (h_step_19755 ▸ Nat.lt_succ_self r) (hle _ hnext) hnext

end aux_sym_5167.aux_sym_7962.Core

module

public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasureZmodPrime190
public import Proofs.Measure.MeasurableMeasureIntegrableLe76
public import Proofs.Measure.MeasureIntegralPrimeLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {p : ℕ} [Fact p.Prime]

theorem of_nnreal_lem_355 (hW : auxDef_5356) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, AuxNs5949 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, AuxNs5949 n ((Function.update (Function.update A α (A α - Cone.aux_sym_6004 k (A α) (A γ))) γ
        (A γ + Cone.aux_sym_6004 k (A α) (A γ))) β) := by
  have h_step_41930 : aux_sym_4249.AuxNs4096.aux_decl_165 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hoff : ∀ β m μ, μ ∉ aux_sym_4249.AuxNs4096.aux_decl_165 p → A β m μ = 0 := by
    intro β m μ hμ
    by_contra h
    exact hμ (h_step_41930 ▸ hsupp β m μ h)
  set t := Cone.aux_sym_6004 k (A α) (A γ) with ht
  have h_step_42428 : ∀ m μ, μ ∉ aux_sym_4249.AuxNs4096.aux_decl_165 p → t m μ = 0 := by
    intro m μ hμ
    simp [ht, Cone.aux_sym_6004, hoff α m μ hμ, hoff γ m μ hμ]
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have aux_sym_2116 : ∀ m μ, (t m μ : ℝ) + t m μ ≤ (A α m μ : ℝ) - A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
    · rcases hd m μ hμ with h | ⟨h1, _⟩
      · simp [ht, Cone.aux_sym_6004, h]
      · have aux_sym_8036 : A α m μ ≠ A γ m μ := by
          intro h; rw [h, sub_self] at h1
          have : (0 : ℝ) < 2 * μ / k := by
            have : (1 : ℝ) < μ := by rw [h_step_41930] at hμ; exact hμ.1
            positivity
          linarith
        have hμ0 : 0 ≤ μ := by rw [h_step_41930] at hμ; linarith [hμ.1]
        simp only [ht, Cone.aux_sym_6004, aux_sym_8036, if_false]
        rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0]
        have : μ / k + μ / k = 2 * μ / k := by ring
        push_cast
        linarith
    · simp [h_step_42428 m μ hμ, hoff α m μ hμ, hoff γ m μ hμ]
  have hmeas : ∀ m, Measurable (t m) := by
    intro m
    have h1 : MeasurableSet {μ | A α m μ = A γ m μ} :=
      measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)
    exact Measurable.ite h1 measurable_const (measurable_real_toNNReal.div_const _)
  have h_step_22322 : ∀ m μ, (0 : ℝ) ≤ t m μ := fun m μ => (t m μ).2
  have aux_sym_9416 : ∀ m μ, t m μ ≤ A α m μ := by
    intro m μ
    have := aux_sym_2116 m μ
    have h2 := h_step_22322 m μ
    have h3 : (0 : ℝ) ≤ A γ m μ := (A γ m μ).2
    exact_mod_cast (by linarith : (t m μ : ℝ) ≤ A α m μ)
  have hchain : ∀ m μ, (A α (m + 1) μ : ℝ) ≤ A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
    · exact_mod_cast (hac m μ hμ).2
    · simp [hoff α (m + 1) μ hμ, hoff γ m μ hμ]
  have h_step_48232 : ∀ m μ, (A α (m + 1) μ : ℝ) - t (m + 1) μ ≤ A α m μ - t m μ := by
    intro m μ
    have h1 := aux_sym_2116 m μ
    have h2 := h_step_22322 (m + 1) μ
    have h3 := hchain m μ
    have h4 := h_step_22322 m μ
    linarith
  have h_step_36825 : ∀ m μ, (A γ (m + 1) μ : ℝ) + t (m + 1) μ ≤ A γ m μ + t m μ := by
    intro m μ
    have h1 := aux_sym_2116 (m + 1) μ
    have h2 := h_step_22322 (m + 1) μ
    have h3 := hchain m μ
    have h4 := h_step_22322 m μ
    linarith
  have aux_sym_2091 : ∀ m, n ≤ m → t m = 0 := by
    intro m hm
    funext μ
    simp [ht, Cone.aux_sym_6004, (hA α).2.2.2 m hm, (hA γ).2.2.2 m hm]
  have hsa : AuxNs5949 n (A α - t) := by
    refine ⟨fun m => ((hA α).1 m).sub (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      exact ⟨B, fun m μ => (tsub_le_self).trans (hB m μ)⟩
    · intro m μ
      have e1 : ((A α - t) (m + 1) μ : ℝ) = A α (m + 1) μ - t (m + 1) μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (aux_sym_9416 (m + 1) μ)
      have e2 : ((A α - t) m μ : ℝ) = A α m μ - t m μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (aux_sym_9416 m μ)
      have := h_step_48232 m μ
      exact_mod_cast (show ((A α - t) (m + 1) μ : ℝ) ≤ (A α - t) m μ by rw [e1, e2]; exact this)
    · intro m hm
      show A α m - t m = 0
      rw [aux_sym_2091 m hm, (hA α).2.2.2 m hm]
      simp
  have aux_sym_9897 : AuxNs5949 n (A γ + t) := by
    refine ⟨fun m => ((hA γ).1 m).add (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      obtain ⟨B', hB'⟩ := (hA γ).2.1
      refine ⟨B' + B, fun m μ => add_le_add (hB' m μ) ((aux_sym_9416 m μ).trans (hB m μ))⟩
    · intro m μ
      have := h_step_36825 m μ
      exact_mod_cast this
    · intro m hm
      show A γ m + t m = 0
      rw [aux_sym_2091 m hm, (hA γ).2.2.2 m hm]
      simp
  intro β
  by_cases h_step_12523 : β = γ
  · subst h_step_12523
    simpa [Function.update_apply] using aux_sym_9897
  · by_cases hβα : β = α
    · subst hβα
      simpa [Function.update_apply, h_step_12523] using hsa
    · simpa [Function.update_apply, h_step_12523, hβα] using hA β

theorem sum_le_of_log_nnreal_lem (hW : auxDef_5356) {n : ℕ} {T aux_sym_1872 lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, AuxNs5949 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ aux_sym_1872)
    (hac : ∀ i, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (aux_sym_3898 : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.aux_sym_6029 p n ((Function.update (Function.update A α (A α - Cone.aux_sym_6004 k (A α) (A γ))) γ
        (A γ + Cone.aux_sym_6004 k (A α) (A γ))) β) (A β)) ≤ 2 * aux_sym_1872 * T := by
  exact sum_le_of_log_nnreal_lem_2 hW hT hn hA hαγ hk hhi hac aux_sym_3898 hlo hlh

end aux_sym_9833

module
public import Foundations.WittJets.WittJetPolynomialsWittPolynomialRingsNs1934

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

namespace Siegel

lemma matrix_linear_le_of_sum_lem_8 (x : ℝ≥0∞) (d : ℕ) :
    ∑' s : ℕ, (if d ≤ s then x ^ s else 0) = x ^ d * (1 - x)⁻¹ := by
  have hg : Function.Injective (fun t : ℕ => t + d) := add_left_injective d
  rw [← hg.tsum_eq]
  · simp only [le_add_iff_nonneg_left, zero_le, if_true, pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  · intro s hs
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hs
    exact ⟨s - d, Nat.sub_add_cancel hs.1⟩

open Classical in
lemma sum_eq_lem_20 {A : Type*} (σ : A → ℕ) (x : ℝ≥0∞) :
    ∑' s : ℕ, x ^ s * ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) = (1 - x)⁻¹ * ∑' a, x ^ σ a := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; ext a
  rw [mul_comm ((1 - x)⁻¹), ← matrix_linear_le_of_sum_lem_8 x (σ a)]
  congr 1; ext s; split_ifs <;> simp

end Siegel

theorem sum_ne_zero_of_mvpoly_poly_lem_10 {A C k : Type*} [Field k] (σ : A → ℕ) (core_arithmetic_eq_of_matrix_lem_476 : C → ℕ) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hx : x < 1) (h : ∑' c, x ^ core_arithmetic_eq_of_matrix_lem_476 c < ∑' a, x ^ σ a) (M : C → A → k)
    (hM : ∀ c a, M c a ≠ 0 → core_arithmetic_eq_of_matrix_lem_476 c ≤ σ a) :
    ∃ u : A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t * M c a) = 0 := by
  classical
  set CombinatoricsGraphGenNs : ℕ → ℝ≥0∞ := fun s => ∑' a, if σ a ≤ s then (1:ℝ≥0∞) else 0 with h_mem_hyp_2742
  set zmodDef_58 : ℕ → ℝ≥0∞ := fun s => ∑' c, if core_arithmetic_eq_of_matrix_lem_476 c ≤ s then (1:ℝ≥0∞) else 0 with h_ne_zero_hyp_828
  have h1x : (1 - x)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have h_ne_hyp_164 : (1 - x)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne'
  have hlt : ∑' s, x ^ s * zmodDef_58 s < ∑' s, x ^ s * CombinatoricsGraphGenNs s := by
    simp only [h_mem_hyp_2742, h_ne_zero_hyp_828]
    rw [Siegel.sum_eq_lem_20, Siegel.sum_eq_lem_20]; exact ENNReal.mul_lt_mul_right h1x h_ne_hyp_164 h
  obtain ⟨s, hs⟩ : ∃ s, zmodDef_58 s < CombinatoricsGraphGenNs s := by
    by_contra coeff_ne_zero_of_val_lem; push Not at coeff_ne_zero_of_val_lem
    exact hlt.not_ge (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (coeff_ne_zero_of_val_lem s) _)
  have hfin : {c | (1:ℝ≥0∞) ≤ if core_arithmetic_eq_of_matrix_lem_476 c ≤ s then 1 else 0}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (hs.trans_le le_top).ne one_ne_zero
  set LinearRecurrenceNs138 := hfin.toFinset with h_step_hyp_37932
  have hCs : ∀ c, c ∈ LinearRecurrenceNs138 ↔ core_arithmetic_eq_of_matrix_lem_476 c ≤ s := by
    intro c; simp only [h_step_hyp_37932, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    split_ifs with hc <;> simp [hc]
  have h_step_hyp_17652 : zmodDef_58 s = LinearRecurrenceNs138.card := by
    simp only [h_ne_zero_hyp_828]
    rw [tsum_eq_sum (s := LinearRecurrenceNs138)]
    · rw [Finset.sum_congr rfl (fun c hc => if_pos ((hCs c).1 hc))]; simp
    · intro c hc; rw [if_neg (fun h' => hc ((hCs c).2 h'))]
  rw [h_step_hyp_17652] at hs
  simp only [h_mem_hyp_2742] at hs
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hs
  obtain ⟨t, ht⟩ := hs
  rw [Finset.sum_boole] at ht
  set t' := t.filter (fun a => σ a ≤ s) with ht'
  have hcard : LinearRecurrenceNs138.card < t'.card := by exact_mod_cast ht
  let ψ : (t' → k) →ₗ[k] (LinearRecurrenceNs138 → k) :=
    { toFun := fun v c => ∑ a : t', v a * M c a
      map_add' := by intro v w; ext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r v; ext c; simp [Finset.mul_sum, mul_assoc] }
  have det_exists_lem_30 := LinearMap.ker_ne_bot_of_finrank_lt (f := ψ) (by simpa using hcard)
  obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := Submodule.exists_mem_ne_zero_of_ne_bot det_exists_lem_30
  refine ⟨Finsupp.embDomain (Function.Embedding.subtype (· ∈ t'))
    (Finsupp.equivFunOnFinite.symm v), ?_, ?_⟩
  · rw [Ne, Finsupp.embDomain_eq_zero]
    intro h0; apply abs_sum_le_lem_246
    have := congrArg Finsupp.equivFunOnFinite h0
    rw [Equiv.apply_symm_apply] at this
    rw [this]; ext; simp
  · intro c
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Function.Embedding.subtype_apply]
    by_cases hc : c ∈ LinearRecurrenceNs138
    · have := congrFun (LinearMap.mem_ker.1 core_arithmetic_eq_lem_15176) ⟨c, hc⟩
      simpa [ψ] using this
    · refine Finset.sum_eq_zero fun a _ => ?_
      have ha : σ a.1 ≤ s := (Finset.mem_filter.1 a.2).2
      have : M c a.1 = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        exact hc ((hCs c).2 ((hM c a.1 coeff_ne_zero_of_val_lem).trans ha))
      simp [this]

end WittJetPolynomials

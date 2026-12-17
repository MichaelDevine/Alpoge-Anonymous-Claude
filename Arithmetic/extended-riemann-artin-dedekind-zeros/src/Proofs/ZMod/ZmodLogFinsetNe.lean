module

public import Proofs.Measure.MeasureZmodPrime115
public import Proofs.Measure.MeasureZmodLogLe5

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.ZmodLogNs5

open aux_sym_9833 aux_sym_10207.AuxNs124

theorem log_lem_3 (ω : AuxNs26) {k : ℕ} (ν : Fin k → ℤ) (h_step_30667 : Function.Injective ν) {H : ℝ} (h_step_6656 : 1 ≤ H)
    (h_step_11153 : ∀ u, (|ν u| : ℝ) ≤ H) (s : ℤ) (h_step_53213 : (|s| : ℝ) ≤ H) (h_step_6090 : ∀ u, s ≠ ν u) (v : ℤ)
    (aux_sym_6589 : v = 0 ∨ v = 1) (h_step_15461 : ∀ u, ν u ≠ v) (aux_sym_4750 : s ≠ v) :
    ω.AuxNs6603 (((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / ω.Λ) fun P =>
      Function.Injective (fun u => ((MeasureZmodNs78.aux_decl_114 ν v u : ℤ) : ZMod (P : ℕ))) ∧
      ∀ u, ((MeasureZmodNs78.aux_decl_114 ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ)) := by
  classical
  have h_step_46413 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := ω.fld_258
  have h_step_22502 : Function.Injective (MeasureZmodNs78.aux_decl_114 ν v) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [MeasureZmodNs78.aux_eq_lem_1384, MeasureZmodNs78.aux_eq_lem_9171] at hab
        exact absurd hab.symm (h_step_15461 b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [MeasureZmodNs78.aux_eq_lem_1384, MeasureZmodNs78.aux_eq_lem_9171] at hab
        exact absurd hab (h_step_15461 a)
      | cast b =>
        simp only [MeasureZmodNs78.aux_eq_lem_9171] at hab
        rw [h_step_30667 hab]
  have hs : ∀ u : Fin (k + 1), s ≠ MeasureZmodNs78.aux_decl_114 ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [MeasureZmodNs78.aux_eq_lem_1384]; exact aux_sym_4750
    | cast u => rw [MeasureZmodNs78.aux_eq_lem_9171]; exact h_step_6090 u
  have hsN : s ∉ Finset.univ.image (MeasureZmodNs78.aux_decl_114 ν v) := by
    rw [Finset.mem_image]; rintro ⟨u, -, hu⟩; exact hs u hu.symm
  have h_step_3066 : ∀ x ∈ Finset.univ.image (MeasureZmodNs78.aux_decl_114 ν v), |(x : ℝ)| ≤ H := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, -, rfl⟩ := hx
    induction u using Fin.lastCases with
    | last =>
      rw [MeasureZmodNs78.aux_eq_lem_1384]
      rcases aux_sym_6589 with h | h <;> rw [h] <;> norm_num <;> linarith
    | cast u => rw [MeasureZmodNs78.aux_eq_lem_9171]; exact h_step_11153 u
  have hcard : (((Finset.univ.image (MeasureZmodNs78.aux_decl_114 ν v)).card : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := by
    have h1 : (Finset.univ.image (MeasureZmodNs78.aux_decl_114 ν v)).card ≤ k + 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 : ((Finset.univ.image (MeasureZmodNs78.aux_decl_114 ν v)).card : ℝ) ≤ k + 1 := by exact_mod_cast h1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine AuxNs26.AuxNs6603.mono ω (zmod_log_lem ω h_step_6656 h_step_3066 hsN h_step_53213)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard h_step_46413) hΛ.le)
    fun P _ hP => ⟨fun a b hab => h_step_22502 ?_, fun u hu => hs u ?_⟩
  · exact hP (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))) hab
  · exact (hP (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))) hu.symm)

theorem aux_lem_12693 {T σ' lo aux_sym_7584 S a P X : ℝ} (hT : 100 ≤ T) (h_step_41279 : 0 ≤ σ') (h_step_54627 : 0 ≤ lo) (hlo : lo ≤ σ' * T / 4)
    (hsn : aux_sym_7584 ≤ T) (hS : S ≤ 4 * T ^ 2) (ha : a ≤ 6 * T ^ 2) (h_step_31342 : σ' * T * T ^ 4 ≤ X ^ 3)
    (h_step_30169 : 0 ≤ aux_sym_7584) (h_step_41736 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ P) :
    8 * aux_sym_7584 * (σ' * S + lo * a) ≤ P := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_8407 := mul_le_mul_of_nonneg_left hS h_step_41279
  have aux_sym_6691 := mul_le_mul_of_nonneg_left ha h_step_54627
  have aux_sym_5404 := mul_le_mul_of_nonneg_right hlo (show (0 : ℝ) ≤ 6 * T ^ 2 by positivity)
  have hI : σ' * S + lo * a ≤ 2 * (σ' * T ^ 3) := by
    have h5 : 0 ≤ σ' * T ^ 2 := by positivity
    have aux_sym_6595 : σ' * T ^ 3 = T * (σ' * T ^ 2) := by ring
    have aux_sym_8197 : σ' * T / 4 * (6 * T ^ 2) = 3 / 2 * (σ' * T ^ 3) := by ring
    have aux_sym_10106 := mul_le_mul_of_nonneg_right hT h5
    nlinarith only [aux_sym_8407, aux_sym_6691, aux_sym_5404, h5, aux_sym_6595, aux_sym_8197, aux_sym_10106]
  have hS0 : 0 ≤ 2 * (σ' * T ^ 3) := by positivity
  have c1 := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 8 * aux_sym_7584)
  have c2 := mul_le_mul_of_nonneg_right (show 8 * aux_sym_7584 ≤ 8 * T by linarith) hS0
  refine c1.trans (c2.trans (h_step_41736 _ (by positivity) ?_))
  have h5 : 0 ≤ σ' * T ^ 4 := by positivity
  have aux_sym_755 : σ' * T * T ^ 4 = T * (σ' * T ^ 4) := by ring
  have aux_sym_8197 : 2 * (8 * T * (2 * (σ' * T ^ 3))) = 32 * (σ' * T ^ 4) := by ring
  have aux_sym_10106 := mul_le_mul_of_nonneg_right hT h5
  nlinarith only [aux_sym_755, aux_sym_8197, h5, aux_sym_10106, h_step_31342]

end aux_sym_10207.AuxNs124.ZmodLogNs5

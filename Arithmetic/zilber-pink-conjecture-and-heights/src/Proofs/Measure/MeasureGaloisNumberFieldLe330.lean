module
public import Proofs.Measure.MeasureGaloisNumberFieldLe397
public import Proofs.Measure.MeasureGaloisNumberField375
import Proofs.Measure.MeasureGaloisNumberFieldEq156
import Proofs.Measure.MeasureGaloisNumberFieldLe407

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs184

theorem aux_le_lem_5976 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (aux_sym_9143 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel aux_sym_9143]

end MeasureGaloisNs184

open MeasureGaloisNs184

theorem AuxNs1686.dist_log_le_lem_8 (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {k : ℕ}
    (hk : (k : ℝ) ≤ G) {σ : ℝ} (hσ : 1 ≤ σ) (h_step_23319 : σ ≤ S) (π π' : Fin k → aux_sym_1917 aux_sym_247)
    (hπ : ∀ v, (π v).AuxNs392 ∧ (π' v).AuxNs392) (hn : ∀ v, aux_sym_2804 (w.W.F (π v)) ≤ σ ∧ aux_sym_2804 (w.W.F (π' v)) ≤ σ)
    {u : w.W.M.F} {R B : ℝ} (hu : w.IsRat u R B) (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.W.M.F,
      (∀ v, w.IsRat (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 2 * w.aux_sym_9065 * (σ + 1) + 40 * w.aux_sym_9065 * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) *
            Real.log G) ∧
        AuxNs751 (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.AuxNs6603 (2 * k * G⁻¹ ^ 2) fun P => ∀ v,
        dist (w.aux_sym_27 P (y v)) ((w.aux_sym_27 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨⟨hS, h_step_50900, h_step_46111, hΛ⟩, hω, h_step_25428⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_13127 : w.aux_sym_9065 ≤ S := by
    rcases le_or_gt w.aux_sym_9065 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans h_step_25428
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have aux_sym_4939 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_step_50900
  have h_step_41509 : (0 : ℝ) < G := by linarith
  have aux_sym_7803 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_46413 : 0 ≤ Real.log G := Real.log_nonneg aux_sym_4939
  have h_step_39578 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have h_step_41279 : (0 : ℝ) < σ := by linarith
  have h_step_34892 : 10 ^ 7 * S ^ 6 ≤ G := (aux_le_lem_5976 (C := 10 ^ 7) hS (k := 6) (m := 50) (by norm_num)
    (by norm_num)).trans h_step_50900
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
  have aux_sym_6639 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
  have aux_sym_2784 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have aux_sym_4548 : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  have aux_sym_10652 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  set δ : ℝ := G⁻¹ ^ 2 with h_step_52427
  have aux_sym_6035 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (inv_nonneg.2 h_step_41509.le) (inv_le_one_of_one_le₀ aux_sym_4939)
  have h_step_2080 : 1 / G ^ 2 ≤ δ := by rw [h_step_52427, inv_pow, one_div]
  have h_step_298 : 100 ≤ G ^ 2 := by nlinarith [h_step_34892, aux_sym_7803]
  have h_step_52029 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ aux_sym_4939 (by norm_num)).trans hΛ
  set aux_sym_899 : ℝ := Real.log (σ * G ^ 2) with h_step_3799
  have h_step_5667 : Real.log (σ / δ) = aux_sym_899 := by rw [h_step_52427, inv_pow, div_inv_eq_mul]
  have h_step_9794 : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ aux_sym_4939)
  have h_step_14704 : 0 ≤ aux_sym_899 := Real.log_nonneg h_step_9794
  have h_step_8232 : aux_sym_899 ≤ 3 * S := by
    rw [h_step_3799, Real.log_mul h_step_41279.ne' (by positivity), Real.log_pow]
    have : Real.log σ ≤ Real.log S := Real.log_le_log h_step_41279 h_step_23319
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + aux_sym_899) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + aux_sym_899) ≤ S * (1 + 3 * S) := mul_le_mul h_step_23319 (by linarith) (by linarith) hS0.le
    have he : r = 20 * (σ * (1 + aux_sym_899)) := by rw [hr]; ring
    have aux_sym_7719 : S * (1 + 3 * S) = S + 3 * S ^ 2 := by ring
    linarith
  have h_step_11388 : Real.log (G ^ 2) = 2 * Real.log G := by rw [Real.log_pow]; push_cast; ring
  choose p hp using fun v => dist_log_le_lem_31 w (hπ v).1 hσ aux_sym_6035 hδ1 (hn v).1
  choose p' hp' using fun v => dist_log_le_lem_31 w (hπ v).2 hσ aux_sym_6035 hδ1 (hn v).2
  simp only [h_step_5667] at hp hp'
  have h_step_50127 : R ≤ G ^ 2 := by linarith
  have h_step_43169 : r ≤ G ^ 2 := by linarith
  have h_step_27561 : B ≤ G ^ 2 := hB.trans aux_sym_7803
  have h_step_2206 : w.aux_sym_9065 * (σ + 1) ≤ G := by
    have h1 : w.aux_sym_9065 * (σ + 1) ≤ S * (σ + 1) := mul_le_mul_of_nonneg_right h_step_13127 (by linarith)
    have h2 : S * (σ + 1) ≤ 2 * S ^ 2 := by nlinarith
    linarith
  have h_step_13824 : w.aux_sym_9065 * (σ + 1) ≤ G ^ 2 := h_step_2206.trans aux_sym_7803
  have h_step_4055 : w.aux_sym_9065 ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v =>
    dist_log_le_lem_27 w ω hω h_step_298 h_step_4055 h_step_2080 hδ1 h_step_50127 h_step_43169 h_step_27561 h_step_13824 h_step_52029 hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + w.aux_sym_9065 * (σ + 1) + 10 * w.aux_sym_9065 * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [h_step_11388]
    have aux_sym_446 : 0 ≤ w.aux_sym_9065 * Real.log G := mul_nonneg hc0 h_step_46413
    have h0 : w.aux_sym_9065 * Real.log G ≤ S * S := mul_le_mul h_step_13127 h_step_46111 h_step_46413 hS0.le
    have h1 : w.aux_sym_9065 * Real.log G * (R + r + 1) ≤ w.aux_sym_9065 * Real.log G * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_left (by linarith) aux_sym_446
    have h_step_48525 : w.aux_sym_9065 * Real.log G * (82 * S ^ 6) ≤ S * S * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    have h2 : 20 * (S * S * (82 * S ^ 6)) ≤ G := by
      have e : 20 * (S * S * (82 * S ^ 6)) = 1640 * S ^ 8 := by ring
      rw [e]
      exact (aux_le_lem_5976 (C := 1640) hS (k := 8) (m := 50) (by norm_num) (by norm_num)).trans h_step_50900
    have e : 10 * w.aux_sym_9065 * (R + r + 1) * (2 * Real.log G) = 20 * (w.aux_sym_9065 * Real.log G * (R + r + 1)) := by ring
    have aux_sym_7114 : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v =>
    dist_log_le_lem_27 w ω hω h_step_298 h_step_4055 h_step_2080 hδ1 hR₁ h_step_43169 hB₁ h_step_13824 h_step_52029 (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v => ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [h_step_11388]
    have e : B + 2 * w.aux_sym_9065 * (σ + 1) + 40 * w.aux_sym_9065 * (R + (40 * σ * (1 + aux_sym_899) + 4) + 1) * Real.log G -
        (B + w.aux_sym_9065 * (σ + 1) + 10 * w.aux_sym_9065 * (R + r + 1) * (2 * Real.log G) + w.aux_sym_9065 * (σ + 1) +
          10 * w.aux_sym_9065 * (R + r + δ + r + 1) * (2 * Real.log G)) =
          20 * (w.aux_sym_9065 * Real.log G * (r + 8 - δ)) := by
      rw [hr]; ring
    have := mul_nonneg (mul_nonneg hc0 h_step_46413) (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have aux_sym_6589 : ∀ v, ω.AuxNs6603 (δ + δ) fun P =>
        (dist (w.aux_sym_27 P (w₂ v)) (w.aux_sym_27 P (w₁ v) ⊞₂ w.aux_sym_27 P (p' v)) ≤ δ ∧
          dist (w₁ v) (p' v) ≤ dist (w.aux_sym_27 P (w₁ v)) (w.aux_sym_27 P (p' v)) + δ) ∧
        (dist (w.aux_sym_27 P (w₁ v)) (w.aux_sym_27 P u ⊞₂ w.aux_sym_27 P (p v)) ≤ δ ∧
          dist u (p v) ≤ dist (w.aux_sym_27 P u) (w.aux_sym_27 P (p v)) + δ) :=
      fun v => AuxNs26.AuxNs6603.aux_decl_400 ω (hw₂ v).2.2.2 (hw₁ v).2.2.2
    have aux_sym_3246 := AuxNs26.mem_of_finset_lem_74 ω Finset.univ (fun _ => δ + δ) _ fun v _ => aux_sym_6589 v
    refine AuxNs26.AuxNs6603.mono ω aux_sym_3246 ?_ fun P h_step_32314 hQ v => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by rw [h_step_52427]; ring)
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have h_step_7867 : P ∈ w.aux_sym_5458 := hω (Finset.mem_coe.2 h_step_32314)
      have hpP := (hp v).2.2 P h_step_7867
      have h_step_55927 := (hp' v).2.2 P h_step_7867
      have hmid : dist (w.aux_sym_27 P u ⊞₂ w.aux_sym_27 P (p v)) (w.aux_sym_27 P u ⊞₂ (w.A.res P).F (π v)) ≤ δ := by
        have := aux_sym_10020.dist_lem_19 (w.aux_sym_27 P u) (w.aux_sym_27 P (p v)) (w.aux_sym_27 P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP
      calc dist (w.aux_sym_27 P (w₂ v)) ((w.aux_sym_27 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.aux_sym_27 P (w₂ v)) (w.aux_sym_27 P (w₁ v) ⊞₂ w.aux_sym_27 P (p' v)) +
              dist (w.aux_sym_27 P (w₁ v) ⊞₂ w.aux_sym_27 P (p' v))
                ((w.aux_sym_27 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.aux_sym_27 P (w₁ v)) (w.aux_sym_27 P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.aux_sym_27 P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (aux_sym_10020.dist_lem_19 _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ hmid)
        _ = 4 * G⁻¹ ^ 2 := by rw [h_step_52427]; ring

end aux_sym_9833.Field.AuxNs305

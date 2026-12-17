module
public import Proofs.Measure.MeasureDistNnreal21
public import Proofs.Measure.MeasureZmodDist67
import Proofs.Measure.MeasureDistLogLe24
import Proofs.Measure.MeasureDistExpLe6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs1832

theorem aux_le_lem_5976 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (aux_sym_9143 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel aux_sym_9143]

end AuxNs1832

open AuxNs1832

theorem AuxNs1686.dist_log_le_lem_8 (w : AuxNs1686) {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {k : ℕ} (hk : (k : ℝ) ≤ G)
    {σ : ℝ} (hσ : 1 ≤ σ) (h_step_23319 : σ ≤ S) (π π' : Fin k → aux_sym_1917 aux_sym_247) (hπ : ∀ v, (π v).AuxNs392 ∧ (π' v).AuxNs392)
    (hn : ∀ v, aux_sym_2804 (w.A.F (π v)) ≤ σ ∧ aux_sym_2804 (w.A.F (π' v)) ≤ σ) {u : w.A.M.F} {R B : ℝ} (hu : IsRat w.d u R B)
    (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.A.M.F,
      (∀ v, IsRat w.d (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) * Real.log G) ∧
        AuxNs751 (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.AuxNs6603 (2 * k * G⁻¹ ^ 2) fun P => ∀ v,
        dist (w.A.auxDef_6224 P (y v)) ((w.A.auxDef_6224 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨hS, h_step_50900, h_step_46111, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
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
  have h_step_27874 : 0 ≤ S ^ 6 := by positivity
  have h_step_298 : 100 ≤ G ^ 2 := by nlinarith [h_step_34892, aux_sym_7803]
  have h_step_52029 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ aux_sym_4939 (by norm_num)).trans hΛ
  set L : ℝ := Real.log (σ * G ^ 2) with hL
  have h_step_5667 : Real.log (σ / δ) = L := by rw [h_step_52427, inv_pow, div_inv_eq_mul]
  have h_step_9794 : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ aux_sym_4939)
  have h_step_14704 : 0 ≤ L := Real.log_nonneg h_step_9794
  have h_step_8232 : L ≤ 3 * S := by
    rw [hL, Real.log_mul h_step_41279.ne' (by positivity), Real.log_pow]
    have : Real.log σ ≤ Real.log S := Real.log_le_log h_step_41279 h_step_23319
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + L) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + L) ≤ S * (1 + 3 * S) := mul_le_mul h_step_23319 (by linarith) (by linarith) hS0.le
    have he : r = 20 * (σ * (1 + L)) := by rw [hr]; ring
    have aux_sym_7719 : S * (1 + 3 * S) = S + 3 * S ^ 2 := by ring
    linarith
  have h_step_11388 : Real.log (G ^ 2) = 2 * Real.log G := by rw [Real.log_pow]; push_cast; ring
  choose p hp using fun v => dist_log_le_lem_31 w.aux_sym_8186 (hπ v).1 hσ aux_sym_6035 hδ1 (hn v).1
  choose p' hp' using fun v => dist_log_le_lem_31 w.aux_sym_8186 (hπ v).2 hσ aux_sym_6035 hδ1 (hn v).2
  simp only [h_step_5667] at hp hp'
  have h_step_50127 : R ≤ G ^ 2 := by linarith
  have h_step_43169 : r ≤ G ^ 2 := by linarith
  have h_step_27561 : B ≤ G ^ 2 := hB.trans aux_sym_7803
  have h_step_43081 : 2000 * (σ + 1) ≤ G := by linarith
  have h_step_13824 : 2000 * (σ + 1) ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v =>
    dist_log_le_lem_27 w.aux_sym_8186 ω h_step_298 h_step_2080 hδ1 h_step_50127 h_step_43169 h_step_27561 h_step_13824 h_step_52029 hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + 2000 * (σ + 1) + 10 ^ 4 * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [h_step_11388]
    have h1 : 10 ^ 4 * (R + r + 1) * (2 * Real.log G) ≤ 10 ^ 4 * (82 * S ^ 6) * (2 * S) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : 10 ^ 4 * (82 * S ^ 6) * (2 * S) ≤ 2 * 10 ^ 6 * S ^ 7 := by
      have : 10 ^ 4 * (82 * S ^ 6) * (2 * S) = 1640000 * S ^ 7 := by ring
      have : 0 ≤ S ^ 7 := by positivity
      linarith
    have h3 : 2 * 10 ^ 6 * S ^ 7 ≤ G := (aux_le_lem_5976 (C := 2 * 10 ^ 6) hS (k := 7) (m := 50) (by norm_num)
      (by norm_num)).trans h_step_50900
    have aux_sym_7114 : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v =>
    dist_log_le_lem_27 w.aux_sym_8186 ω h_step_298 h_step_2080 hδ1 hR₁ h_step_43169 hB₁ h_step_13824 h_step_52029 (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v => ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [h_step_11388]
    have e : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (R + (40 * σ * (1 + L) + 4) + 1) * Real.log G -
        (B + 2000 * (σ + 1) + 10 ^ 4 * (R + r + 1) * (2 * Real.log G) + 2000 * (σ + 1) +
          10 ^ 4 * (R + r + δ + r + 1) * (2 * Real.log G)) = 2 * 10 ^ 4 * (Real.log G * (r + 8 - δ)) := by
      rw [hr]; ring
    have := mul_nonneg h_step_46413 (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have aux_sym_6589 : ∀ v, ω.AuxNs6603 (δ + δ) fun P =>
        (dist (w.A.auxDef_6224 P (w₂ v)) (w.A.auxDef_6224 P (w₁ v) ⊞₂ w.A.auxDef_6224 P (p' v)) ≤ δ ∧
          dist (w₁ v) (p' v) ≤ dist (w.A.auxDef_6224 P (w₁ v)) (w.A.auxDef_6224 P (p' v)) + δ) ∧
        (dist (w.A.auxDef_6224 P (w₁ v)) (w.A.auxDef_6224 P u ⊞₂ w.A.auxDef_6224 P (p v)) ≤ δ ∧
          dist u (p v) ≤ dist (w.A.auxDef_6224 P u) (w.A.auxDef_6224 P (p v)) + δ) :=
      fun v => AuxNs26.AuxNs6603.aux_decl_400 ω (hw₂ v).2.2.2 (hw₁ v).2.2.2
    have aux_sym_3246 := AuxNs26.mem_of_finset_lem_74 ω Finset.univ (fun _ => δ + δ) _ fun v _ => aux_sym_6589 v
    refine AuxNs26.AuxNs6603.mono ω aux_sym_3246 ?_ fun P _ hQ v => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by rw [h_step_52427]; ring)
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have hpP := (hp v).2.2 P
      have h_step_55927 := (hp' v).2.2 P
      have hmid : dist (w.A.auxDef_6224 P u ⊞₂ w.A.auxDef_6224 P (p v)) (w.A.auxDef_6224 P u ⊞₂ (w.A.res P).F (π v)) ≤ δ := by
        have := aux_sym_10020.dist_lem_19 (w.A.auxDef_6224 P u) (w.A.auxDef_6224 P (p v)) (w.A.auxDef_6224 P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP
      calc dist (w.A.auxDef_6224 P (w₂ v)) ((w.A.auxDef_6224 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.A.auxDef_6224 P (w₂ v)) (w.A.auxDef_6224 P (w₁ v) ⊞₂ w.A.auxDef_6224 P (p' v)) +
              dist (w.A.auxDef_6224 P (w₁ v) ⊞₂ w.A.auxDef_6224 P (p' v))
                ((w.A.auxDef_6224 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.A.auxDef_6224 P (w₁ v)) (w.A.auxDef_6224 P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.A.auxDef_6224 P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (aux_sym_10020.dist_lem_19 _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ hmid)
        _ = 4 * G⁻¹ ^ 2 := by rw [h_step_52427]; ring

end aux_sym_9833

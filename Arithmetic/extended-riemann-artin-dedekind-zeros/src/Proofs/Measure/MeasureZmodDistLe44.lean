module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod22
public import Proofs.Metric.DistSqrtNnrealLe
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Metric.DistNnrealFinset18
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.ZMod.ZmodLogSqrtLe
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.General.LogSqrtLe6
public import Proofs.Measure.MeasureZmodDistLe25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.AuxNs4919

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (w : aux_sym_9833.AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem zmod_dist_le_of_nnreal_lem_3 {sc : AuxStruct286} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) {X : ∀ α, aux_sym_1797 → ZMod (q α)} (hX : AuxNs2909 fun ω α => X α ω)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) :
    sc.ω.AuxNs6603 (1 / 8) fun P =>
      ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω α => E α ω) →
        (∀ α, aux_sym_297 (fun ω => E α ω ≠ aux_sym_4713 _ (aux_sym_1850 (X α)) ω) ≤ sc.τ) →
        dist (w.A.auxDef_6224 P (w.nnrealFinsetDef J X)) (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E α)) ≤
          22 * Fintype.card σ * sc.e := by
  classical
  set N := Fintype.card σ with h_step_11421
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have he : 0 < sc.e := sc.aux_sym_1729
  have h_step_14050 : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
  have he1 : sc.e ≤ 1 / 100 := h_step_14050.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans h_step_41943
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.aux_lem_2689 sc.ω (Q := fun _ => True)
      fun _ _ => trivial) (by norm_num) ?_
    intro P _ _ E _ _
    have h_step_40577 : w.nnrealFinsetDef J X = 0 := by
      unfold AuxNs1686.nnrealFinsetDef aux_sym_4518
      simp [Finset.univ_eq_empty]
    have aux_sym_9176 : (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E α)) = 0 := by
      unfold aux_sym_4518
      simp [Finset.univ_eq_empty]
    have aux_sym_6804 : (N : ℝ) = 0 := by simp [h_step_11421, Fintype.card_eq_zero]
    rw [h_step_40577, aux_sym_9176, aux_sym_6804]
    have h1 : dist (w.A.auxDef_6224 P 0) 0 = aux_sym_2804 (w.A.auxDef_6224 P 0) := rfl
    have h2 : aux_sym_2804 (0 : w.A.M.F) = dist (0 : w.A.M.F) 0 := rfl
    rw [h1, aux_sym_279.aux_eq_lem_7953, h2, dist_self]
    norm_num
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have h_step_47568 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_step_14050 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have h_step_41074 : 10 * (N : ℝ) ≤ sc.G := hN.trans h_step_41943
  have h_step_6166 : ∀ α, AuxNs2909 (X α) := of_zmod_lem_169 hX
  obtain ⟨-, hcomm⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_step_6166 α)) (fun α _ => (J α).approx _ (h_step_6166 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (log_le_lem_64 hG he he1 hN1 h_step_41074 sc.fld_1990)
  simp only [one_smul] at hcomm
  have h_step_33781 : sc.ω.AuxNs6603 (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 (X α)) →
        dist (w.A.auxDef_6224 P ((J α).Y (X α))) (w.aux_decl_194 P sc.n (a α) E) ≤ sc.e :=
    AuxNs26.mem_of_finset_lem_74 sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 (X α)) →
        dist (w.A.auxDef_6224 P ((J α).Y (X α))) (w.aux_decl_194 P sc.n (a α) E) ≤ sc.e)
      fun α _ => (J α).names (X α) (h_step_6166 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_11421] at h_step_33781
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω h_step_33781 hcomm) (by linarith) ?_
  rintro P - ⟨h_step_43576, hPc⟩ E h_step_50981 h_step_42209
  set C := aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E α) with h_step_18410
  set aux_sym_7489 := aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J α).Y (X α)) with h_step_7769
  have aux_sym_8794 : dist C aux_sym_7489 ≤ N * sc.e := by
    have h1 := aux_sym_10207.AuxNs4150.dist_sum_le_of_finset_lem_3 Finset.univ
      (fun α => w.aux_decl_194 P sc.n (a α) (E α)) (fun α => w.A.auxDef_6224 P ((J α).Y (X α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.aux_decl_194 P sc.n (a α) (E α)) (w.A.auxDef_6224 P ((J α).Y (X α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact h_step_43576 α hα (E α) ⟨of_zmod_lem_169 h_step_50981 α, h_step_42209 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_11421] at h2
    linarith only [h1, h2]
  have h_step_26370 : dist aux_sym_7489 (w.A.auxDef_6224 P (w.nnrealFinsetDef J X)) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have t := dist_triangle (w.A.auxDef_6224 P (w.nnrealFinsetDef J X)) aux_sym_7489 C
  rw [dist_comm (w.A.auxDef_6224 P (w.nnrealFinsetDef J X)) aux_sym_7489, dist_comm aux_sym_7489 C] at t
  linarith only [t, aux_sym_8794, h_step_26370, h_step_47568, he]

end aux_sym_10207.AuxNs204.AuxNs4919

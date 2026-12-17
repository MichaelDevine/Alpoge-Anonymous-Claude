module

public import Proofs.MvPolynomial.MvpolyIdealPrime4
import Proofs.WittVector.WittMvpolyPrimeLe
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem aux_le_lem_9422 (x y : ℤ) : aux_sym_5167.aux_sym_17 (x * y) ≤ aux_sym_5167.aux_sym_17 x + aux_sym_5167.aux_sym_17 y := by
  unfold aux_sym_5167.aux_sym_17
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem aux_lem_29872 {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : AuxNs426 ι} {s s' : ℕ} (h : V.AuxNs597 s) (hs : s ≤ s') : V.AuxNs597 s' := by
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  exact ⟨h.1.trans hs, fun i => ⟨(h.2.1 i).1.trans hs, fun a => ((h.2.1 i).2 a).trans hz⟩,
    h.2.2.1.trans hs, fun a => (h.2.2.2 a).trans hz⟩

theorem aux_lem_12143 : auxDef_9126 := by
  intro aux_sym_5986 J₀ hT hL ι κ _ _ _ ρ D N k n hρ h_step_44953 h_step_55976 hk h_step_47642 J z τ u γ M aux_sym_5952 hz h_step_54577 hzu hγ hM
    h_step_39252 h_step_47385 H
  have hDz : eval z D ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at h_step_39252
    exact hM h_step_39252
  obtain ⟨V, hVs, h_step_46993, h_step_18818, h_step_43438⟩ := hT ι κ ρ D N hρ h_step_44953 h_step_55976 z h_step_54577 hDz
  set s := aux_sym_5986 N with hs
  have h_step_32733 : V.AuxNs597 (s + N + 1) := aux_lem_29872 hVs (by omega)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h_step_16030 : (auxDef_1774 aux_sym_5986 J₀ N n : ℝ) = J₀ (s + N + 1) n + 8 * ((s : ℝ) + 1) ^ 2 := by
    simp [auxDef_1774, hs]
  have h_step_52073 : (0 : ℝ) ≤ J₀ (s + N + 1) n := Nat.cast_nonneg _
  have hJ₀ : (J₀ (s + N + 1) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((s : ℝ) + 1) ^ 2 := by positivity
    linarith
  have h_step_666 : 8 * ((s : ℝ) + 1) ^ 2 ≤ J := by linarith
  have h_step_35628 : 0 ≤ J := le_trans (by positivity) h_step_666
  have hzJ : ∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 h_step_35628
    linarith [(hz l).1]
  have h_step_40255 : aux_sym_5167.aux_sym_17 (eval z V.Δ) ≤ s * J := by
    have h := WittMvpolyNs12.eval_le_of_mvpoly_lem_2 V.Δ z (J / 8) (by linarith) hzJ
    have aux_sym_5417 := WittMvpolyNs12.log_coeff_le_of_mvpoly_lem_2 V.Δ s hVs.1 hVs.2.2.1 hVs.2.2.2
    have aux_sym_8921 : (V.Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast hVs.2.2.1
    have e1 : (V.Δ.totalDegree : ℝ) * (J / 8) ≤ s * (J / 8) :=
      mul_le_mul_of_nonneg_right aux_sym_8921 (by linarith)
    have e2 : (s : ℝ) * (s + 1) ≤ s * (J / 8) := by
      apply mul_le_mul_of_nonneg_left _ hs0
      nlinarith
    nlinarith
  set k' := k + s with hk'
  set M' := M * eval z V.Δ with hM'
  have h_step_36978 : (k' : ℝ) = k + s := by rw [hk']; push_cast; ring
  have h_step_53535 : aux_sym_5167.aux_sym_17 M' ≤ (k' : ℝ) * J := by
    have := aux_le_lem_9422 M (eval z V.Δ)
    rw [h_step_36978]
    nlinarith
  have hτ : ∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l =>
    ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  refine hL ι V (s + N + 1) k' n h_step_32733 (by omega) (by omega) J z τ u γ M' hJ₀ hτ h_step_46993 hzu hγ
    (mul_ne_zero hM h_step_18818) (dvd_mul_left _ _) h_step_53535 ?_
  intro p _ hp h_step_35189
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have h_step_41104 : ¬ (p : ℤ) ∣ M := fun h => h_step_35189 (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, h_step_14665, hPz, hPR⟩ := H p hkp h_step_41104
  have h_step_3248 : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨P, R, WittMvpolyNs12.aux_sym_6652 h_step_3248 hP1, WittMvpolyNs12.aux_sym_6652 h_step_3248 hR1, h_step_14665, hPz,
    ?_⟩
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  obtain ⟨h_step_54247, hxu⟩ := hx
  have h_step_46145 : IsUnit (aeval x V.Δ) := WittVector.isUnit_of_coeff_zero_ne_zero _ hxu.ne_zero
  obtain ⟨h_step_55826, h_step_14152⟩ := h_step_43438 (WittVector p S) x h_step_54247 h_step_46145
  exact hPR S x h_step_55826 (h_step_14152.map (WittVector.constantCoeff (p := p) (R := S)))

end aux_sym_5167.aux_sym_6953

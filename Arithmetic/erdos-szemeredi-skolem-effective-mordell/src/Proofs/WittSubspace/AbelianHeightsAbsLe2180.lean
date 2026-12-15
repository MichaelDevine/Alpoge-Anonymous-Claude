module

public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyTotPart2
import Proofs.WittSubspace.WittSubspaceNs510LogSuppLe
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem abs_le_lem_2180 (x y : ℤ) : Arithmetic2.artinGaloisDef (x * y) ≤ Arithmetic2.artinGaloisDef x + Arithmetic2.artinGaloisDef y := by
  unfold Arithmetic2.artinGaloisDef
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem witt_subspace_prop_lem_916 {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : WittSubspaceNs72 ι} {s s' : ℕ} (h : V.AbelianHeightsNs38 s) (hs : s ≤ s') : V.AbelianHeightsNs38 s' := by
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  exact ⟨h.1.trans hs, fun i => ⟨(h.2.1 i).1.trans hs, fun a => ((h.2.1 i).2 a).trans hz⟩,
    h.2.2.1.trans hs, fun a => (h.2.2.2 a).trans hz⟩

theorem witt_subspace_ne_zero_lem_104 : IsPolynomialRingsEqPred1064 := by
  intro IsPrimeAbsMemPred J₀ hT hL ι κ _ _ _ ρ D N k n hρ h_tot_deg_le_hyp_78 h_step_hyp_63198 hk h_le_hyp_13218 J z τ u γ M matrix_eq_zero_lem_168 hz h_step_hyp_61674 hzu hγ hM
    h_step_hyp_44440 h_step_hyp_53524 H
  have hDz : eval z D ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at h_step_hyp_44440
    exact hM h_step_hyp_44440
  obtain ⟨V, hVs, h_step_hyp_53082, h_ne_zero_hyp_644, h_step_hyp_49104⟩ := hT ι κ ρ D N hρ h_tot_deg_le_hyp_78 h_step_hyp_63198 z h_step_hyp_61674 hDz
  set s := IsPrimeAbsMemPred N with hs
  have h_step_hyp_37052 : V.AbelianHeightsNs38 (s + N + 1) := witt_subspace_prop_lem_916 hVs (by omega)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h_finrank_le_hyp_52 : (polynomialRingsDef_164 IsPrimeAbsMemPred J₀ N n : ℝ) = J₀ (s + N + 1) n + 8 * ((s : ℝ) + 1) ^ 2 := by
    simp [polynomialRingsDef_164, hs]
  have h_ne_hyp_426 : (0 : ℝ) ≤ J₀ (s + N + 1) n := Nat.cast_nonneg _
  have hJ₀ : (J₀ (s + N + 1) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((s : ℝ) + 1) ^ 2 := by positivity
    linarith
  have h_step_hyp_806 : 8 * ((s : ℝ) + 1) ^ 2 ≤ J := by linarith
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (by positivity) h_step_hyp_806
  have hzJ : ∀ l, Arithmetic2.artinGaloisDef (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 h_lt_hyp_1466
    linarith [(hz l).1]
  have h_step_hyp_45600 : Arithmetic2.artinGaloisDef (eval z V.Δ) ≤ s * J := by
    have h := WittSubspaceNs510.log_supp_le_of_mvpoly_poly_lem_4 V.Δ z (J / 8) (by linarith) hzJ
    have diff_on_diff_exists_lem_8 := WittSubspaceNs510.log_supp_le_of_mvpoly_poly_lem_2 V.Δ s hVs.1 hVs.2.2.1 hVs.2.2.2
    have IsPolyCoeffNatDegLePred6 : (V.Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast hVs.2.2.1
    have e1 : (V.Δ.totalDegree : ℝ) * (J / 8) ≤ s * (J / 8) :=
      mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 (by linarith)
    have e2 : (s : ℝ) * (s + 1) ≤ s * (J / 8) := by
      apply mul_le_mul_of_nonneg_left _ hs0
      nlinarith
    nlinarith
  set k' := k + s with hk'
  set M' := M * eval z V.Δ with hM'
  have h_eq_hyp_6420 : (k' : ℝ) = k + s := by rw [hk']; push_cast; ring
  have h_le_hyp_14772 : Arithmetic2.artinGaloisDef M' ≤ (k' : ℝ) * J := by
    have := abs_le_lem_2180 M (eval z V.Δ)
    rw [h_eq_hyp_6420]
    nlinarith
  have hτ : ∀ l, Arithmetic2.artinGaloisDef (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l =>
    ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  refine hL ι V (s + N + 1) k' n h_step_hyp_37052 (by omega) (by omega) J z τ u γ M' hJ₀ hτ h_step_hyp_53082 hzu hγ
    (mul_ne_zero hM h_ne_zero_hyp_644) (dvd_mul_left _ _) h_le_hyp_14772 ?_
  intro p _ hp h_not_hyp_138
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have h_not_hyp_164 : ¬ (p : ℤ) ∣ M := fun h => h_not_hyp_138 (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, h_mem_hyp_1184, hPz, hPR⟩ := H p hkp h_not_hyp_164
  have h_le_hyp_916 : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨P, R, WittSubspaceNs510.witt_subspace_mem_lem_394 h_le_hyp_916 hP1, WittSubspaceNs510.witt_subspace_mem_lem_394 h_le_hyp_916 hR1, h_mem_hyp_1184, hPz,
    ?_⟩
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  obtain ⟨h_step_hyp_61310, hxu⟩ := hx
  have h_step_hyp_52116 : IsUnit (aeval x V.Δ) := WittVector.isUnit_of_coeff_zero_ne_zero _ hxu.ne_zero
  obtain ⟨h_step_hyp_63056, h_coeff_ne_zero_hyp_14⟩ := h_step_hyp_49104 (WittVector p S) x h_step_hyp_61310 h_step_hyp_52116
  exact hPR S x h_step_hyp_63056 (h_coeff_ne_zero_hyp_14.map (WittVector.constantCoeff (p := p) (R := S)))

end Arithmetic2.AbelianHeights

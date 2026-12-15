import Proofs.PolynomialRings.WittSubspaceNs908AbsMvpolyPoly

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial ConstantTuple

theorem polynomial_rings_prop_lem_612 (h1 : SchemesCurvesNs34) (h_step_hyp_19634 : FinrankPrimeStruct20) (h1f : PrimeStruct64) (h2 : ArtinGaloisNs674) (h_step_hyp_14544 : CardStruct128) (h_step_hyp_35854 : CardSumStruct16) (h_step_hyp_55094 : MvpolyPolyLogStruct6) (h_eq_hyp_32 : CoreArithmeticNs2540)
    (h_step_hyp_48100 : IsMvpolyPolyPrimeLePred54) (h_step_hyp_9214 : IsMvpolyPolyPrimeLePred44) (h_step_hyp_13094 : IsLogLePred80) (hT : PolynomialRingsStruct70) (hV : IsMvpolyPolyCardLePred24) (hR : MvpolyPolyPrimeStruct52) : IsPolynomialRingsEqPred498 := by
  intro F hF ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M matrix_eq_zero_lem_168 hτ matrix_linear_eq_lem_8968 hM h_matrix_hyp_10
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := h_step_hyp_14544 ι κ φ n s k hι hκ hφ hn hnk hs
  have h_le_hyp_12350 : 1 ≤ constantSizeC k := le_trans schemes_curves_mem_lem_272 hk.le
  have h_lt_hyp_600 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_le_hyp_12350) matrix_eq_zero_lem_168
  obtain ⟨x, hA, hG, -⟩ := h_step_hyp_35854 ι φ s k hι hφ schemes_curves_mem_lem_272 hs g τ γ (fun j f => artinGaloisDef (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((matrix_linear_eq_lem_8968 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_lt_hyp_600.le, by
      rw [div_le_iff₀ h_lt_hyp_600]; linarith [((matrix_linear_eq_lem_8968 j hj).1 f).2.2.2]⟩, (matrix_linear_eq_lem_8968 j hj).2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2⟩)
  have hM' : artinGaloisDef M ≤ ((polynomialRingsDef_1060 ι κ φ n s k x).k : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_lt_hyp_600.le)
  have h_lt_hyp_1466 : ((F (polynomialRingsDef_1060 ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ matrix_eq_zero_lem_168
    exact_mod_cast (show F (constantSizeC k) ≤ constantC F k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_hyp_12350))
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := hF _ (hwf x) (hT ι κ φ n s k x schemes_curves_mem_lem_272) J h_lt_hyp_1466 M hM hM'
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, ?_⟩
  intro y e ρ h_step_hyp_28484 hρ h_step_hyp_18680
  obtain ⟨p, hp, N, h_step_hyp_3920, hkp, h_le_hyp_13218, prop_fld_854, h_step_hyp_58996⟩ := core_arithmetic_eq_lem_7230 _ _
    (hV h_step_hyp_55094 h_step_hyp_13094 ι κ φ n s k hι hκ hφ hn hnk hs (F (constantSizeC k)) J pl w g τ γ M q y e ρ x matrix_eq_zero_lem_168 hτ
      (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).1, (matrix_linear_eq_lem_8968 j hj).2.1⟩) h_dvd_hyp_212 h_step_hyp_28484 (fun i => (hρ i).1) h_step_hyp_18680 hA)
  refine ⟨p, hp, h_step_hyp_3920, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_step_hyp_3920 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, log_height_le_lem_26⟩ := hR ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_step_hyp_18680 hz
  exact h_step_hyp_9214 h1 h_step_hyp_19634 h1f h2 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (artinGaloisDef_864 (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => artinGaloisDef (IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => artinGaloisDef (w i f) / J)
    (fun c => ⟨(hρ c).1.1, log_height_le_lem_26 c⟩) (fun j _ f => by rw [totalDegree_X]; exact schemes_curves_mem_lem_272) hkp h_le_hyp_13218 prop_fld_854
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (h_step_hyp_58996 _ hrep) hA

end Arithmetic2.E.WittSubspaceNs908

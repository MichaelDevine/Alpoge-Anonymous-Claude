module

public import Proofs.ArtinGalois.CoreArithmeticNs3868ArtinGaloisLt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain Module CoreArithmeticNs3868

theorem core_arithmetic_eq_lem_4474 : IsArtinGaloisEqPred188 := by
  intro M₀ h_step_hyp_5712 D MatrixLinearNs1998 hθ h₁ h₂ h₃ h₄ h₅ h₆ g n d K _ A hd hg mvpoly_poly_log_height_exists_lem_14 S hS m hm
  obtain ⟨_, h_step_hyp_27092⟩ := hθ g n
  set M := 8 * M₀ g n
  have hM : 0 < M := by positivity
  obtain ⟨_, h_step_hyp_18522⟩ := h₁ M hM (dvd_mul_right 8 _) g d
  set D' := D M g d
  have h_eq_hyp_7304 := h₄ D' d
  obtain ⟨σ, Ω, h_step_hyp_61992, h_step_hyp_50694⟩ := mvpoly_poly_log_height_exists_lem_14
  subst hg
  obtain ⟨L, _, _, _, j, i, y, _, IsPolyCoeffNatDegLePred6, hi, hy, hζ, h_exists_hyp_262, hunr⟩ :=
    h_step_hyp_18522 K A σ Ω S hd rfl h_step_hyp_61992 h_step_hyp_50694 hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ M hM (dvd_mul_right 8 _) K A σ Ω h_step_hyp_61992 h_step_hyp_50694 L j i y hi hy h_exists_hyp_262
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.SchemesCurvesStruct8 (mvpolyPolyDef_804 hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, h_step_hyp_22250⟩ := id h_step_hyp_50694
  have h_step_hyp_50860 := h₆ M hM (dvd_mul_right 8 _) K A σ Ω U t u N h_step_hyp_61992 h_step_hyp_22250 L j i y hi hy h_exists_hyp_262
  have hL := h_step_hyp_27092 M hM (dvd_mul_left (M₀ A.dim n) 8) (finrank ℚ L) Ω h_step_hyp_61992 L i y rfl hy hζ h_step_hyp_50860
    F ρ hρ m' hm'
  have hdisc := h_eq_hyp_7304 K L hd IsPolyCoeffNatDegLePred6 S hunr
  have h_finrank_le_hyp_120 : finrank ℚ L ≤ D' * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d IsPolyCoeffNatDegLePred6
  set T := ∑ d' ∈ Finset.range (D' * d + 1), (h_step_hyp_5712 A.dim n M d' : ℝ)
  have h_step_hyp_34214 : (h_step_hyp_5712 A.dim n M (finrank ℚ L) : ℝ) ≤ T :=
    Finset.single_le_sum (f := fun d' => (h_step_hyp_5712 A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h_finrank_le_hyp_120))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set k : ℝ := (finrank K L : ℝ)
  set B : ℝ := (A.dim : ℝ) + 1 / (n + 1 : ℝ)
  have hB : 0 ≤ B := by positivity
  have h_step_hyp_16512 : B * MatrixLinearNs1998 D' d ≤ B * |MatrixLinearNs1998 D' d| := mul_le_mul_of_nonneg_left (le_abs_self _) hB
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_prod_mem_hyp_4 : 0 ≤ B * |MatrixLinearNs1998 D' d| + T := add_nonneg (mul_nonneg hB (abs_nonneg _)) hT
  have h_eq_hyp_6764 : B * Real.log |(discr L : ℝ)| + (h_step_hyp_5712 A.dim n M (finrank ℚ L) : ℝ) ≤
      k * (B * X + (B * |MatrixLinearNs1998 D' d| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (k * X + MatrixLinearNs1998 D' d) :=
      mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (k : EReal) * m.mvpolyPolyIdealDef_80 ≤
      ((k * (B * X + (B * |MatrixLinearNs1998 D' d| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 h_eq_hyp_6764))
  have hbound := core_arithmetic_le_lem_3138 (by linarith) key
  refine hbound.trans (EReal.coe_le_coe_iff.2 ?_)
  have hceil : B * |MatrixLinearNs1998 D' d| + T ≤ (artinGaloisDef_528 M₀ h_step_hyp_5712 D MatrixLinearNs1998 A.dim n d : ℝ) := by
    unfold artinGaloisDef_528
    exact Nat.le_ceil _
  linarith

end Arithmetic2.AbelianHeights

module

public import Proofs.Galois.GaloisIntermediateFieldNumberField8

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain Module AuxNs6654

theorem aux_lem_5803 : auxDef_1465 := by
  intro M₀ h_step_4994 D AuxStruct245 hθ h₁ h₂ h₃ h₄ h₅ h₆ g n d K _ A hd hg aux_sym_10215 S hS m hm
  obtain ⟨_, h_step_23956⟩ := hθ g n
  set M := 8 * M₀ g n
  have hM : 0 < M := by positivity
  obtain ⟨_, h_step_16375⟩ := h₁ M hM (dvd_mul_right 8 _) g d
  set D' := D M g d
  have h_step_41877 := h₄ D' d
  obtain ⟨σ, Ω, h_step_54887, h_step_44887⟩ := aux_sym_10215
  subst hg
  obtain ⟨L, _, _, _, j, i, y, _, aux_sym_8921, hi, hy, hζ, h_step_30331, hunr⟩ :=
    h_step_16375 K A σ Ω S hd rfl h_step_54887 h_step_44887 hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ M hM (dvd_mul_right 8 _) K A σ Ω h_step_54887 h_step_44887 L j i y hi hy h_step_30331
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.auxDef_212 (intermediateFieldMvpolyAlgHomDef_5 hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, h_step_19676⟩ := id h_step_44887
  have h_step_45035 := h₆ M hM (dvd_mul_right 8 _) K A σ Ω U t u N h_step_54887 h_step_19676 L j i y hi hy h_step_30331
  have hL := h_step_23956 M hM (dvd_mul_left (M₀ A.dim n) 8) (finrank ℚ L) Ω h_step_54887 L i y rfl hy hζ h_step_45035
    F ρ hρ m' hm'
  have hdisc := h_step_41877 K L hd aux_sym_8921 S hunr
  have h_step_40507 : finrank ℚ L ≤ D' * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d aux_sym_8921
  set T := ∑ d' ∈ Finset.range (D' * d + 1), (h_step_4994 A.dim n M d' : ℝ)
  have h_step_30164 : (h_step_4994 A.dim n M (finrank ℚ L) : ℝ) ≤ T :=
    Finset.single_le_sum (f := fun d' => (h_step_4994 A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h_step_40507))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set k : ℝ := (finrank K L : ℝ)
  set B : ℝ := (A.dim : ℝ) + 1 / (n + 1 : ℝ)
  have hB : 0 ≤ B := by positivity
  have h_step_14542 : B * AuxStruct245 D' d ≤ B * |AuxStruct245 D' d| := mul_le_mul_of_nonneg_left (le_abs_self _) hB
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_step_12352 : 0 ≤ B * |AuxStruct245 D' d| + T := add_nonneg (mul_nonneg hB (abs_nonneg _)) hT
  have h_step_38824 : B * Real.log |(discr L : ℝ)| + (h_step_4994 A.dim n M (finrank ℚ L) : ℝ) ≤
      k * (B * X + (B * |AuxStruct245 D' d| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (k * X + AuxStruct245 D' d) :=
      mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (k : EReal) * m.ringHomComplexLogDef ≤
      ((k * (B * X + (B * |AuxStruct245 D' d| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 h_step_38824))
  have hbound := aux_le_lem_4797 (by linarith) key
  refine hbound.trans (EReal.coe_le_coe_iff.2 ?_)
  have hceil : B * |AuxStruct245 D' d| + T ≤ (finsetSumDef_45 M₀ h_step_4994 D AuxStruct245 A.dim n d : ℝ) := by
    unfold finsetSumDef_45
    exact Nat.le_ceil _
  linarith

end aux_sym_5167.aux_sym_6953

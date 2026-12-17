module

public import Proofs.Matrix.MatrixDetRingHom17
public import Proofs.Matrix.MatrixDetRingHom19
public import Proofs.Calculus.ComplexDeriv
public import Proofs.Matrix.MatrixComplexExp13

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain Module

lemma aux_le_lem_4797 {n y : ℝ} (hn : 0 < n) {x : EReal}
    (h : (n : EReal) * x ≤ ((n * y : ℝ) : EReal)) : x ≤ (y : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe a =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (le_of_mul_le_mul_left h hn)
  | top =>
    rw [EReal.coe_mul_top_of_pos hn] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top _))

theorem aux_lem_18920 (h : auxDef_5755)
    (hT : galoisNumberFieldFinrankDef_18) : galoisNumberFieldFinrankDef_9 :=
  h hT

theorem aux_lem_17203 (hA : numberFieldPlaceRingHomDef_4) (hB : numberFieldPlaceFinrankDef_7) :
    numberFieldFinrankRingHomDef_7 := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hc hf
  exact (hB K L (fun w => m.intermediateFieldNumberFieldIdealDef w) (fun w' => m'.intermediateFieldNumberFieldIdealDef w')
    fun w w' h => hA g K L E E' φ hφ hE m m' hm hm' hc hf w w' h).le

theorem aux_lem_1964 (h : auxDef_14180) (h₁ : numberFieldRingHomAlgHomDef)
    (h₂ : numberFieldFinrankRingHomDef_6) (h₃ : numberFieldFinrankRingHomDef_7) : numberFieldFinrankRingHomDef_16 :=
  h h₁ h₂ h₃

theorem aux_lem_22689 (hθ : numberFieldMvpolyMatrixDef_45) (h₁ : galoisIntermediateFieldNumberFieldDef_8)
    (h₂ : intermediateFieldNumberFieldMvpolyDef_23) (h₃ : numberFieldFinrankRingHomDef_16)
    (h₄ : galoisNumberFieldFinrankDef_9) (h₅ : algHomDef_47)
    (h₆ : intermediateFieldNumberFieldMatrixDef_5) : intermediateFieldNumberFieldFinrankDef_3 := by
  intro g ε hε d
  obtain ⟨M₀, h_step_7816, h_step_23956⟩ := hθ g ε hε
  have hM : 0 < 8 * M₀ := by positivity
  obtain ⟨D, hD, h_step_16375⟩ := h₁ (8 * M₀) hM (dvd_mul_right 8 M₀) g d
  obtain ⟨AuxStruct245, h_step_41877⟩ := h₄ D d
  choose h_step_4994 h_step_23550 using fun d' => h_step_23956 (8 * M₀) hM (dvd_mul_left M₀ 8) d'
  refine ⟨(g + ε) * |AuxStruct245| + ∑ d' ∈ Finset.range (D * d + 1), |h_step_4994 d'|, ?_⟩
  intro K _ A hd hg aux_sym_10215 S hS m hm
  obtain ⟨σ, Ω, h_step_54887, h_step_44887⟩ := aux_sym_10215
  subst hg
  obtain ⟨L, _, _, _, j, i, y, h_step_50758, aux_sym_8921, hi, hy, hζ, h_step_30331, hunr⟩ := h_step_16375 K A σ Ω S hd rfl h_step_54887 h_step_44887 hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω h_step_54887 h_step_44887 L j i y hi hy h_step_30331
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.auxDef_212 (intermediateFieldMvpolyAlgHomDef_5 hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, h_step_19676⟩ := id h_step_44887
  have h_step_45035 := h₆ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω U t u N h_step_54887 h_step_19676 L j i y hi hy h_step_30331
  have hL := h_step_23550 (finrank ℚ L) Ω h_step_54887 L i y rfl hy hζ h_step_45035 F ρ hρ m' hm'
  have hdisc := h_step_41877 K L hd aux_sym_8921 S hunr
  have h_step_40507 : finrank ℚ L ≤ D * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d aux_sym_8921
  have h_step_54374 : |h_step_4994 (finrank ℚ L)| ≤ ∑ d' ∈ Finset.range (D * d + 1), |h_step_4994 d'| :=
    Finset.single_le_sum (f := fun d' => |h_step_4994 d'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h_step_40507))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set T := ∑ d' ∈ Finset.range (D * d + 1), |h_step_4994 d'|
  set n : ℝ := (finrank K L : ℝ) with h_step_51294
  set B : ℝ := (A.dim : ℝ) + ε
  have hB : 0 ≤ B := by positivity
  have h_step_14542 : B * AuxStruct245 ≤ B * |AuxStruct245| := mul_le_mul_of_nonneg_left (le_abs_self AuxStruct245) hB
  have h_step_30164 : h_step_4994 (finrank ℚ L) ≤ T := (le_abs_self _).trans h_step_54374
  have h_step_12352 : 0 ≤ B * |AuxStruct245| + T := add_nonneg (mul_nonneg hB (abs_nonneg _))
    ((abs_nonneg _).trans h_step_54374)
  have h_step_38824 : B * Real.log |(discr L : ℝ)| + h_step_4994 (finrank ℚ L) ≤ n * (B * X + (B * |AuxStruct245| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (n * X + AuxStruct245) := mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (n : EReal) * m.ringHomComplexLogDef ≤ ((n * (B * X + (B * |AuxStruct245| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 h_step_38824))
  exact aux_le_lem_4797 (by linarith) key

theorem aux_lem_30436 (hD : matrixDetRingHomDef_13)
    (hE : auxDef_13548) (hU : matrixDetRingHomDef)
    (aux_sym_5952 : matrixDetLinIndepDef_3) : matrixDetLinIndepDef_10 := by
  intro F _ A σ U t u N M hM hu hN
  exact ⟨hE hD F A σ U t u N M hM hu hN, hU F A σ U t u N M hM hu hN, aux_sym_5952 F A σ U t u N M hM hu hN⟩

theorem aux_lem_1829 (hD : matrixDetRingHomDef_13) (hL : matrixComplexDerivDef_22)
    (h_step_40622 : complexDerivDef_33) (h_step_50015 : auxDef_649)
    (h_step_7257 : matrixComplexDerivDef_25) (hqa : auxDef_12075)
    (hqb : matrixComplexDerivDef_20) (hLP : matrixComplexDerivDef_21) (aux_sym_9303 : matrixComplexDerivDef_9)
    (h_step_32148 : matrixComplexDerivDef_14) (h_step_8232 : matrixComplexDerivDef_7)
    (h_step_5143 : matrixComplexSumDef_2) (hKC : matrixComplexSumDef_4)
    (h_step_25852 : auxDef_4000)
    (h_step_21044 : auxDef_13924) (h_step_11572 : auxDef_849)
    (hqc : auxDef_533) (hq : auxDef_6561)
    (h_step_17279 : auxDef_2305) (h_step_36057 : complexDerivDistDef_15)
    (h_step_51459 : auxDef_364) (hr : auxDef_3718)
    (hc : auxDef_11021) : intermediateFieldNumberFieldMvpolyDef_17 :=
  have hPQ := hq (hqa (h_step_50015 h_step_40622) h_step_7257) hqb (hqc hLP aux_sym_9303 (h_step_11572 h_step_32148 h_step_8232 (h_step_21044 h_step_5143 (h_step_25852 hKC))))
  have h_step_4984 := hr hD (h_step_51459 hD (h_step_17279 hD) h_step_36057)
  hc hL hPQ h_step_4984

theorem aux_lem_16440 (hθ : numberFieldMvpolyMatrixDef_45) (h₁ : galoisIntermediateFieldNumberFieldDef_8)
    (hb : intermediateFieldNumberFieldMatrixDef_7) (hgen : intermediateFieldNumberFieldMvpolyDef_17) (hD : matrixDetRingHomDef_13)
    (hT : galoisNumberFieldFinrankDef_18)
    (hL : matrixComplexDerivDef_22) (hP : matrixRingHomComplexDef_3) (hN : matrixRingHomComplexDef_4)
    (hH : matrixRingHomComplexDef_11)
    (hE : auxDef_13548) (hU' : auxDef_554)
    (hCD : ringHomComplexDef_71) (h_step_19766 : auxDef_3058) (h_step_32826 : auxDef_1584)
    (h_step_8873 : complexDerivDef_23) (h_step_49945 : matrixDetRingHomDef_20)
    (h_step_8908 : auxDef_11613) (h_step_28192 : auxDef_9829)
    (h_step_690 : auxDef_2996) (aux_sym_5952 : auxDef_4579)
    (hd : auxDef_3264)
    (hm : numberFieldRingHomAlgHomDef) (he : numberFieldFinrankRingHomDef_6) (hA : numberFieldPlaceRingHomDef_4)
    (hB : numberFieldPlaceFinrankDef_7) (hO : auxDef_14180) (hU : auxDef_5755)
    (h₅ : algHomDef_47) (h_step_35343 : auxDef_6417) : intermediateFieldNumberFieldFinrankDef_3 :=
  have h_step_1720 := h_step_28192 hCD (h_step_32826 hCD h_step_19766) (h_step_8908 h_step_8873 h_step_49945)
  have aux_sym_6589 := aux_lem_30436 hD hE (hU' hD) (aux_sym_5952 (h_step_690 h_step_1720))
  aux_lem_22689 hθ h₁ (hd hL hP hN aux_sym_6589 hb hgen h₅)
    (aux_lem_1964 hO hm he (aux_lem_17203 hA hB))
    (aux_lem_18920 hU hT) h₅ (h_step_35343 hL hH aux_sym_6589 hb h₅)

end aux_sym_5167.aux_sym_6953

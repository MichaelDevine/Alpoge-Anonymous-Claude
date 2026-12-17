module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem aux_sym_6649.mono {c c' : ℕ} {Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {M : ℕ} (hc : c ≤ c') (hE : aux_sym_6649 c' Θ sc h η M) :
    aux_sym_6649 c Θ sc h η M := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.aux_sym_4140.1
  have h_step_42554 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have h_step_53901 : (10 : ℝ) ≤ sc.T := h_step_42554.trans hT
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) h_step_53901
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_step_53901
  have aux_sym_9278 : Real.exp 1 ≤ sc.T := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans h_step_53901
  have hΘ : 1 ≤ Θ := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) aux_sym_9278
    rw [Real.log_exp] at h1
    exact h1.trans hE.aux_sym_10458
  have hh : 1 ≤ h := (one_le_pow₀ aux_sym_9572).trans hE.aux_sym_10381
  have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh aux_sym_9572
  have hG : 1 ≤ sc.G := (one_le_pow₀ h_step_36435).trans hE.fld_2759
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos aux_sym_4786 c) (pow_le_pow_right₀ aux_sym_9572 hc)
  refine ⟨hE.aux_sym_4140, ?_, hE.fld_2017, ?_, ?_, hE.fld_1650, ?_, hE.aux_sym_3345, ?_, ?_, ?_, hE.aux_sym_2731, hE.fld_2681, ?_, hE.aux_sym_10458,
    hE.log_fld_49, hE.log_fld_55, hE.fld_2507, ?_⟩
  · exact hE.aux_sym_2272.trans hinv
  · exact (pow_le_pow_right₀ h_step_36435 hc).trans hE.aux_sym_4805
  · exact (pow_le_pow_right₀ h_step_36435 hc).trans hE.fld_1990
  · intro P hP
    obtain ⟨h1, h2⟩ := hE.thin P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith only [hinv]) (Nat.cast_nonneg _))⟩
  · exact (pow_le_pow_right₀ h_step_36435 hc).trans hE.fld_2759
  · exact (pow_le_pow_right₀ hΘ hc).trans hE.fld_1300
  · exact (pow_le_pow_right₀ aux_sym_9572 hc).trans hE.aux_sym_10381
  · exact hE.fld_1681.trans (Real.rpow_le_rpow_of_exponent_le hΘ (neg_le_neg (Nat.cast_le.2 hc)))
  · exact (pow_le_pow_right₀ hG hc).trans hE.fld_2092

theorem AuxStruct23.aux_eq_lem_14791 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {P P' : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (hP : P = P')
    (s : AuxStruct23 w sc h η P q D R o ε) : ∃ s' : AuxStruct23 w sc h η P' q D R o ε, s'.y = s.y := by
  subst hP
  exact ⟨s, rfl⟩

theorem AuxNs2680.mono {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (hU : U ≤ U')
    (hS : AuxNs2680 w sc h η m k₀ k₁ lo U' zc) : AuxNs2680 w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ hlo hU' => h1 Q hlo (hU'.trans hU), fun q _ hz hU' => h2 q hz (hU'.trans hU)⟩

theorem of_nnreal_lem_441 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : AuxStruct302 w (Box q)} {lo U U' δ : ℝ}
    (hU : U' ≤ U) (h : aux_sym_7357.AuxNs6750 sc p y lo U δ) : aux_sym_7357.AuxNs6750 sc p y lo U' δ := by
  intro Q _ hQ aux_sym_5417 J
  exact h Q hQ (fun α => ⟨(aux_sym_5417 α).1, (aux_sym_5417 α).2.trans hU⟩) J

theorem aux_le_lem_10684 {N : ℕ} {Y : ℝ} (hN : ∃ j : ℕ, N = 2 ^ j) (hY : 1 ≤ Y) (h_step_21492 : Y ≤ N) :
    ∃ d : ℕ, d ∣ N ∧ (∃ i : ℕ, d = 2 ^ i) ∧ Y * d ≤ N ∧ (N : ℝ) ≤ 2 * Y * d := by
  obtain ⟨j, rfl⟩ := hN
  classical
  have h_step_55559 : Y ≤ (2 : ℝ) ^ j := by exact_mod_cast h_step_21492
  have hex : ∃ k : ℕ, Y ≤ (2 : ℝ) ^ k := ⟨j, h_step_55559⟩
  set k := Nat.find hex with hk
  have h_step_13760 : Y ≤ (2 : ℝ) ^ k := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex h_step_55559
  have aux_sym_969 : (2 : ℝ) ^ k ≤ 2 * Y := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero]
      linarith
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hlt : ¬ Y ≤ (2 : ℝ) ^ k' := Nat.find_min hex (by omega)
      push_neg at hlt
      rw [hk', pow_succ]
      linarith
  have hsplit : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (j - k) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' hkj]
  refine ⟨2 ^ (j - k), pow_dvd_pow 2 (Nat.sub_le j k), ⟨j - k, rfl⟩, ?_, ?_⟩
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right h_step_13760 (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right aux_sym_969 (by positivity)

theorem of_nnreal_lem_263 {σ : Type} {P : σ → aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hP : ∀ α, (P α).AuxNs149 m k₀ k₁) (α : σ) :
    (nnrealDef_34 θ P α).AuxNs149 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => tsub_le_tsub_right (h1 k hab) θ, fun j k => tsub_le_self.trans (h2 j k),
    fun j k hj => by simp [nnrealDef_34, h3 j k hj], fun j k aux_sym_8036 => h4 j k ?_⟩
  intro h0
  apply aux_sym_8036
  simp [nnrealDef_34, h0]

theorem AuxStruct23.mono {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε D' R' o' ε' : ℝ} (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o')
    (hε : ε ≤ ε') (s : AuxStruct23 w sc h η P q D R o ε) : ∃ s' : AuxStruct23 w sc h η P q D' R' o' ε', s'.y = s.y := by
  exact ⟨⟨s.ζ, s.good, s.y, aux_lem_32701 s.rat hR hD ho, fun X hX =>
    (s.aux_sym_3679 X hX).trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩, rfl⟩

theorem of_nnreal_lem_6 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : AuxStruct302 w (Box q)} {lo U U' δ δ' : ℝ}
    (hU : U' ≤ U) (hδ : δ ≤ δ') (h : aux_sym_7357.AuxNs6750 sc p y lo U δ) : aux_sym_7357.AuxNs6750 sc p y lo U' δ' := by
  intro Q _ hQ aux_sym_5417 J
  exact aux_sym_10207.AuxNs207.aux_lem_29511 (h Q hQ (fun α => ⟨(aux_sym_5417 α).1, (aux_sym_5417 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem le_of_nnreal_lem_49 {σ Pl h_step_43816 : Type} [Fintype σ] [Fintype Pl] {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {a k c c' : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0} (hc : c ≤ c')
    (hΘ : 1 ≤ Θ) (aux_sym_6910 : 0 ≤ lam) (hε : 0 ≤ ε) (hϖ : 0 ≤ ϖ) (hh : 0 ≤ h) :
    logSqrtNnrealDef sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t ≤ logSqrtNnrealDef sc h η m k₀ k₁ e f A a k c' Θ lam ε ϖ t := by
  unfold logSqrtNnrealDef
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have ho : 0 ≤ o₁ sc := by
    unfold o₁ aux_sym_7357.aux_decl_302
    exact Real.rpow_nonneg aux_sym_4786.le _
  have h_step_52513 : 0 ≤ η ^ (1 / 4 : ℝ) := by
    rcases le_or_gt 0 η with h0 | h0
    · exact Real.rpow_nonneg h0 _
    · rw [Real.rpow_def_of_neg h0]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).le <;> linarith [Real.pi_pos]
  have hs1 := Real.sqrt_nonneg ϖ
  have aux_sym_4074 := Real.sqrt_nonneg (o₁ sc)
  have h_step_49251 := Real.sqrt_nonneg (k * lam * h * ϖ)
  have ht : (0 : ℝ) ≤ t := t.2
  have hr : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have hm1 := mul_nonneg aux_sym_6910 (show 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) by linarith)
  have aux_sym_3668 := mul_nonneg (add_nonneg aux_sym_6910 hh) hr
  have hB : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by linarith
  have h_step_41210 : Θ ^ c ≤ Θ ^ c' := pow_le_pow_right₀ hΘ hc
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_41210 (Nat.cast_nonneg (Fintype.card σ))) hB
  linarith

theorem aux_le_lem_780 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {h_step_27043 : ℝ} (h : h_step_27043 ≤ (sc.T)⁻¹) : 300 * h_step_27043 ≤ o₁ sc := by
  have aux_sym_9572 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_step_42554 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have h_step_53901 : (10 : ℝ) ≤ sc.T := h_step_42554.trans aux_sym_9572
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_step_53901
  have h_step_20448 : 1 ≤ sc.T := le_trans (by norm_num) h_step_53901
  have h_step_32320 : (90000 : ℝ) ≤ sc.T :=
    (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5 ≤ 5000))).trans aux_sym_9572
  have hsq : (300 : ℝ) ≤ Real.sqrt sc.T := by nlinarith only [Real.sq_sqrt aux_sym_4786.le, Real.sqrt_nonneg sc.T, h_step_32320]
  have h1 : (300 : ℝ) ≤ sc.T ^ ((242 : ℝ) / 243) := by
    rw [Real.sqrt_eq_rpow] at hsq
    exact hsq.trans (Real.rpow_le_rpow_of_exponent_le h_step_20448 (by norm_num))
  have h2 : o₁ sc = sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹ := by
    unfold o₁ aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]
    norm_num
  calc 300 * h_step_27043 ≤ 300 * sc.T⁻¹ := by linarith only [h]
    _ ≤ sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹  := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 aux_sym_4786.le)
    _ = o₁ sc := h2.symm
end aux_sym_10207.aux_sym_5838

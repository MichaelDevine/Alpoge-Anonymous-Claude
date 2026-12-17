import Proofs.Matrix.MatrixDetLinearMap14
import Proofs.Matrix.MatrixDetLinearMapEq17

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem aux_lem_14184 : auxDef_6611 := by
  intro g R Ω hR h a j
  have aux_sym_6736 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR.bot_lt
  obtain ⟨s, b⟩ := exp_card_le_lem_9 (t := 2 / R) (by positivity) a.1
  refine (tsum_of_norm_bounded (s.mul_left (R * Real.exp g)).hasSum fun l => ?_).trans ?_
  · change ‖j.elim 1 (aux_sym_4232 a l) * term Ω a l‖ ≤ _
    have q := h fun i => l i + a.1 i
    have e : ∀ i, aux_sym_4232 a l i = ((l i + a.1 i : ℝ) : ℂ) := fun i => by simp [aux_sym_4232]
    simp only [add_comm (a.1 _)]
    rw [norm_mul, norm_lem_20]
    obtain ⟨x, hx⟩ : ∃ x : Fin g → ℝ, ∀ i, l i + a.1 i = x i := ⟨_, fun _ => rfl⟩
    simp only [hx] at q e ⊢
    have n : 0 ≤ 1 / R * ∑ i, |x i| := by positivity
    have w : ‖j.elim 1 (aux_sym_4232 a l)‖ ≤ R * Real.exp (1 / R * ∑ i, |x i|) := by
      cases j with
      | none => exact norm_one.trans_le (one_le_mul_of_one_le_of_one_le aux_sym_6736 (Real.one_le_exp n))
      | some i =>
        rw [Option.elim_some, e, norm_real, Real.norm_eq_abs, ← inv_mul_le_iff₀ (by
          positivity), inv_eq_one_div]
        refine .trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        gcongr
        exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ i)
    have d : ∑ i, |x i| - g * (1 / 4) ≤ x ⬝ᵥ x := by
      simpa [dotProduct] using Finset.sum_le_sum (s := .univ) fun i _ =>
        show |x i| - 1 / 4 ≤ x i * x i by
        nlinarith [sq_nonneg (|x i| - 1 / 2), abs_mul_abs_self (x i)]
    have z : 0 ≤ 1 / R * (x ⬝ᵥ x) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have u : 1 / R * (g : ℝ) ≤ g :=
      mul_le_of_le_one_left g.cast_nonneg (div_le_one_of_le₀ aux_sym_6736 (by positivity))
    refine (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, div_eq_mul_one_div 2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) R.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left d (by
      positivity : (0 : ℝ) ≤ 1 / R), g.cast_nonneg (α := ℝ),
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (z.trans q)]
  · rw [tsum_mul_left, pow_succ']
    rw [div_div_cancel₀ two_ne_zero, Fintype.card_fin] at b
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    rw [← Real.exp_one_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]) g) (by positivity) (by positivity)

theorem AuxNs143.norm_exp_le_lem_4 (h : AuxNs143 Ω) {a : auxDef_5114 (Fin g)}
    (ha : AuxNs56 2 a (aux_decl_185 4 (1, 0))) :
    ‖matrixComplexDef_110 Ω a‖ ≤ 12 ^ (2 * (g + 1).factorial * g) *
      Real.exp (-(Real.pi / (32 * (g + 1).factorial) * matrixComplexSumDef_3 Ω)) := by
  obtain ⟨k, hk⟩ := ha
  have := h.aux_sym_325.norm_le_lem_176 (complex_of_option_lem_3 none) a fun l => h.aux_le_lem_5948 fun i => by
    have e := congrFun (congrArg Prod.fst hk) i
    simp only [aux_decl_185, aux_sym_1429, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.one_apply,
      Int.cast_one, Nat.cast_ofNat] at e
    rcases le_or_gt 0 (k.1 i + 2 * l i) with c | c
    · have : (0 : ℝ) ≤ k.1 i + 2 * l i := by exact_mod_cast c
      exact le_abs.2 (.inl (by linarith))
    · have : (k.1 i + 2 * l i : ℝ) + 1 ≤ 0 := by exact_mod_cast c
      exact le_abs.2 (.inr (by linarith))
  rw [← complex_eq_of_option_lem, aux_eq_lem_12859 h.symm, Fintype.card_fin] at this
  convert this using 4
  ring

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem le_of_norm_lem_28 (h : AuxNs628 Ω) {t : ℝ} (k : ∀ a,
    ‖matrixComplexDef_110 Ω a‖ ≤ t) :
    1 ≤ t := by
  have e := aux_eq_lem_4053 h 0
  have z : complexDef_89 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [complexDef_89]
  simp only [integralComplexDef_9, aux_eq_zero_lem_995, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, aux_eq_lem_15405, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := auxDef_12199 0) (f := fun x =>
    matrixComplexDef_110 Ω (0, x))
    (by simp [measure_eq_lem_7]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, measure_eq_lem_7] using this

private theorem norm_le_lem_58 (h : AuxNs628 Ω) :
    ∃ t : ℝ, ∀ a, ‖matrixComplexDef_110 Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := aux_lem_32368 h.2
  simp only [← aux_eq_lem_12859 h.1, complex_eq_of_option_lem]
  exact ⟨_, fun a => k.norm_le_lem_176 (complex_of_option_lem_3 none) a (m := 0) fun l => by
    simpa [matrixComplexDef_105] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem aux_lem_14067 (h : AuxNs628 Ω) :
    ∃ W, ReflTransGen AuxNs57 Ω W ∧ AuxNs628 W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    AuxNs6529 (W.map im) ∧ ∀ c, ∃ a, ‖matrixComplexDef_110 W c‖ = ‖matrixComplexDef_110 Ω a‖ := by
  obtain ⟨U, hU⟩ := exists_of_matrix_lem_12 h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := AuxNs57.rotate Ω _ u
  have n₁ := norm_eq_of_matrix_det_lem_2 h _ u
  have e : matrixDef_141 U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [matrixDef_141, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map
    (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.aux_sym_5808 h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := AuxNs57.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.aux_sym_5808 h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := norm_eq_of_matrix_lem h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem aux_lem_15611 (h : AuxNs628 Ω) : ∃ W, AuxNs143 W ∧ ReflTransGen AuxNs57 Ω W := by
  obtain ⟨t, ht⟩ := norm_le_lem_58 h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖matrixComplexDef_110 Ω a‖ ^ 4 ≤ 2 ^ k :=
    fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := le_of_norm_lem_28 h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, aux_sym_3326, n⟩ := aux_lem_14067 h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, aux_sym_3326⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((AuxNs57.invert W i).aux_sym_5808 hW) fun c => by
      obtain ⟨a, ha⟩ := norm_eq_lem_16 hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), aux_lt_lem_291 hW i]
      have := hk b
      rw [show ‖matrixComplexDef_110 (matrixComplexDef_99 i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖matrixComplexDef_110 Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (matrixComplexDef_110 Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (AuxNs57.invert W i)).trans s'⟩

end AuxNs4304

end

namespace AuxNs4304

open Matrix Complex

theorem card_lem_28 (g : ℕ) :
    4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (aux_sym_5756 g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (aux_sym_5756 g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [aux_sym_5756, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by
    positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have aux_sym_6713 : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem matrix_complex_lem_24 (g : ℕ) : AuxNs5445 (aux_sym_5756 g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | AuxNs143 Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = matrixComplexSumDef_3 Ω := by simp [trace, matrixComplexSumDef_3]
  refine ⟨fun Ω h => h.aux_sym_5808, fun Ω h => aux_lem_15611 h, fun Ω h x => ?_, fun r =>
    ⟨_, compact_le_lem_4 g r, fun Ω h => h.1.aux_sym_5808, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.norm_le_lem_257 le_rfl, ⟨1 / (2 * (aux_sym_5756 g : ℝ) ^ g), _, _, _, ?_,
      card_lem_28 g, fun Ω h => ⟨fun a => ?_, aux_decl_185 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.norm_exp_le_lem_4 ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z aux_sym_5944 k => h.eq_zero_of_complex_deriv_lem_16 le_rfl aux_sym_5944 k⟩
  · have := h.aux_sym_325 x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [matrixComplexDef_105, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold aux_sym_5756
    positivity
  · refine (h.norm_exp_le_lem_3 le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold aux_sym_5756; positivity)]

theorem aux_decl_260 : AuxNs353 :=
  ⟨aux_sym_5756, fun g => 4 * (g + 1).factorial, by
    unfold aux_sym_5756; fun_prop, by fun_prop, fun g =>
    ⟨by unfold aux_sym_5756; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by
      omega)) _, by positivity,
      _, matrix_complex_lem_24 g⟩⟩

end AuxNs4304

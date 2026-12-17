import Proofs.General.AuxLemmas649

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private lemma eval_eq_lem_43 {p : MvPolynomial (Fin N) ℂ} {m : ℕ} (hp : p.IsHomogeneous m) (a : ℂ)
    (y : AuxStruct22 N) : MvPolynomial.eval (a • y) p = a ^ m * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = m := by
    have h := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [aux_sym_8921]
  ring

private lemma mem_of_complex_lem_122 (C : Cone N n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) {a : ℂ} (ha : a ≠ 0) :
    a • y ∈ C.aux_sym_8060 := by
  refine ⟨smul_ne_zero ha hy.1, fun j => ?_⟩
  obtain ⟨e, he⟩ := C.homogeneous j
  rw [eval_eq_lem_43 he, hy.2 j, mul_zero]

private def auxDef_2547 (C : Pair N n) : Fin (n + 1) → ℕ := Fin.cons (C.k + 1) fun _ => C.e + C.k

private lemma aux_le_lem_7832 (C : Pair N n) (b : Fin (n + 1)) : auxDef_2547 C b ≤ C.e + C.k + 1 := by
  refine Fin.cases ?_ (fun j => ?_) b <;> simp [auxDef_2547]

private lemma aux_eq_lem_11612 (C : Pair N n) (a : ℂ) (y : AuxStruct22 N) (c : Fin n → AuxStruct22 C.R) (b : Fin (n + 1)) :
    C.aux_sym_77 (a • y) c b = a ^ auxDef_2547 C b • C.aux_sym_77 y c b := by
  refine Fin.cases ?_ (fun j => ?_) b
  · funext l
    simp [Pair.aux_sym_77, auxDef_2547, eval_eq_lem_43 (C.degrees.2.2 l)]
  · funext l
    have h : ∀ i, MvPolynomial.eval (a • y) (C.value i l) = a ^ (C.e + C.k) * MvPolynomial.eval y (C.value i l) :=
      fun i => eval_eq_lem_43 (C.degrees.2.1 i l) a y
    simp only [Pair.aux_sym_77, auxDef_2547, Fin.cons_succ, aux_decl_119, Pi.smul_apply, smul_eq_mul, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private lemma norm_le_lem_264 (v w : AuxStruct22 N) : ‖v ⬝ᵥ w‖ ≤ N * ‖v‖ * ‖w‖ := by
  calc ‖v ⬝ᵥ w‖ ≤ ∑ i, ‖v i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖v‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = N * ‖v‖ * ‖w‖ := by simp [mul_assoc]

private lemma of_complex_norm_lem_11 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (hf : integralComplexDerivDef_12 T f) (h : T ≤ T') : integralComplexDerivDef_12 T' f :=
  ⟨hf.1, fun z hz => (hf.2.1 z hz).trans h, hf.2.2.trans h⟩

private lemma complex_deriv_lem_114 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall (0 : ℂ) 1) := fun z hz =>
  ((hf z hz).deriv.continuousAt.norm.pow 2).continuousWithinAt

private lemma integrable_dist_of_complex_lem {g : ℂ → ℝ} (hg : ContinuousOn g (closedBall (0 : ℂ) 1)) :
    IntegrableOn g (ball (0 : ℂ) 1) :=
  (hg.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

theorem aux_lem_21378 : AuxNs2077 := by
  intro N n C T
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 1 (N * T ^ 2) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = C.e + C.k + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = D * K ^ (D + 1) * N * T ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Q + K ^ D := ⟨_, rfl⟩
  refine ⟨T + K ^ D * T + 9 * P ^ 2 * T, ?_⟩
  intro X c L η B M B' M' h_step_24291 hη _ hY
  have hT : 0 ≤ T := (norm_nonneg _).trans (h_step_24291.2.1.2.1 0 (mem_closedBall_self zero_le_one))
  have hK1 : 1 ≤ K := hK ▸ le_max_left _ _
  have hK2 : (N : ℝ) * T ^ 2 ≤ K := hK ▸ le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have h_step_38920 : 0 ≤ (N : ℝ) * T := by positivity
  have h_step_17208 : 0 ≤ Q := hQ ▸ by positivity
  have h_step_23481 : 0 ≤ K ^ D := pow_nonneg hK0 D
  have hP0 : 0 ≤ P := hP ▸ add_nonneg h_step_17208 h_step_23481
  have hT' : T ≤ T + K ^ D * T + 9 * P ^ 2 * T := by
    have := mul_nonneg h_step_23481 hT
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 9 * P ^ 2) hT
    linarith
  obtain ⟨ν, hν⟩ : ∃ ν : ℂ → ℂ, ν = fun z => exp (-η z) := ⟨_, rfl⟩
  have h_step_27147 : X = fun z => ν z • (exp (η z) • X z) := by
    funext z
    rw [hν, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
  have h_step_27988 : AnalyticOnNhd ℂ ν (closedBall 0 1) := fun z hz => hν ▸ (hη z hz).neg.cexp
  have hM : ∀ z ∈ closedBall (0 : ℂ) 1, ‖M' z 0‖ ≤ T := fun z hz =>
    (norm_le_pi_norm (M' z) 0).trans (hY.2.2.2.2.1 z hz)
  have h_step_35907 : ∀ z ∈ closedBall (0 : ℂ) 1, M' z 0 ⬝ᵥ (exp (η z) • X z) = 1 := fun z hz => by
    simpa using (hY.1 z hz).2 0 0
  have h_step_33052 : ∀ z ∈ closedBall (0 : ℂ) 1, ν z = M' z 0 ⬝ᵥ X z := fun z hz => by
    have h := h_step_35907 z hz
    rw [dotProduct_smul, smul_eq_mul] at h
    simp only [hν]
    rw [← mul_one (exp (-η z)), ← h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  have h_step_54919 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖ν z‖ ≤ K := fun z hz => by
    rw [h_step_33052 z hz]
    refine (norm_le_lem_264 _ _).trans (le_trans ?_ hK2)
    have h2 : ‖X z‖ ≤ T := h_step_24291.2.1.2.1 z hz
    calc (N : ℝ) * ‖M' z 0‖ * ‖X z‖ ≤ N * T * T := by gcongr; exact hM z hz
      _ = N * T ^ 2 := by ring
  have h_step_40247 : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv ν z‖ ≤
      K * N * T * (‖deriv X z‖ + ‖deriv (fun z => exp (η z) • X z) z‖) := by
    intro z hz
    have aux_sym_1439 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h_step_53363 : DifferentiableAt ℂ (fun z => exp (η z) • X z) z := (hY.2.1.1 z aux_sym_1439).differentiableAt
    have hX' : deriv X z = ν z • deriv (fun z => exp (η z) • X z) z + deriv ν z • (exp (η z) • X z) := by
      have h : deriv X z = deriv (fun z => ν z • (exp (η z) • X z)) z := by rw [← h_step_27147]
      exact h.trans (deriv_smul (h_step_27988 z aux_sym_1439).differentiableAt h_step_53363)
    have h := congrArg (fun v => M' z 0 ⬝ᵥ v) hX'
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h_step_35907 z aux_sym_1439, mul_one] at h
    have hE : deriv ν z = M' z 0 ⬝ᵥ deriv X z - ν z * (M' z 0 ⬝ᵥ deriv (fun z => exp (η z) • X z) z) := by
      rw [h]; ring
    rw [hE]
    calc _ ≤ ‖M' z 0 ⬝ᵥ deriv X z‖ + ‖ν z‖ * ‖M' z 0 ⬝ᵥ deriv (fun z => exp (η z) • X z) z‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ N * T * ‖deriv X z‖ + K * (N * T * ‖deriv (fun z => exp (η z) • X z) z‖) := by
          gcongr
          · exact (norm_le_lem_264 _ _).trans (by gcongr; exact hM z aux_sym_1439)
          · exact h_step_54919 z aux_sym_1439
          · exact (norm_le_lem_264 _ _).trans (by gcongr; exact hM z aux_sym_1439)
      _ ≤ K * N * T * (‖deriv X z‖ + ‖deriv (fun z => exp (η z) • X z) z‖) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hK1) (mul_nonneg h_step_38920 (norm_nonneg (deriv X z)))]
  have aux_sym_5406 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ m ≤ D, ‖ν z‖ ^ m ≤ K ^ D := fun z hz m hm =>
    (pow_le_pow_left₀ (norm_nonneg _) (h_step_54919 z hz) m).trans (pow_le_pow_right₀ hK1 hm)
  have aux_sym_8921 : ∀ a, auxDef_2547 C a ≤ D := fun a => hD ▸ aux_le_lem_7832 C a
  have h_step_20551 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, AnalyticAt ℂ (fun x => L x a) z := fun z hz a =>
    (analyticAt_pi_iff (f := fun a x => L x a)).mp (h_step_24291.2.2.2.1 z hz) a
  refine ⟨fun z a => ν z ^ auxDef_2547 C a • L z a, fun z hz => ⟨?_, fun a b => ?_⟩, of_complex_norm_lem_11 hY.2.1 hT',
    of_complex_norm_lem_11 h_step_24291.2.2.1 hT', ?_, ?_, ?_⟩
  · exact mem_of_complex_lem_122 C.toCone (h_step_24291.1 z hz).1 (Complex.exp_ne_zero _)
  · rw [aux_eq_lem_11612, smul_dotProduct, dotProduct_smul, (h_step_24291.1 z hz).2 a b]
    split_ifs with hab
    · subst hab
      simp only [hν, smul_eq_mul, mul_one, ← mul_pow, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_pow]
    · simp
  · exact fun z hz => AnalyticAt.pi (f := fun a x => ν x ^ auxDef_2547 C a • L x a)
      fun a => ((h_step_27988 z hz).pow _).smul (h_step_20551 z hz a)
  · intro z hz
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    rw [norm_smul, norm_pow]
    calc ‖ν z‖ ^ auxDef_2547 C a * ‖L z a‖ ≤ K ^ D * T :=
          mul_le_mul (aux_sym_5406 z hz _ (aux_sym_8921 a)) ((norm_le_pi_norm (L z) a).trans (h_step_24291.2.2.2.2.1 z hz))
            (norm_nonneg _) h_step_23481
      _ ≤ T + K ^ D * T + 9 * P ^ 2 * T := by
          have := mul_nonneg (by positivity : (0 : ℝ) ≤ 9 * P ^ 2) hT
          linarith
  · have aux_sym_2202 : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (fun z a => ν z ^ auxDef_2547 C a • L z a) z‖ ^ 2 ≤
        3 * P ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv (fun z => exp (η z) • X z) z‖ ^ 2 + ‖deriv L z‖ ^ 2) := by
      intro z hz
      have aux_sym_1439 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      have aux_sym_2511 : HasDerivAt (fun z a => ν z ^ auxDef_2547 C a • L z a) (fun a => ν z ^ auxDef_2547 C a •
          deriv L z a + ((auxDef_2547 C a : ℂ) * ν z ^ (auxDef_2547 C a - 1) * deriv ν z) • L z a) z :=
        hasDerivAt_pi.2 fun a => ((h_step_27988 z aux_sym_1439).differentiableAt.hasDerivAt.pow (auxDef_2547 C a)).smul
          (hasDerivAt_pi.1 (h_step_24291.2.2.2.1 z aux_sym_1439).differentiableAt.hasDerivAt a)
      set x := ‖deriv X z‖
      set y := ‖deriv (fun z => exp (η z) • X z) z‖
      set l := ‖deriv L z‖
      have hx : 0 ≤ x := norm_nonneg _
      have hy : 0 ≤ y := norm_nonneg _
      have hl : 0 ≤ l := norm_nonneg _
      have hbound : ‖deriv (fun z a => ν z ^ auxDef_2547 C a • L z a) z‖ ≤ P * (x + y + l) := by
        rw [aux_sym_2511.deriv]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
        have e1 : (auxDef_2547 C a : ℝ) * ‖ν z‖ ^ (auxDef_2547 C a - 1) ≤ D * K ^ D :=
          mul_le_mul (by exact_mod_cast aux_sym_8921 a) (aux_sym_5406 z aux_sym_1439 _ (by have := aux_sym_8921 a; omega)) (by positivity)
            (by positivity)
        have e2 : ‖deriv ν z‖ * ‖L z a‖ ≤ K * N * T * (x + y) * T :=
          mul_le_mul (h_step_40247 z hz) ((norm_le_pi_norm (L z) a).trans (h_step_24291.2.2.2.2.1 z aux_sym_1439)) (norm_nonneg _)
            ((norm_nonneg _).trans (h_step_40247 z hz))
        have aux_sym_7858 : ‖ν z‖ ^ auxDef_2547 C a * ‖deriv L z a‖ ≤ K ^ D * l :=
          mul_le_mul (aux_sym_5406 z aux_sym_1439 _ (aux_sym_8921 a)) (norm_le_pi_norm (deriv L z) a) (norm_nonneg _) h_step_23481
        have aux_sym_755 : (auxDef_2547 C a : ℝ) * ‖ν z‖ ^ (auxDef_2547 C a - 1) * (‖deriv ν z‖ * ‖L z a‖) ≤
            D * K ^ D * (K * N * T * (x + y) * T) :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
        have aux_sym_6595 : (D : ℝ) * K ^ D * (K * N * T * (x + y) * T) = Q * (x + y) := by
          rw [hQ, pow_succ]; ring
        calc _ ≤ ‖ν z ^ auxDef_2547 C a • deriv L z a‖ +
              ‖((auxDef_2547 C a : ℂ) * ν z ^ (auxDef_2547 C a - 1) * deriv ν z) • L z a‖ := norm_add_le _ _
          _ = ‖ν z‖ ^ auxDef_2547 C a * ‖deriv L z a‖ +
              (auxDef_2547 C a : ℝ) * ‖ν z‖ ^ (auxDef_2547 C a - 1) * (‖deriv ν z‖ * ‖L z a‖) := by
            simp only [norm_smul, norm_mul, norm_pow, Complex.norm_natCast]; ring
          _ ≤ K ^ D * l + Q * (x + y) := by linarith
          _ ≤ P * (x + y + l) := by
            rw [hP]; nlinarith [mul_nonneg h_step_17208 hl, mul_nonneg h_step_23481 (add_nonneg hx hy)]
      have hs : (x + y + l) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + l ^ 2) := by
        nlinarith [sq_nonneg (x - y), sq_nonneg (y - l), sq_nonneg (x - l)]
      calc _ ≤ (P * (x + y + l)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = P ^ 2 * (x + y + l) ^ 2 := by ring
        _ ≤ P ^ 2 * (3 * (x ^ 2 + y ^ 2 + l ^ 2)) := mul_le_mul_of_nonneg_left hs (sq_nonneg P)
        _ = _ := by ring
    have hiX := integrable_dist_of_complex_lem (complex_deriv_lem_114 h_step_24291.2.1.1)
    have h_step_35546 := integrable_dist_of_complex_lem (complex_deriv_lem_114 hY.2.1.1)
    have h_step_52682 := integrable_dist_of_complex_lem (complex_deriv_lem_114 h_step_24291.2.2.2.1)
    calc _ ≤ ∫ z in ball (0 : ℂ) 1,
          3 * P ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv (fun z => exp (η z) • X z) z‖ ^ 2 + ‖deriv L z‖ ^ 2) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (((hiX.add h_step_35546).add h_step_52682).const_mul _)
          ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ aux_sym_2202))
      _ = 3 * P ^ 2 * ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) +
          (∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (η z) • X z) z‖ ^ 2) +
          ∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) := by
        have h_step_21924 : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv (fun z => exp (η z) • X z) z‖ ^ 2)
            (ball (0 : ℂ) 1) := hiX.add h_step_35546
        rw [integral_const_mul, integral_add h_step_21924 h_step_52682, integral_add hiX h_step_35546]
      _ ≤ 3 * P ^ 2 * (T + T + T) := by
        gcongr
        · exact h_step_24291.2.1.2.2
        · exact hY.2.1.2.2
        · exact h_step_24291.2.2.2.2.2
      _ ≤ T + K ^ D * T + 9 * P ^ 2 * T := by
        have := mul_nonneg h_step_23481 hT
        nlinarith

end aux_sym_5167.AuxNs5459.AuxNs376

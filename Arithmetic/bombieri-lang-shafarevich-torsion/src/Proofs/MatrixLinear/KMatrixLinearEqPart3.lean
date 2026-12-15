import Proofs.MatrixLinear.KMatrixLinearNs1282

namespace CoreArithmeticNs1168.K

open Complex Matrix Topology Filter

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

theorem matrix_linear_eq_lem_4958 (s t : ℂ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [mul_add, exp_add]

theorem matrix_linear_ne_zero_lem_322 : ex 0 = 1 := by simp [ex]

theorem matrix_linear_ne_zero_lem_362 (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem matrix_linear_eq_lem_3028 (N : ℤ) : ex N = (-1 : ℂ) ^ N := by
  unfold ex; rw [mul_comm, exp_int_mul, exp_pi_mul_I]

theorem sum_prod_mem_lem_78 (N : ℤ) : ex (2 * N) = 1 := by
  unfold ex
  rw [← exp_int_mul_two_pi_mul_I N]; congr 1; ring

theorem sum_prod_mem_lem_24 {α : Type} (s : Finset α) (t : α → ℂ) :
    ex (∑ i ∈ s, t i) = ∏ i ∈ s, ex (t i) := by
  unfold ex; rw [Finset.mul_sum, exp_sum]

theorem diff_exp_norm_eq_lem_2 (t : ℂ) : ‖ex t‖ = Real.exp (-(Real.pi * t.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp

theorem diff_eq_lem_84 : Differentiable ℂ ex := by
  unfold ex; fun_prop

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_eq_lem_7634 (a b : n → ℝ) : artinGaloisDef_132 (a + b) = artinGaloisDef_132 a + artinGaloisDef_132 b := by
  funext i; simp [artinGaloisDef_132]

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_eq_lem_13724 (a : n → ℝ) : artinGaloisDef_132 (-a) = -artinGaloisDef_132 a := by
  funext i; simp [artinGaloisDef_132]

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_eq_lem_558 (c : ℝ) (a : n → ℝ) : artinGaloisDef_132 (c • a) = (c : ℂ) • artinGaloisDef_132 a := by
  funext i; simp [artinGaloisDef_132]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_3812 (a b : n → ℝ) : artinGaloisDef_132 a ⬝ᵥ artinGaloisDef_132 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [artinGaloisDef_132, dotProduct]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_7036 (a b : V n) : convex_measure_exists_lem_240 Ω (a + b) = convex_measure_exists_lem_240 Ω a + convex_measure_exists_lem_240 Ω b := by
  simp only [convex_measure_exists_lem_240, Prod.fst_add, Prod.snd_add, matrix_linear_eq_lem_7634, mulVec_add]; abel

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_3146 (a : V n) : convex_measure_exists_lem_240 Ω (-a) = -convex_measure_exists_lem_240 Ω a := by
  simp only [convex_measure_exists_lem_240, Prod.fst_neg, Prod.snd_neg, matrix_linear_eq_lem_13724, mulVec_neg]; abel

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_5394 (c : ℝ) (a : V n) : convex_measure_exists_lem_240 Ω (c • a) = (c : ℂ) • convex_measure_exists_lem_240 Ω a := by
  simp only [convex_measure_exists_lem_240, Prod.smul_fst, Prod.smul_snd, matrix_linear_eq_lem_558, mulVec_smul, smul_add]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_12170 (h : Ω.IsSymm) (x y : n → ℂ) : x ⬝ᵥ Ω *ᵥ y = y ⬝ᵥ Ω *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_1368 (h : Ω.IsSymm) (a b : V n) :
    artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω b = artinGaloisDef_132 b.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a + sym a b := by
  simp only [convex_measure_exists_lem_240, dotProduct_add, sym, matrix_linear_eq_lem_3812]
  rw [matrix_linear_eq_lem_12170 h (artinGaloisDef_132 a.1), dotProduct_comm b.1 a.2]
  push_cast; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_zero_lem_1178 (a b : V n) : sym b a = -sym a b := by
  simp only [sym]; rw [dotProduct_comm b.1, dotProduct_comm b.2]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_zero_lem_1304 (a : V n) : sym a a = 0 := by
  simp only [sym]; rw [dotProduct_comm a.1]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_4258 (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_10470 (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_10952 (c : ℝ) (a b : V n) : sym (c • a) b = c * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_4620 (c : ℝ) (a b : V n) : sym a (c • b) = c * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_9828 (l l' : (n → ℤ) × (n → ℤ)) :
    sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) (polynomial_rings_ne_zero_of_matrix_abs_lem l') = ((l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) : ℝ) := by
  simp [sym, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_8408 (x : n → ℝ) (z : n → ℂ) : (artinGaloisDef_132 x ⬝ᵥ z).im = x ⬝ᵥ fun i => (z i).im := by
  simp [artinGaloisDef_132, dotProduct]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_12622 (x : n → ℝ) : (fun i => ((Ω *ᵥ artinGaloisDef_132 x) i).im) = Ω.map im *ᵥ x := by
  funext i; simp [artinGaloisDef_132, mulVec, dotProduct]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_5640 (h : Ω.IsSymm) (z : n → ℂ) (l : (n → ℤ) × (n → ℤ)) :
    matrixLinearDef_20 Ω (z + convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l)) =
      ex (-(artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ (Ω *ᵥ artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 + 2 • z))) * matrixLinearDef_20 Ω z := by
  unfold matrixLinearDef_20
  conv_rhs => rw [← (Equiv.addRight l.1).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← matrix_linear_eq_lem_4958]
  have e1 : (fun i => (((Equiv.addRight l.1) m i : ℤ) : ℂ)) =
      (fun i => (m i : ℂ)) + artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 := by
    funext i; simp [artinGaloisDef_132, polynomial_rings_ne_zero_of_matrix_abs_lem]
  have e2 : (fun i => (m i : ℂ)) ⬝ᵥ artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).2 = ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    simp [artinGaloisDef_132, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct]
  rw [e1]
  have matrix_linear_eq_lem_9940 : (fun i => (m i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (m i : ℂ)) + 2 • (z + convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l))) =
      (-(artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ (Ω *ᵥ artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 + 2 • z)) +
      ((fun i => (m i : ℂ)) + artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1) ⬝ᵥ
        (Ω *ᵥ ((fun i => (m i : ℂ)) + artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1) + 2 • z)) + 2 * ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [← e2]
    simp only [convex_measure_exists_lem_240, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
    rw [matrix_linear_eq_lem_12170 h (artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1) (fun i => (m i : ℂ))]
    ring
  rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_4958, sum_prod_mem_lem_78, mul_one]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_1004 (z : n → ℂ) : matrixLinearDef_20 Ω (-z) = matrixLinearDef_20 Ω z := by
  unfold matrixLinearDef_20
  rw [← (Equiv.neg (n → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have e1 : (fun i => (((Equiv.neg (n → ℤ)) m i : ℤ) : ℂ)) = -(fun i => (m i : ℂ)) := by
    funext i; simp
  rw [e1]
  congr 1
  simp only [two_smul, mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]

theorem exp_abs_sum_eq_lem_2 : Summable fun l : n → ℤ => Real.exp (-∑ i, |(l i : ℝ)|) := by
  have h1 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  refine summable_of_sum_le (c := ∏ _i : n, ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
    (fun l => (Real.exp_pos _).le) fun s => ?_
  set t : Finset ℤ := s.biUnion fun l => Finset.univ.image l with ht
  have hs : s ⊆ Fintype.piFinset fun _ : n => t := by
    intro l hl
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  calc ∑ l ∈ s, Real.exp (-∑ i, |(l i : ℝ)|)
      ≤ ∑ l ∈ Fintype.piFinset fun _ : n => t, Real.exp (-∑ i, |(l i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ _i : n, ∑ k ∈ t, Real.exp (-|(k : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun _ _ => h1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

omit [DecidableEq n] in
theorem abs_sum_le_of_matrix_lem {Y : Matrix n n ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : n → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    hc.continuousOn fun x hx => by
      have : x ≠ 0 := by rintro rfl; simp at hx
      simpa using h.dotProduct_mulVec_pos this
  set N : ℝ := Fintype.card n + 1 with hN
  have MatrixLinearNs996 : 0 < N := by positivity
  refine ⟨c / N ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  have abelianHeightsDef_526 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hc (‖x‖⁻¹ • x) (by simp [norm_smul, abelianHeightsDef_526.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
  have h2 : c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h3 : ∑ i, |x i| ≤ N * ‖x‖ := by
    calc ∑ i, |x i| ≤ ∑ _i : n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
      _ = Fintype.card n * ‖x‖ := by simp
      _ ≤ _ := by rw [hN]; nlinarith
  have h4 : (∑ i, |x i|) ^ 2 ≤ (N * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h3 2
  calc c / N ^ 2 * (∑ i, |x i|) ^ 2 ≤ c / N ^ 2 * (N * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h2

omit [DecidableEq n] in
theorem abs_sum_le_lem_168 (x y : n → ℝ) {R : ℝ} (h : ∀ i, |y i| ≤ R) :
    |x ⬝ᵥ y| ≤ R * ∑ i, |x i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq n] in
theorem exp_norm_le_of_matrix_lem_34 {Y : Matrix n n ℝ} {c R : ℝ} (c0 : 0 < c)
    (hY : ∀ x : n → ℝ, 2 * c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x)
    (h_step_hyp_61992 : ∀ i j, |(Ω i j).im - Y i j| ≤ c) {z : n → ℂ} (hz : ∀ i, |(z i).im| ≤ R) (l : n → ℤ) :
    ‖ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))‖ ≤
      Real.exp (Real.pi * ((2 * R + 1) ^ 2 / (4 * c))) * Real.exp (-∑ i, |(l i : ℝ)|) := by
  set x : n → ℝ := fun i => l i with hx
  have e : (fun i => (l i : ℂ)) = artinGaloisDef_132 x := by funext i; simp [artinGaloisDef_132, hx]
  rw [e, diff_exp_norm_eq_lem_2, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + -∑ i, |x i|
  set s := ∑ i, |x i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : (artinGaloisDef_132 x ⬝ᵥ (Ω *ᵥ artinGaloisDef_132 x + 2 • z)).im =
      x ⬝ᵥ Y *ᵥ x + x ⬝ᵥ (Ω.map im - Y) *ᵥ x + 2 * x ⬝ᵥ fun i => (z i).im := by
    rw [two_smul, dotProduct_add, dotProduct_add, add_im, add_im, matrix_linear_eq_lem_8408, matrix_linear_eq_lem_8408,
      matrix_linear_eq_lem_12622, sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY x
  have h2 : |x ⬝ᵥ (Ω.map im - Y) *ᵥ x| ≤ c * s * s := by
    refine abs_sum_le_lem_168 _ _ fun i => ?_
    change |(Ω.map im - Y) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact abs_sum_le_lem_168 _ _ fun j => by simpa using h_step_hyp_61992 i j
  have h3 : |x ⬝ᵥ fun i => (z i).im| ≤ R * s := abs_sum_le_lem_168 _ _ hz
  have h4 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 - 2 * R * s := by
    have : 0 ≤ (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (2 * R + 1) * s + (2 * R + 1) ^ 2 / (4 * c) := by field_simp; ring
    rw [e] at this; linarith
  have h5 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ (artinGaloisDef_132 x ⬝ᵥ (Ω *ᵥ artinGaloisDef_132 x + 2 • z)).im := by
    rw [e2]
    have := (abs_le.1 h2).1
    have := (abs_le.1 h3).1
    rw [← hs] at h1
    nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
  nlinarith

end CoreArithmeticNs1168.K

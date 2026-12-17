import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Proofs.MvPolynomial.MvpolyMatrixLinearMap8

namespace aux_sym_4781.AuxNs5210

open Complex Matrix Topology Filter

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

theorem eq_of_complex_lem_1045 (s t : ℂ) : complexExpDef_7 (s + t) = complexExpDef_7 s * complexExpDef_7 t := by
  unfold complexExpDef_7; rw [mul_add, exp_add]

theorem aux_eq_lem_15405 : complexExpDef_7 0 = 1 := by simp [complexExpDef_7]

theorem ne_zero_of_complex_lem_14 (t : ℂ) : complexExpDef_7 t ≠ 0 := exp_ne_zero _

theorem complex_eq_lem_578 (N : ℤ) : complexExpDef_7 N = (-1 : ℂ) ^ N := by
  unfold complexExpDef_7; rw [mul_comm, exp_int_mul, exp_pi_mul_I]

theorem aux_eq_lem_8318 (N : ℤ) : complexExpDef_7 (2 * N) = 1 := by
  unfold complexExpDef_7
  rw [← exp_int_mul_two_pi_mul_I N]; congr 1; ring

theorem sum_prod_eq_of_complex_lem_13 {α : Type} (s : Finset α) (t : α → ℂ) :
    complexExpDef_7 (∑ i ∈ s, t i) = ∏ i ∈ s, complexExpDef_7 (t i) := by
  unfold complexExpDef_7; rw [Finset.mul_sum, exp_sum]

theorem norm_exp_eq_of_complex_lem_7 (t : ℂ) : ‖complexExpDef_7 t‖ = Real.exp (-(Real.pi * t.im)) := by
  unfold complexExpDef_7; rw [norm_exp]; congr 1; simp

theorem complex_deriv_lem_52 : Differentiable ℂ complexExpDef_7 := by
  unfold complexExpDef_7; fun_prop

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_15005 (a b : n → ℝ) :
    complexDef_592 (a + b) = complexDef_592 a + complexDef_592 b := by
  funext i; simp [complexDef_592]

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_3020 (a : n → ℝ) : complexDef_592 (-a) = -complexDef_592 a := by
  funext i; simp [complexDef_592]

omit [Fintype n] [DecidableEq n] in
theorem complex_eq_lem_749 (c : ℝ) (a : n → ℝ) :
    complexDef_592 (c • a) = (c : ℂ) • complexDef_592 a := by
  funext i; simp [complexDef_592]

omit [DecidableEq n] in
theorem complex_eq_lem_435 (a b : n → ℝ) :
    complexDef_592 a ⬝ᵥ complexDef_592 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [complexDef_592, dotProduct]

omit [DecidableEq n] in
theorem aux_eq_lem_8354 (a b : auxDef_5114 n) :
    matrixComplexDef_131 Ω (a + b) = matrixComplexDef_131 Ω a + matrixComplexDef_131 Ω b := by
  simp only [matrixComplexDef_131, Prod.fst_add, Prod.snd_add, aux_eq_lem_15005, mulVec_add]; abel

omit [DecidableEq n] in
theorem aux_eq_lem_2546 (a : auxDef_5114 n) : matrixComplexDef_131 Ω (-a) = -matrixComplexDef_131 Ω a := by
  simp only [matrixComplexDef_131, Prod.fst_neg, Prod.snd_neg, aux_eq_lem_3020, mulVec_neg]; abel

omit [DecidableEq n] in
theorem complex_eq_lem_556 (c : ℝ) (a : auxDef_5114 n) :
    matrixComplexDef_131 Ω (c • a) = (c : ℂ) • matrixComplexDef_131 Ω a := by
  simp only [matrixComplexDef_131, Prod.smul_fst, Prod.smul_snd, complex_eq_lem_749, mulVec_smul, smul_add]

omit [DecidableEq n] in
theorem eq_of_complex_lem_152 (h : Ω.IsSymm) (x y : n → ℂ) :
    x ⬝ᵥ Ω *ᵥ y = y ⬝ᵥ Ω *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

omit [DecidableEq n] in
theorem aux_eq_lem_1375 (h : Ω.IsSymm) (a b : auxDef_5114 n) :
    complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω b = complexDef_592 b.1 ⬝ᵥ matrixComplexDef_131 Ω a + auxDef_850 a
      b := by
  simp only [matrixComplexDef_131, dotProduct_add, auxDef_850, complex_eq_lem_435]
  rw [eq_of_complex_lem_152 h (complexDef_592 a.1), dotProduct_comm b.1 a.2]
  push_cast; ring

omit [DecidableEq n] in
theorem aux_eq_lem_3594 (a b : auxDef_5114 n) : auxDef_850 b a = -auxDef_850 a b := by
  simp only [auxDef_850]; rw [dotProduct_comm b.1, dotProduct_comm b.2]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_14358 (a b c : auxDef_5114 n) :
    auxDef_850 (a + b) c = auxDef_850 a c + auxDef_850 b c := by
  simp only [auxDef_850, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_13444 (a b c : auxDef_5114 n) :
    auxDef_850 a (b + c) = auxDef_850 a b + auxDef_850 a c := by
  simp only [auxDef_850, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_9340 (c : ℝ) (a b : auxDef_5114 n) :
    auxDef_850 (c • a) b = c * auxDef_850 a b := by
  simp only [auxDef_850, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_6360 (c : ℝ) (a b : auxDef_5114 n) :
    auxDef_850 a (c • b) = c * auxDef_850 a b := by
  simp only [auxDef_850, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem aux_lem_4236 (l l' : (n → ℤ) × (n → ℤ)) :
    auxDef_850 (aux_sym_1429 l) (aux_sym_1429 l') =
      ((l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) : ℝ) := by
  simp [auxDef_850, aux_sym_1429, dotProduct]

omit [DecidableEq n] in
theorem eq_of_complex_lem_493 (x : n → ℝ) (z : n → ℂ) :
    (complexDef_592 x ⬝ᵥ z).im = x ⬝ᵥ fun i => (z i).im := by
  simp [complexDef_592, dotProduct]

omit [DecidableEq n] in
theorem aux_eq_lem_7457 (x : n → ℝ) :
    (fun i => ((Ω *ᵥ complexDef_592 x) i).im) = Ω.map im *ᵥ x := by
  funext i; simp [complexDef_592, mulVec, dotProduct]

omit [DecidableEq n] in
theorem of_complex_lem_117 (h : Ω.IsSymm) (z : n → ℂ) (l : (n → ℤ) × (n → ℤ)) :
    matrixComplexSumDef_18 Ω (z + matrixComplexDef_131 Ω (aux_sym_1429 l)) =
      complexExpDef_7 (-(complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ
        (Ω *ᵥ complexDef_592 (aux_sym_1429 l).1 + 2 • z))) * matrixComplexSumDef_18 Ω z := by
  unfold matrixComplexSumDef_18
  conv_rhs => rw [← (Equiv.addRight l.1).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← eq_of_complex_lem_1045]
  have e1 : (fun i => (((Equiv.addRight l.1) m i : ℤ) : ℂ)) =
      (fun i => (m i : ℂ)) + complexDef_592 (aux_sym_1429 l).1 := by
    funext i; simp [complexDef_592, aux_sym_1429]
  have e2 : (fun i => (m i : ℂ)) ⬝ᵥ complexDef_592 (aux_sym_1429 l).2 = ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    simp [complexDef_592, aux_sym_1429, dotProduct]
  rw [e1]
  have aux_sym_7858 : (fun i => (m i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
    (m i : ℂ)) + 2 • (z + matrixComplexDef_131 Ω (aux_sym_1429 l))) =
      (-(complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ (Ω *ᵥ complexDef_592 (aux_sym_1429 l).1 + 2 • z)) +
      ((fun i => (m i : ℂ)) + complexDef_592 (aux_sym_1429 l).1) ⬝ᵥ
        (Ω *ᵥ ((fun i => (m i : ℂ)) + complexDef_592 (aux_sym_1429 l).1) + 2 • z)) + 2 *
          ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [← e2]
    simp only [matrixComplexDef_131, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
    rw [eq_of_complex_lem_152 h (complexDef_592 (aux_sym_1429 l).1) (fun i => (m i : ℂ))]
    ring
  rw [aux_sym_7858, eq_of_complex_lem_1045, aux_eq_lem_8318, mul_one]

omit [DecidableEq n] in
theorem eq_of_complex_lem_61 (z : n → ℂ) : matrixComplexSumDef_18 Ω (-z) = matrixComplexSumDef_18 Ω z := by
  unfold matrixComplexSumDef_18
  rw [← (Equiv.neg (n → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have e1 : (fun i => (((Equiv.neg (n → ℤ)) m i : ℤ) : ℂ)) = -(fun i => (m i : ℂ)) := by
    funext i; simp
  rw [e1]
  congr 1
  simp only [two_smul, mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]

theorem exp_sum_lem_4 : Summable fun l : n → ℤ => Real.exp (-∑ i, |(l i : ℝ)|) := by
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
theorem sum_le_of_matrix_lem_5 {Y : Matrix n n ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : n → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    hc.continuousOn fun x hx => by
      have : x ≠ 0 := by rintro rfl; simp at hx
      simpa using h.dotProduct_mulVec_pos this
  set N : ℝ := Fintype.card n + 1 with hN
  have aux_sym_3759 : 0 < N := by positivity
  refine ⟨c / N ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  have aux_sym_6612 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hc (‖x‖⁻¹ • x) (by simp [norm_smul, aux_sym_6612.ne'])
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
theorem sum_le_lem_296 (x y : n → ℝ) {R : ℝ} (h : ∀ i, |y i| ≤ R) :
    |x ⬝ᵥ y| ≤ R * ∑ i, |x i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq n] in
theorem norm_le_lem_200 {Y : Matrix n n ℝ} {c R : ℝ} (c0 : 0 < c)
    (hY : ∀ x : n → ℝ, 2 * c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x)
    (h_step_54887 : ∀ i j, |(Ω i j).im - Y i j| ≤ c) {z : n → ℂ} (hz : ∀ i, |(z i).im| ≤ R) (l : n → ℤ) :
    ‖complexExpDef_7 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))‖ ≤
      Real.exp (Real.pi * ((2 * R + 1) ^ 2 / (4 * c))) * Real.exp (-∑ i, |(l i : ℝ)|) := by
  set x : n → ℝ := fun i => l i with hx
  have e : (fun i => (l i : ℂ)) = complexDef_592 x := by funext i; simp [complexDef_592, hx]
  rw [e, norm_exp_eq_of_complex_lem_7, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + -∑ i, |x i|
  set s := ∑ i, |x i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : (complexDef_592 x ⬝ᵥ (Ω *ᵥ complexDef_592 x + 2 • z)).im =
      x ⬝ᵥ Y *ᵥ x + x ⬝ᵥ (Ω.map im - Y) *ᵥ x + 2 * x ⬝ᵥ fun i => (z i).im := by
    rw [two_smul, dotProduct_add, dotProduct_add, add_im, add_im, eq_of_complex_lem_493,
      eq_of_complex_lem_493,
      aux_eq_lem_7457, sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY x
  have h2 : |x ⬝ᵥ (Ω.map im - Y) *ᵥ x| ≤ c * s * s := by
    refine sum_le_lem_296 _ _ fun i => ?_
    change |(Ω.map im - Y) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact sum_le_lem_296 _ _ fun j => by simpa using h_step_54887 i j
  have h3 : |x ⬝ᵥ fun i => (z i).im| ≤ R * s := sum_le_lem_296 _ _ hz
  have h4 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 - 2 * R * s := by
    have : 0 ≤ (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (2 * R + 1) * s + (2 * R + 1) ^ 2 / (4 * c) := by field_simp; ring
    rw [e] at this; linarith
  have h5 : s - (2 * R + 1) ^ 2 / (4 * c) ≤
    (complexDef_592 x ⬝ᵥ (Ω *ᵥ complexDef_592 x + 2 • z)).im := by
    rw [e2]
    have := (abs_le.1 h2).1
    have := (abs_le.1 h3).1
    rw [← hs] at h1
    nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
  nlinarith

end aux_sym_4781.AuxNs5210

namespace aux_sym_4781.AuxNs5210

open Matrix MvPolynomial
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ →
    k} {θ : auxDef_12653 n → k}

def linearMapDef_52 (n : Type) [Fintype n] : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ auxDef_2073
  (fun a b c => by simp only [auxDef_2073, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by
    simp only [auxDef_2073, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [auxDef_2073, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by
    simp only [auxDef_2073, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_12395 (a b : auxDef_12653 n) :
    auxDef_2073 a b = linearMapDef_52 n a b := rfl

omit [DecidableEq n] in
theorem aux_eq_lem_4472 (a b : auxDef_12653 n) :
    linearMapDef_52 n a b = -linearMapDef_52 n b a := by
  simp only [← aux_eq_lem_12395, auxDef_2073, dotProduct_comm a.1,
    dotProduct_comm a.2]; ring

def auxDef_2182 (z : (n → ℤ) × (n → ℤ)) : auxDef_12653 n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem aux_iff_lem_1884 {l : auxDef_12653 n} :
    l ∈ auxDef_6338 n ↔ ∃ z, l = auxDef_2182 z := by
  simp only [auxDef_6338, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_14103 {m : ℕ} (hm : m ≠ 0) (b : auxDef_246 n m) :
    m • auxDef_8180 b = auxDef_2182 (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [auxDef_8180, auxDef_2182] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem aux_mem_lem_1873 {m : ℕ} (hm : m ≠ 0) (b : auxDef_246 n m) :
    m • auxDef_8180 b ∈ auxDef_6338 n :=
  aux_iff_lem_1884.2 ⟨_, aux_eq_lem_14103 hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem aux_mem_lem_1795 {a : auxDef_12653 n} (h : r • a ∈ auxDef_6338 n) :
    r ^ 2 • a ∈ auxDef_6338 n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_13156 {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : auxDef_12653 n}
    (h : m • β = auxDef_2182 z) :
    ∃ b : auxDef_246 n m, β - auxDef_8180 b ∈ auxDef_6338 n ∧ ∀ i,
      ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), aux_iff_lem_1884.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [auxDef_2182] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [auxDef_2182] using congrFun (congrArg Prod.snd h) i)

def auxDef_8238 (e : ℚ → k) (θ : auxDef_12653 n → k) (A β : auxDef_12653 n) : k :=
  e (auxDef_2073 β A) * θ (A + β)

variable (h : AuxNs2352 r e θ)
include h

theorem aux_eq_lem_3878 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem aux_ne_zero_lem_113 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, aux_eq_lem_3878 h]))

theorem sum_prod_eq_of_finset_lem_27 {J : Type} (s : Finset J) (f : J → ℚ) :
    ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_lem_3878 h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem aux_eq_lem_8613 (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [aux_eq_lem_3878 h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by
      push_cast; ring] at this
    rw [← this, ih]

theorem aux_eq_lem_5484 (A β : auxDef_12653 n) :
    auxDef_8238 e θ (-A) (-β) = auxDef_8238 e θ A β := by
  rw [auxDef_8238, auxDef_8238, ← neg_add, h.even, aux_eq_lem_12395,
    aux_eq_lem_12395]
  simp

theorem aux_eq_lem_3905 (β : auxDef_12653 n) : auxDef_8238 e θ 0 β = θ β := by
  rw [auxDef_8238, aux_eq_lem_12395, map_zero, aux_eq_lem_3878 h, zero_add, one_mul]

theorem aux_ne_zero_lem_996 {β β' : auxDef_12653 n} (hl : β - β' ∈ auxDef_6338 n) :
    ∃ u, u ≠ 0 ∧ ∀ A, auxDef_8238 e θ A β = u * auxDef_8238 e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + auxDef_2073 β' l), aux_ne_zero_lem_113 h _, fun A => ?_⟩
  rw [auxDef_8238, auxDef_8238, ← add_assoc, h.aux_sym_5201 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [aux_eq_lem_12395, map_add, LinearMap.add_apply, aux_eq_lem_4472 l A]
  congr 2
  ring

theorem sum_prod_eq_of_card_lem_2 (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J]
    (aux_sym_5952 : Fintype.card J = 2 * r)
    (β : J → auxDef_12653 n) (h₁ : ∀ j, r ^ 2 • β j ∈ auxDef_6338 n) (h₂ : r • ∑ j,
      β j ∈ auxDef_6338 n) :
    ∃ (κ : auxDef_246 n r → k) (ι : auxDef_246 n r → J → auxDef_246 n (r ^ 2)),
      ∀ (A : J → auxDef_12653 n) (B : auxDef_12653 n),
      ∑ j, A j = r • B → ∏ j, auxDef_8238 e θ (A j) (β j) = ∑ b, κ b * ∏ j,
        auxDef_8238 e θ (A j - B) (auxDef_8180 (ι b j)) := by
  have aux_sym_6612 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.aux_sym_9317
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ aux_sym_6612]⟩
  have : ∀ (b : auxDef_246 n r) j, ∃ i : auxDef_246 n (r ^ 2), ∃ u, ∀ A,
      auxDef_8238 e θ A (β j - δ + auxDef_8180 b) = u * auxDef_8238 e θ A
        (auxDef_8180 i) := fun b j => by
    obtain ⟨z, hz⟩ :=
      aux_iff_lem_1884.1
      (show r ^ 2 • (β j - δ + auxDef_8180 b) ∈ auxDef_6338 n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by
        rwa [sq, mul_smul,
          ← hδ])) (aux_mem_lem_1795 (aux_mem_lem_1873 hr b)))
    obtain ⟨i, h1, -⟩ := aux_eq_lem_13156 (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := aux_ne_zero_lem_996 h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - auxDef_2073 (auxDef_8180 b)
    (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq aux_sym_5952).symm
  have s1 : ∀ (A : J → auxDef_12653 n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) :=
    fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, aux_sym_5952]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j =>
    θ (A j - B + (β j - δ) + auxDef_8180 (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ aux_sym_6612]
    abel
  simp only [e2] at e1
  simp only [auxDef_8238, Finset.prod_mul_distrib, sum_prod_eq_of_finset_lem_27 h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have aux_sym_7858 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [auxDef_8238, Finset.prod_mul_distrib, sum_prod_eq_of_finset_lem_27 h,
    ← add_assoc] at aux_sym_7858
  simp only [add_sub_assoc'] at aux_sym_7858 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← aux_sym_7858]
  have aux_sym_755 : ∑ j, auxDef_2073 (β j) (A j) + (c b + auxDef_2073 (auxDef_8180 b)
    (-(r • (B + δ)))) =
      c b - auxDef_2073 (auxDef_8180 b) (r • δ) + ∑ j,
        auxDef_2073 (β j - δ + auxDef_8180 b) (A j - B) := by
    simp only [aux_eq_lem_12395, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, aux_sym_5952]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, aux_sym_755, h.add]
  ring

end

end aux_sym_4781.AuxNs5210

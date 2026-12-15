import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix124
import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44Part2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem exp_abs_sum_le_lem_12 {t : ℝ} (ht : 0 < t) (v : ℝ) (s : Finset ℤ) :
    ∑ l ∈ s, Real.exp (-(t * |v + l|)) ≤ 2 + 2 / t := by
  have abelianHeightsDef_526 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have r1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have hg := hasSum_geometric_of_lt_one abelianHeightsDef_526 r1
  have hs := (Equiv.addRight ⌊v⌋).hasSum_iff.2 (hg.int_rec hg)
  have h_abs_hyp_36 : ∀ m : ℤ, Real.exp (-(t * |Int.fract v + m|)) ≤
      (Int.rec (fun n => Real.exp (-t) ^ n) (fun n => Real.exp (-t) ^ n) m : ℝ) := by
    have key : ∀ (n : ℕ) (y : ℝ), (n : ℝ) ≤ |y| → Real.exp (-(t * |y|)) ≤ Real.exp (-t) ^ n :=
      fun n y h => by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by nlinarith)
    have linear_recurrence_eq_lem_96 := Int.fract_nonneg v
    have f1 := Int.fract_lt_one v
    rintro (n | n)
    · refine key n _ (le_trans ?_ (le_abs_self _))
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      linarith
    · refine key n _ (le_trans ?_ (neg_le_abs _))
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      linarith
  have hle : (1 - Real.exp (-t))⁻¹ ≤ 1 + 1 / t := by
    have h1 : Real.exp (-t) * (t + 1) ≤ 1 := by
      calc Real.exp (-t) * (t + 1) ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) abelianHeightsDef_526
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [inv_le_iff_one_le_mul₀ (by linarith), show 1 + 1 / t = (t + 1) / t by
      field_simp, div_mul_eq_mul_div,
      one_le_div ht]
    nlinarith
  refine le_trans ?_ ((sum_le_hasSum s (fun l _ => ?_) hs).trans ?_)
  · refine Finset.sum_le_sum fun l _ => le_trans (le_of_eq ?_) (h_abs_hyp_36 (l + ⌊v⌋))
    rw [Int.cast_add, Int.fract]
    congr 4
    ring
  · exact (Real.exp_pos _).le.trans (h_abs_hyp_36 (l + ⌊v⌋))
  · calc _ ≤ (1 + 1 / t) + (1 + 1 / t) := add_le_add hle hle
      _ = _ := by ring

omit [DecidableEq ν] in
theorem exp_card_abs_le_lem_6 {t : ℝ} (ht : 0 < t) (v : ν → ℝ) :
    (Summable fun l : ν → ℤ => Real.exp (-(t * ∑ i, |v i + l i|))) ∧
      ∑' l : ν → ℤ, Real.exp (-(t * ∑ i, |v i + l i|)) ≤ (2 + 2 / t) ^ Fintype.card ν := by
  classical
  have key : ∀ s : Finset (ν → ℤ), ∑ l ∈ s,
    Real.exp (-(t * ∑ i, |v i + l i|)) ≤ (2 + 2 / t) ^ Fintype.card ν := by
    intro s
    set u : Finset ℤ := s.biUnion fun l => Finset.univ.image l
    have hs : s ⊆ Fintype.piFinset fun _ : ν => u := fun l hl =>
      Fintype.mem_piFinset.2 fun i => Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i,
        Finset.mem_univ _, rfl⟩⟩
    calc ∑ l ∈ s, Real.exp (-(t * ∑ i, |v i + l i|))
        ≤ ∑ l ∈ Fintype.piFinset fun _ : ν => u, Real.exp (-(t * ∑ i, |v i + l i|)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
      _ = ∏ i : ν, ∑ k ∈ u, Real.exp (-(t * |v i + k|)) := by
          rw [Finset.prod_univ_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ _i : ν, (2 + 2 / t) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
            fun i _ => exp_abs_sum_le_lem_12 ht (v i) u
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  exact ⟨summable_of_sum_le (fun _ => (Real.exp_pos _).le) key,
    Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) key⟩

omit [DecidableEq ν] in
theorem exp_card_abs_le_lem_4 (v : ν → ℝ) : (Summable fun l : ν → ℤ => Real.exp (-∑ i, |v i + l i|)) ∧
    ∑' l : ν → ℤ, Real.exp (-∑ i, |v i + l i|) ≤ 4 ^ Fintype.card ν := by
  simpa only [one_mul, show (2 : ℝ) + 2 / 1 = 4 by norm_num] using exp_card_abs_le_lem_6 one_pos v

omit [DecidableEq ν] in
theorem exp_norm_eq_lem_10 (s x : ν → ℝ) : ‖matrixMatrixDef_96 Ω s x‖ = Real.exp (-(Real.pi * matrixMatrixDef_162 Ω x)) := by
  have h : (matrixDef_856 x ⬝ᵥ Ω *ᵥ matrixDef_856 x).im = matrixMatrixDef_162 Ω x := by
    simp [matrixMatrixDef_162, matrixDef_856, dotProduct, mulVec, Complex.im_sum]
  rw [matrixMatrixDef_96, diff_exp_norm_eq_lem, add_im, h]
  simp [matrixDef_856, dotProduct, Complex.im_sum]

omit [DecidableEq ν] in
theorem convex_measure_le_lem_4236 (h : (Ω.map im).PosDef) : ∃ K, WittSubspaceWeightNs2 K Ω := by
  obtain ⟨c, c0, hc⟩ := abs_sum_le_of_matrix_lem_2 h
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / c)
  refine ⟨K, fun x => ?_⟩
  have h1 : ∑ i, x i ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ =>
      abs_nonneg (x i)
  have h2 : 1 ≤ K * c := (div_le_iff₀ c0).1 hK
  calc ∑ i, x i ^ 2 ≤ K * c * (∑ i, |x i|) ^ 2 := h1.trans (le_mul_of_one_le_left (sq_nonneg _) h2)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc x) K.cast_nonneg

omit [DecidableEq ν] in
theorem WittSubspaceWeightNs2.absDef_314 {K : ℕ} (k : WittSubspaceWeightNs2 K Ω) (h : Ω.IsSymm) : ComplexAnalyticNs12 Ω := by
  refine ⟨h, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_⟩
  · simp [h.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h1 : 0 < ∑ i, x i ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.2 hi⟩
    exact (pos_iff_pos_of_mul_pos (h1.trans_le (k x))).1 (lt_of_le_of_ne K.cast_nonneg fun e => by
      simpa [← e, h1.not_ge] using k x)

omit [DecidableEq ν] in
theorem abs_sum_le_lem_190 (j : Option ν) : ConvexMeasureNs1542 fun x : ν → ℝ => j.elim 1 fun i => (x i : ℂ) := by
  intro x
  have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  cases j with
  | none => simpa using h0
  | some i =>
    have := Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h1 := Real.add_one_le_exp (∑ i, |x i|)
    simp only [Option.elim_some, norm_real, Real.norm_eq_abs]
    linarith

omit [DecidableEq ν] in
theorem abs_sum_le_of_matrix_norm_lem {D : Matrix ν ν ℂ} (h : ∀ i j, ‖D i j‖ ≤ 1) :
    ConvexMeasureNs1542 fun x : ν → ℝ => matrixDef_856 x ⬝ᵥ D *ᵥ matrixDef_856 x := by
  intro x
  have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖matrixDef_856 x ⬝ᵥ D *ᵥ matrixDef_856 x‖ ≤ (∑ i, |x i|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, matrixDef_856, norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      ?_)) (abs_nonneg _)
    rw [norm_mul, matrixDef_856, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (h i j)
  have h2 := Real.sum_le_exp_of_nonneg h0 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
  norm_num at h2
  nlinarith [mul_nonneg h0 (sq_nonneg (∑ i, |x i| - 3 / 2))]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem CombinatoricsGraphNs10.InjSurjStruct (h : CombinatoricsGraphNs10 Ω) : WittSubspaceWeightNs2 (2 * (g + 1).factorial) Ω := by
  intro x
  have h1 := h.hermite.form x
  have h2 : ∑ i, x i ^ 2 ≤ 2 * ∑ i, (Ω.map im) i i * x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := h.core_arithmetic_ne_zero_lem_442 i
    rw [map_apply]
    nlinarith [sq_nonneg (x i)]
  rw [matrixMatrixDef_162]
  push_cast
  linarith

theorem CombinatoricsGraphNs10.absDef_314 (h : CombinatoricsGraphNs10 Ω) : ComplexAnalyticNs12 Ω := h.InjSurjStruct.absDef_314 h.symm

theorem CombinatoricsGraphNs10.combinatorics_graph_le_of_abs_lem_34 (h : CombinatoricsGraphNs10 Ω) {v : Fin g → ℝ} {r : ℝ} (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ r) :
    matrixMatrixDef_162 Ω v ≤ g ^ 2 * r ^ 2 * matrixSumMatrixDef_2 Ω := by
  have h1 : ∀ i j, v i * ((Ω i j).im * v j) ≤ g * r ^ 2 * (Ω j j).im := fun i j => by
    have hs : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    have hr : 0 ≤ r := (abs_nonneg _).trans (core_arithmetic_eq_lem_15176 i)
    calc v i * ((Ω i j).im * v j) ≤ |v i| * (|(Ω i j).im| * |v j|) := by
          rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      _ ≤ r * (g * (Ω j j).im * r) := by
          have := (abs_nonneg _).trans hs
          gcongr
          exacts [core_arithmetic_eq_lem_15176 i, core_arithmetic_eq_lem_15176 j]
      _ = _ := by ring
  calc matrixMatrixDef_162 Ω v = ∑ i, ∑ j, v i * ((Ω i j).im * v j) := by
        simp [matrixMatrixDef_162, dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ _i : Fin g, ∑ j, g * r ^ 2 * (Ω j j).im :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          matrixSumMatrixDef_2]
        ring

theorem CombinatoricsGraphNs10.combinatorics_graph_le_of_abs_lem_26 (h : CombinatoricsGraphNs10 Ω) {v : Fin g → ℝ} (core_arithmetic_eq_lem_15176 : ∀ i, 1 / 4 ≤ |v i|) :
    matrixSumMatrixDef_2 Ω / (16 * (g + 1).factorial) ≤ matrixMatrixDef_162 Ω v := by
  have h1 := h.hermite.form v
  have h2 : matrixSumMatrixDef_2 Ω ≤ 16 * ∑ i, (Ω.map im) i i * v i ^ 2 := by
    rw [Finset.mul_sum, matrixSumMatrixDef_2]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := h.core_arithmetic_ne_zero_lem_442 i
    have h4 : (1 / 4 : ℝ) ^ 2 ≤ v i ^ 2 := by
      rw [← sq_abs (v i)]
      exact pow_le_pow_left₀ (by norm_num) (core_arithmetic_eq_lem_15176 i) 2
    rw [map_apply]
    nlinarith
  rw [div_le_iff₀ (by positivity), matrixMatrixDef_162]
  linarith

theorem closed_matrix_abs_le_lem (g : ℕ) : IsClosed {Ω : Matrix (Fin g) (Fin g) ℂ | CombinatoricsGraphNs10 Ω} := by
  have e : {Ω : Matrix (Fin g) (Fin g) ℂ | CombinatoricsGraphNs10 Ω} = {Ω | Ωᵀ = Ω} ∩ (⋂ i, ⋂ j,
    {Ω | |(Ω i j).re| ≤ 1 / 2}) ∩
      (⋂ i, {Ω | 1 / 2 ≤ (Ω i i).im}) ∩ (⋂ i, ⋂ j, {Ω | |(Ω i j).im| ≤ (g : ℝ) * (Ω j j).im}) ∩
      ⋂ x : Fin g → ℝ, {Ω | ∑ i, (Ω i i).im * x i ^ 2 ≤
        (g + 1).factorial * ∑ i, x i * ∑ j, (Ω i j).im * x j} := by
    ext Ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨⟨h.symm, h.abs_le_fld_4⟩, h.core_arithmetic_ne_zero_lem_442⟩, h.hermite.size⟩, h.hermite.form⟩,
      fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  refine ((((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop)

theorem compact_abs_le_lem_2 (g : ℕ) (T : ℝ) :
    IsCompact {Ω : Matrix (Fin g) (Fin g) ℂ | CombinatoricsGraphNs10 Ω ∧ matrixSumMatrixDef_2 Ω ≤ T} := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
      Metric.closedBall (0 : ℂ) (1 / 2 + g * T)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (s := Set.univ.pi fun _ : Fin g =>
    Set.univ.pi fun _ : Fin g =>
    Metric.closedBall (0 : ℂ) (1 / 2 + g * T)) hK ?_ ?_
  · have hc : IsClosed {Ω : Matrix (Fin g) (Fin g) ℂ | matrixSumMatrixDef_2 Ω ≤ T} :=
      isClosed_le (by unfold matrixSumMatrixDef_2; fun_prop) continuous_const
    exact (closed_matrix_abs_le_lem g).inter hc
  · rintro Ω ⟨h, hT⟩ i - j -
    have h1 : (Ω j j).im ≤ T := (Finset.single_le_sum (f := fun i => (Ω i i).im)
      (fun i _ => le_trans (by norm_num) (h.core_arithmetic_ne_zero_lem_442 i)) (Finset.mem_univ j)).trans hT
    have hs : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.abs_le_fld_4 i j) (hs.trans ?_))
    gcongr

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {K : ℕ} {p : (ν → ℝ) → ℂ}

omit [DecidableEq ν] in
private theorem WittSubspaceWeightNs2.polynomial_rings_eq_zero_lem_8 (k : WittSubspaceWeightNs2 0 Ω) (x : ν → ℝ) : x = 0 := by
  have h := k x
  rw [Nat.cast_zero, zero_mul] at h
  funext i
  exact pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ((Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans h)
      (sq_nonneg _))

omit [DecidableEq ν] in
private theorem WittSubspaceWeightNs2.abs_le_lem_546 (k : WittSubspaceWeightNs2 K Ω) (x : ν → ℝ) : 0 ≤ matrixMatrixDef_162 Ω x := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [k.polynomial_rings_eq_zero_lem_8 x]
    simp [matrixMatrixDef_162]
  · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact (mul_nonneg_iff_of_pos_left hK').1 ((Finset.sum_nonneg fun i _ =>
      sq_nonneg (x i)).trans (k x))

omit [DecidableEq ν] in
theorem WittSubspaceWeightNs2.exp_card_norm_le_lem_8 (k : WittSubspaceWeightNs2 K Ω) (hp : ConvexMeasureNs1542 p) (s x : ν → ℝ) :
    ‖p x * matrixMatrixDef_96 Ω s x‖ ≤
    3 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * matrixMatrixDef_162 Ω x)) * Real.exp (-∑ i, |x i|) := by
  have hq := k.abs_le_lem_546 x
  have h1 : 2 * ∑ i, |x i| ≤ matrixMatrixDef_162 Ω x + (K * Fintype.card ν : ℕ) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have h0 : x = 0 := k.polynomial_rings_eq_zero_lem_8 x
      subst h0
      simpa using hq
    · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have h2 : K * (2 * ∑ i, |x i|) ≤ ∑ i, (x i ^ 2 + (K : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (|x i| - K), sq_abs (x i)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      refine le_of_mul_le_mul_left ?_ hK'
      push_cast
      nlinarith [k x]
  have h3 : Real.exp (K * Fintype.card ν : ℕ) ≤ 3 ^ (K * Fintype.card ν) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc ‖p x * matrixMatrixDef_96 Ω s x‖ ≤ Real.exp (∑ i, |x i|) * Real.exp (-(Real.pi * matrixMatrixDef_162 Ω x)) := by
        rw [norm_mul, exp_norm_eq_lem_10]
        exact mul_le_mul_of_nonneg_right (hp x) (Real.exp_pos _).le
    _ ≤ Real.exp (K * Fintype.card ν : ℕ) * Real.exp (-(Real.pi / 2 * matrixMatrixDef_162 Ω x)) * Real.exp (-∑ i,
      |x i|) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hq]
    _ ≤ _ := by gcongr

omit [DecidableEq ν] in
theorem WittSubspaceWeightNs2.log_prime_abs_le_lem (k : WittSubspaceWeightNs2 K Ω) (hp : ConvexMeasureNs1542 p) {N : ℕ} (hN : N ≠ 0) (s v : ν → ℝ) :
    Summable fun n : ν → ℤ => p (fun i => v i + N * n i) * matrixMatrixDef_96 Ω s fun i => v i + N * n i := by
  have hinj : Function.Injective fun n : ν → ℤ => fun i => (N : ℤ) * n i := fun n n' h =>
    funext fun i => mul_left_cancel₀ (Int.natCast_ne_zero.2 hN) (congrFun h i)
  have hs := ((exp_card_abs_le_lem_4 v).1.comp_injective hinj).mul_left (3 ^ (K * Fintype.card ν))
  refine Summable.of_norm_bounded hs fun n => (k.exp_card_norm_le_lem_8 hp s _).trans ?_
  have h1 : Real.exp (-(Real.pi / 2 * matrixMatrixDef_162 Ω fun i => v i + N * n i)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (k.abs_le_lem_546 _)))
  simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1) (Real.exp_pos _).le

omit [DecidableEq ν] in
theorem combinatorics_graph_eq_of_sum_lem_50 (a : MatrixStruct42 ν) (p : (ν → ℝ) → ℂ) :
    matrixMatrixDef_18 Ω a p = ∑' l : ν → ℤ, p (fun i => l i + a.1 i) * term Ω a l := by
  unfold matrixMatrixDef_18 matrixSumMatrixDef_6
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun i => a.1 i + ((1 : ℕ) : ℝ) * l i) = fun i => l i + a.1 i := by
    funext i
    rw [Nat.cast_one, one_mul, add_comm]
  have e' : matrixDef_856 (fun i => (l i : ℝ) + a.1 i) = IsIdealCardAbsExistsPred a l := by
    funext i
    simp [matrixDef_856, IsIdealCardAbsExistsPred]
  rw [e, mul_left_comm, matrixMatrixDef_96, term, ← matrix_linear_eq_lem_13108, e']
  congr 2
  have e'' : (fun i => 2 * (l i : ℂ) + a.1 i) = (2 : ℂ) • IsIdealCardAbsExistsPred a l - matrixDef_856 a.1 := by
    funext i
    simp only [IsIdealCardAbsExistsPred, matrixDef_856, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e'', sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ν] in
theorem matrix_linear_eq_lem_3208 (a : MatrixStruct42 ν) (j : Option ν) :
    matrixSumMatrixDef_26 Ω a j = matrixMatrixDef_18 Ω a fun x => j.elim 1 fun i => (x i : ℂ) := by
  rw [combinatorics_graph_eq_of_sum_lem_50, sum_eq_lem_1990]
  refine tsum_congr fun l => ?_
  cases j <;> simp [IsIdealCardAbsExistsPred]

omit [DecidableEq ν] in
theorem WittSubspaceWeightNs2.exp_norm_abs_le_lem_20 (k : WittSubspaceWeightNs2 K Ω) (hp : ConvexMeasureNs1542 p) (a : MatrixStruct42 ν) {m : ℝ}
    (hm : ∀ l : ν → ℤ, m ≤ matrixMatrixDef_162 Ω fun i => a.1 i + l i) :
    ‖matrixMatrixDef_18 Ω a p‖ ≤ 12 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * m)) := by
  have h0 : ‖wittSubspaceDef_304 (-(matrixDef_856 a.1 ⬝ᵥ matrixDef_856 a.2))‖ = 1 := by
    rw [diff_exp_norm_eq_lem, matrix_linear_eq_lem_8152]
    simp
  obtain ⟨hs, ht⟩ := exp_card_abs_le_lem_4 a.1
  set C : ℝ := 3 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * m)) with hC
  have hb : ‖matrixSumMatrixDef_6 1 Ω a.2 a.1 p‖ ≤ C * ∑' l : ν → ℤ, Real.exp (-∑ i, |a.1 i + l i|) := by
    refine tsum_of_norm_bounded (hs.hasSum.mul_left C) fun l => ?_
    simp only [Nat.cast_one, one_mul]
    refine (k.exp_card_norm_le_lem_8 hp _ _).trans ?_
    have := hm l
    rw [hC]
    gcongr
  have h4 : (4 : ℝ) ^ Fintype.card ν ≤ 4 ^ (K * Fintype.card ν) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have : IsEmpty ν := ⟨fun i => one_ne_zero (congrFun (k.polynomial_rings_eq_zero_lem_8 1) i)⟩
      simp
    · exact Nat.le_mul_of_pos_left _ hK
  rw [matrixMatrixDef_18, norm_mul, h0, one_mul]
  calc _ ≤ C * 4 ^ (K * Fintype.card ν) :=
          hb.trans (mul_le_mul_of_nonneg_left (ht.trans h4) (by positivity))
    _ = _ := by
      rw [hC, show (12 : ℝ) = 3 * 4 by norm_num, mul_pow]
      ring

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2522

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ} {v : Fin g → ℝ}

private theorem CombinatoricsGraphNs10.sum_eq_lem_460 (h : CombinatoricsGraphNs10 Ω) (t : ℝ) (v x : Fin g → ℝ) :
    matrixMatrixDef_162 Ω (fun i => v i + t * x i) =
      matrixMatrixDef_162 Ω v + 2 * t * (∑ i, ∑ j, v i * ((Ω i j).im * x j)) + t ^ 2 * matrixMatrixDef_162 Ω x := by
  have hs : ∑ i, ∑ j, x i * ((Ω i j).im * v j) = ∑ i, ∑ j, v i * ((Ω i j).im * x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.symm.apply i j]; ring
  have e : 2 * t * (∑ i, ∑ j, v i * ((Ω i j).im * x j)) =
      t * (∑ i, ∑ j, v i * ((Ω i j).im * x j)) + t * ∑ i, ∑ j, x i * ((Ω i j).im * v j) := by
    rw [hs]; ring
  rw [e]
  simp only [matrixMatrixDef_162, dotProduct, mulVec, map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem discr_log_abs_le_lem_54 (hN : coreArithmeticDef_1530 g ≤ N) : 16 * ((g : ℝ) + 2) * (g + 1).factorial ≤ N := by
  have h : 16 * (g + 2) * (g + 1).factorial ≤ N := by
    refine le_trans ?_ hN
    rw [coreArithmeticDef_1530, Nat.factorial_succ (g + 1), mul_assoc, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  exact_mod_cast h

private theorem combinatorics_graph_le_lem_2574 (hN : coreArithmeticDef_1530 g ≤ N) : 16 * ((g : ℝ) + 2) ≤ N := by
  have h1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos (g + 1)
  exact le_trans (le_mul_of_one_le_right (by positivity) h1) (discr_log_abs_le_lem_54 hN)

private theorem abs_le_lem_712 (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  have h : |m| ≤ m ^ 2 := by
    rw [← sq_abs]; exact Int.le_self_sq _
  exact_mod_cast h

private theorem CombinatoricsGraphNs10.abs_sum_le_lem_44 (h : CombinatoricsGraphNs10 Ω) {r : ℝ} (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ r) (n : Fin g → ℤ) :
    |∑ i, ∑ j, v i * ((Ω i j).im * (n j : ℝ))| ≤ g ^ 2 * r * ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 := by
  calc _ ≤ ∑ i, ∑ j, |v i * ((Ω i j).im * (n j : ℝ))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin g, ∑ j, r * (g * (Ω j j).im * (n j : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
        rw [abs_mul, abs_mul]
        exact mul_le_mul (core_arithmetic_eq_lem_15176 i) (mul_le_mul h1 (abs_le_lem_712 _) (abs_nonneg _)
          ((abs_nonneg _).trans h1))
          (by positivity) ((abs_nonneg _).trans (core_arithmetic_eq_lem_15176 i))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem CombinatoricsGraphNs10.abs_sum_le_lem_242 (h : CombinatoricsGraphNs10 Ω) (hN : coreArithmeticDef_1530 g ≤ N) (core_arithmetic_eq_lem_15176 : ∀ i,
    |v i| ≤ 2 / N) (n : Fin g → ℤ) :
    matrixMatrixDef_162 Ω v + (g + 2) * N * ∑ i, |(n i : ℝ)| ≤ matrixMatrixDef_162 Ω fun i => v i + N * n i := by
  have hL := discr_log_abs_le_lem_54 hN
  have hL' := combinatorics_graph_le_lem_2574 hN
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have val_fld_4070 : (0 : ℝ) < N := by linarith
  have hK : (0 : ℝ) < (g + 1).factorial := by exact_mod_cast Nat.factorial_pos (g + 1)
  have hc := (abs_le.1 (h.abs_sum_le_lem_44 core_arithmetic_eq_lem_15176 n)).1
  have hf : ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 ≤ (g + 1).factorial * matrixMatrixDef_162 Ω fun i => n i :=
    h.hermite.form fun i => n i
  have hS : ∑ i, |(n i : ℝ)| ≤ 2 * ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (abs_le_lem_712 _).trans ?_
    nlinarith [h.core_arithmetic_ne_zero_lem_442 j, sq_nonneg (n j : ℝ)]
  have hS0 : 0 ≤ ∑ i, |(n i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [h.sum_eq_lem_460 N v fun i => n i]
  generalize ∑ i, |(n i : ℝ)| = S at *
  generalize ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 = D at *
  generalize ∑ i, ∑ j, v i * ((Ω i j).im * (n j : ℝ)) = C at *
  generalize (matrixMatrixDef_162 Ω fun i => n i) = Q at *
  have hD : 0 ≤ D := by linarith
  have hQ : 0 ≤ Q := by
    by_contra hq
    nlinarith [mul_pos hK (neg_pos.2 (not_le.1 hq))]
  have h1 : -(4 * g ^ 2 * D) ≤ 2 * N * C := by
    have e : 2 * N * -(g ^ 2 * (2 / N) * D) = -(4 * (g : ℝ) ^ 2 * D) := by field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have h2 : 16 * (g + 2) * D ≤ N * Q := by
    calc _ ≤ 16 * ((g : ℝ) + 2) * ((g + 1).factorial * Q) :=
            mul_le_mul_of_nonneg_left hf (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL hQ
  have h3 := mul_le_mul_of_nonneg_left h2 val_fld_4070.le
  have h4 : (g + 2) * N * S ≤ (g + 2) * N * (2 * D) := mul_le_mul_of_nonneg_left hS (by positivity)
  have h5 : 4 * (g : ℝ) ^ 2 * D ≤ 14 * (g + 2) * N * D :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  nlinarith

private theorem CombinatoricsGraphNs10.coeff_norm_le_of_poly_lem (h : CombinatoricsGraphNs10 Ω) (hN : coreArithmeticDef_1530 g ≤ N) (core_arithmetic_eq_lem_15176 : ∀ i,
    |v i| ≤ 2 / N)
    {p : (Fin g → ℝ) → ℂ} (hp : ConvexMeasureNs1542 p) (s : Fin g → ℝ) {n : Fin g → ℤ} (hn : n ≠ 0) :
    ‖p (fun i => v i + N * n i) * matrixMatrixDef_96 Ω s fun i => v i + N * n i‖ ≤
      Real.exp (-((g + 2) * N)) * ‖matrixMatrixDef_96 Ω s v‖ * Real.exp (-(2 * g)) * Real.exp (-∑ i,
        |(n i : ℝ)|) := by
  have hL := combinatorics_graph_le_lem_2574 hN
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have val_fld_4070 : (0 : ℝ) < N := by linarith
  have h1 := h.abs_sum_le_lem_242 hN core_arithmetic_eq_lem_15176 n
  have h2 : ∑ i, |v i + N * n i| ≤ 1 + N * ∑ i, |(n i : ℝ)| := by
    have e : (g : ℝ) * (2 / N) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one val_fld_4070]; linarith
    calc _ ≤ ∑ i : Fin g, (2 / N + N * |(n i : ℝ)|) := Finset.sum_le_sum fun i _ => by
          refine (abs_add_le _ _).trans (add_le_add (core_arithmetic_eq_lem_15176 i) ?_)
          rw [abs_mul, abs_of_pos val_fld_4070]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul,
            Finset.mul_sum]
          linarith
  have h3 : 1 ≤ ∑ i, |(n i : ℝ)| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
    have e : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    exact e.trans (Finset.single_le_sum (f := fun i => |(n i : ℝ)|) (fun i _ =>
      abs_nonneg _) (Finset.mem_univ i))
  rw [norm_mul, exp_norm_eq_lem_10, exp_norm_eq_lem_10]
  refine (mul_le_mul_of_nonneg_right (hp _) (Real.exp_pos _).le).trans ?_
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  generalize ∑ i, |(n i : ℝ)| = S at *
  have h4 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  have h5 : 3 * ((g + 2) * N * S) ≤ Real.pi * ((g + 2) * N * S) :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
  have core_arithmetic_eq_lem_23628 : (g + 2) * N ≤ (g + 2) * N * S := le_mul_of_one_le_right (by positivity) h3
  have h7 : S ≤ N * S := le_mul_of_one_le_left (by linarith) (by linarith)
  have h_dvd_hyp_98 : g * 1 ≤ g * (N * S) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith

theorem CombinatoricsGraphNs10.exp_norm_le_of_abs_lem_8 (h : CombinatoricsGraphNs10 Ω) (hN : coreArithmeticDef_1530 g ≤ N) (core_arithmetic_eq_lem_15176 : ∀ i,
    |v i| ≤ 2 / N)
    {p : (Fin g → ℝ) → ℂ} (hp : ConvexMeasureNs1542 p) (s : Fin g → ℝ) :
    ‖matrixSumMatrixDef_6 N Ω s v p - p v * matrixMatrixDef_96 Ω s v‖ ≤ Real.exp (-((g + 2) * N)) * ‖matrixMatrixDef_96 Ω s v‖ := by
  have val_fld_4070 : N ≠ 0 := by
    have := combinatorics_graph_le_lem_2574 hN
    rintro rfl
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    simp only [Nat.cast_zero] at *
    linarith
  have hs := exp_card_abs_le_lem_4 (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at hs
  rw [matrixSumMatrixDef_6, (h.InjSurjStruct.log_prime_abs_le_lem hp val_fld_4070 s v).tsum_eq_add_tsum_ite 0]
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, add_sub_cancel_left]
  have h4 : Real.exp (-(2 * g)) * 4 ^ g ≤ 1 := by
    rw [show (-(2 * g) : ℝ) = g * -2 by ring, Real.exp_nat_mul, ← mul_pow]
    refine pow_le_one₀ (by positivity) ?_
    have e : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    nlinarith [Real.exp_pos (-2), mul_le_mul e1 e1 (by norm_num) (Real.exp_pos 1).le]
  refine (tsum_of_norm_bounded (hs.1.mul_left
    (Real.exp (-((g + 2) * N)) * ‖matrixMatrixDef_96 Ω s v‖ * Real.exp (-(2 * g)))).hasSum fun n =>
      ?_).trans ?_
  · split_ifs with hn
    · rw [norm_zero]; positivity
    · exact h.coeff_norm_le_of_poly_lem hN core_arithmetic_eq_lem_15176 hp s hn
  · rw [tsum_mul_left, mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos _).le).trans h4)

end CoreArithmeticNs2522

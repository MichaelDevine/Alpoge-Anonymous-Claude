import Proofs.CoreArithmetic.CoreArithmeticNs2522ExpNormEqPart2
import Proofs.ConvexMeasure.CoreArithmeticNs2522CoreArithmeticLe

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g}

private theorem surj_exists_lem_24 (hM : M ≠ 0) (f : MatrixStruct42 (Fin g) → MatrixStruct42 (Fin g))
    (h₁ : ∀ b : CoreArithmeticStruct10 (Fin g) M, CoreArithmeticNs22 M (f (matrixDef_680 b)) 0)
    (h₂ : ∀ b : CoreArithmeticStruct10 (Fin g) M, ∃ b' : CoreArithmeticStruct10 (Fin g) M,
      CoreArithmeticNs22 1 (f (matrixDef_680 b')) (matrixDef_680 b)) :
    ∃ (σ : CoreArithmeticStruct10 (Fin g) M → CoreArithmeticStruct10 (Fin g) M) (η : CoreArithmeticStruct10 (Fin g) M → ℂ),
      Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧
        (∀ b, CoreArithmeticNs22 1 (f (matrixDef_680 b)) (matrixDef_680 (σ b))) ∧ ∀ e Ω z b,
        coreArithmeticDef_2526 b • matrixDef_430 e Ω z (f (matrixDef_680 b)) = η b • coreArithmeticDef_2526
          (σ b) • matrixDef_430 e Ω z (matrixDef_680 (σ b)) := by
  have h₃ (b : CoreArithmeticStruct10 (Fin g) M) :
    ∃ (b' : CoreArithmeticStruct10 (Fin g) M) (l : _),
    f (matrixDef_680 b) = matrixDef_680 b' + wittSubspaceDef_170 l := by
    obtain ⟨b', l, e⟩ := (h₁ b).matrix_linear_prop_lem_128 hM
    exact ⟨b', l, by simpa [core_arithmetic_eq_lem_118, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : CoreArithmeticNs22 1 (f (matrixDef_680 b)) (matrixDef_680 (σ b)) :=
    ⟨l b, by simp [hσ, core_arithmetic_eq_lem_118]⟩
  refine ⟨σ, fun b =>
    coreArithmeticDef_2526 b * wittSubspaceDef_304 (((l b).1 ⬝ᵥ (l b).2 : ℤ) + wittSubspaceDef_82 (matrixDef_680 (σ b))
      (wittSubspaceDef_170 (l b))) / coreArithmeticDef_2526 (σ b),
    fun b => (h₂ b).imp fun b' e => matrix_linear_eq_lem_4100 ((h₄ b').symm.trans e),
      fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : CoreArithmeticStruct10 (Fin g) M) : coreArithmeticDef_2526 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, abs_ne_zero_lem_282, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, combinatorics_graph_eq_lem_5814 hM]
    simp
  · rw [hσ, matrix_linear_eq_lem_8868, smul_smul, smul_smul,
      div_mul_cancel₀ _ (show coreArithmeticDef_2526 (σ b) ≠ 0 from matrix_linear_ne_zero_lem_250 _)]

theorem CoreArithmeticNs194.core_arithmetic_exists_of_matrix_lem_24 (T : CoreArithmeticNs194 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : CoreArithmeticNs1942 g M, ∀ Ω W κ a, ComplexAnalyticNs12 Ω → ComplexAnalyticNs12 W → T.MatrixLinearNs1850 Ω W κ →
      s.CoreArithmeticNs3616 (Ω, matrixDef_640 Ω a) (W, matrixDef_640 W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.combinatorics_graph_eq_lem_5444
  obtain ⟨σ, η, hσ, hη, hc, artin_galois_le_lem_3434⟩ := surj_exists_lem_24 hM γ.map (fun b => ((γ.prop_fld_1958 M _ _).2
    (matrix_linear_prop_lem_126 hM dvd_rfl b)).trans (γ.map_zero.core_arithmetic_prop_lem_3772 h₂ hM))
    fun b => γ.matrix_linear_prop_lem_1948 hM h₂ (matrix_linear_prop_lem_126 hM dvd_rfl b)
  have k (b : CoreArithmeticStruct10 (Fin g) M) : (γ.phase (matrixDef_680 b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by
      ring, pow_mul, core_arithmetic_eq_lem_22874, ← core_arithmetic_eq_lem_118, γ.combinatorics_graph_eq_lem_258 M _ h₂,
        one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (matrixDef_680 b) * η b) fun b =>
    γ.phase (matrixDef_680 b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a h_step_hyp_61992 hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ :=
      hχ q ((γ.prop_fld_1958 4 _ _).1 (hq.trans (γ.map_zero.core_arithmetic_prop_lem_3772 (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.polynomial_rings_eq_lem_88 two_ne_zero (one_dvd 2)).trans ((γ.prop_fld_1958 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := matrix_exists_lem_140 h_step_hyp_61992 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.core_arithmetic_exists_of_matrix_lem_10 h_step_hyp_61992 hW
  obtain ⟨d₃, B₃, h_step_hyp_42398, t₃, e₃⟩ := matrix_exists_lem_140 hW (matrixDef_640 W (T.map a)) (-T.map a)
  have z₃ : matrixDef_640 W (T.map a) + matrixDef_640 W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), matrix_linear_eq_lem_10492]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) h_step_hyp_42398, B₃ * B₂ * B₁, by
    simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (matrixDef_680 b) * η b) • derivAbsDef_20 M _ (.inl (σ b))) ᵥ* _
    rw [matrix_linear_eq_lem_1226 h_step_hyp_61992, matrix_linear_eq_lem_1226 hW, mul_smul, ← artin_galois_le_lem_3434, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (matrixDef_680 b) * η b) • derivAbsDef_20 M _ (.inr (σ b)))
      ᵥ* _
    rw [matrix_linear_eq_lem_2634 h_step_hyp_61992, matrix_linear_eq_lem_2634 hW, mul_smul (γ.phase _), ← artin_galois_le_lem_3434, (e₁ _).2, e₂, (e₃ _).2, hφ,
      hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 b) a) * wittSubspaceDef_304
      (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a + T.map (matrixDef_680 b))) *
        wittSubspaceDef_304 (wittSubspaceDef_82 (T.map a + (T.map (matrixDef_680 b) + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278))
          (-T.map a)) =
        wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map (matrixDef_680 b))) := by
      rw [← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← ofReal_add, ← ofReal_add,
        ← T.sym_map (matrixDef_680 b)]
      congr 2
      simp only [wittSubspaceDef_82, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination coreArithmeticDef_2526 b * d₁ * κ * d₃ * e

theorem core_arithmetic_prop_lem_1742 (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ s : CoreArithmeticNs1942 g M,
    ∀ Ω z, ComplexAnalyticNs12 Ω → s.CoreArithmeticNs3616 (Ω, z + matrixDef_640 Ω (core_arithmetic_eq_lem_118 M l)) (Ω, z) := by
  have h₀ : CoreArithmeticNs22 M (core_arithmetic_eq_lem_118 M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, artin_galois_le_lem_3434⟩ :=
    surj_exists_lem_24 hM (core_arithmetic_eq_lem_118 M l + ·) (fun b => (matrix_linear_prop_lem_1862 _ b).trans h₀)
    fun b => (((matrix_linear_prop_lem_126 hM dvd_rfl b).trans
      h₀.symm).matrix_linear_prop_lem_128 hM).imp fun _ => CoreArithmeticNs22.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b =>
    wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 b) (core_arithmetic_eq_lem_118 M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z h_step_hyp_61992 => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, core_arithmetic_eq_lem_22874, core_arithmetic_eq_lem_118,
      core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946, core_arithmetic_eq_lem_18276]
    generalize (coreArithmeticDef_2590 b).1 ⬝ᵥ l.2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ l.1 = k
    rw [wittSubspaceDef_304, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := matrix_exists_lem_140 h_step_hyp_61992 z (core_arithmetic_eq_lem_118 M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • derivAbsDef_20 M _ (.inl b)) ᵥ* _
    rw [matrix_linear_eq_lem_1226 h_step_hyp_61992, matrix_linear_eq_lem_1226 h_step_hyp_61992, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 b) (core_arithmetic_eq_lem_118 M l)) * η b) • derivAbsDef_20
      M _ (.inr (σ b))) ᵥ* _
    rw [matrix_linear_eq_lem_2634 h_step_hyp_61992, matrix_linear_eq_lem_2634 h_step_hyp_61992, mul_smul, ← artin_galois_le_lem_3434, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g}

theorem CoreArithmeticNs1942.core_arithmetic_eq_lem_7642 :
    ∃ s : CoreArithmeticNs1942 g M, s.CoreArithmeticNs44 ∧ s.polynomial_rings_eq_lem_4394 = derivAbsDef_20 M := by
  let s : CoreArithmeticNs1942 g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _,
      fun _ h => h⟩
  have h : s.polynomial_rings_eq_lem_4394 = derivAbsDef_20 M := by
    funext P r
    simp [CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, s]
  have k (P) : s.CoreArithmeticNs3616 P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, CoreArithmeticNs3920.mvpoly_poly_eq_lem, fun r => by
    simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem CoreArithmeticNs1942.core_arithmetic_prop_lem_3570 (r s : CoreArithmeticNs1942 g M) :
    ∃ u : CoreArithmeticNs1942 g M, ∀ P Q R, r.CoreArithmeticNs3616 P Q → s.CoreArithmeticNs3616 Q R → u.CoreArithmeticNs3616 P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.surj_fld.comp r.surj_fld, s.surj_fld_2.comp r.surj_fld_2,
    fun x => by rw [mul_pow, r.combinatorics_graph_eq_lem_258, s.combinatorics_graph_eq_lem_258,
      one_mul], fun χ h => s.IsAbsExistsPred210 _ (r.IsAbsExistsPred210 χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', h_ne_zero_hyp_170, h_finrank_le_hyp_128, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero h_ne_zero_hyp_170 c0, mul_ne_zero h_finrank_le_hyp_128 d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, h', CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, Sum.map_map,
    Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem CoreArithmeticNs1942.CoreArithmeticNs44.core_arithmetic_prop_lem_3570 {r s : CoreArithmeticNs1942 g M} (hr : r.CoreArithmeticNs44)
    (hs : s.CoreArithmeticNs44) :
    ∃ u : CoreArithmeticNs1942 g M, u.CoreArithmeticNs44 ∧ ∀ P Q R, r.CoreArithmeticNs3616 P Q → s.CoreArithmeticNs3616 Q R →
      u.CoreArithmeticNs3616 P R := by
  obtain ⟨u, hu⟩ := r.core_arithmetic_prop_lem_3570 s
  refine ⟨u, ⟨fun X hX => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, IsConvexMeasureExistsPred82, e'⟩ := hs.1 Y hY
    exact ⟨Z, IsConvexMeasureExistsPred82, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z IsConvexMeasureExistsPred82
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem core_arithmetic_le_lem_3644 {K : ℕ} (h : WittSubspaceWeightNs2 K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, sumDef_88 P (fun i => n i / M) ≤ sumDef_88 P fun i =>
      l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | sumDef_88 P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * sumDef_88 P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i,
      b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ =>
        sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [sumDef_88, mul_add] at h2
    have core_arithmetic_eq_lem_23628 : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at core_arithmetic_eq_lem_23628
      exact core_arithmetic_eq_lem_23628.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : sumDef_88 P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by
    simp [sumDef_88, matrixMatrixDef_162]
  obtain ⟨n, hn, min⟩ :=
    Set.exists_min_image _ (fun n : Fin g → ℤ => sumDef_88 P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : sumDef_88 P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem core_arithmetic_eq_lem_5936 (h : Ω.IsSymm) (z : Fin g → ℂ) (a : MatrixStruct42 (Fin g))
    (x : Fin g → ℝ) :
    sumDef_88 (Ω, z + matrixDef_640 Ω a) x = sumDef_88 (Ω, z) (x + a.1) - sumDef_88 (Ω,
      z) a.1 := by
  have e (i) : (matrixDef_640 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← matrix_linear_eq_lem_6370]; simp [matrixDef_640, matrixDef_856]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [sumDef_88, matrixMatrixDef_162, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib,
    mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem CombinatoricsGraphNs10.core_arithmetic_exists_lem_1136 (h : CombinatoricsGraphNs10 Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, CoreArithmeticNs3140 M (Ω, w) ∧ z = w + matrixDef_640 Ω (core_arithmetic_eq_lem_118 M l) := by
  obtain ⟨n, hn⟩ := core_arithmetic_le_lem_3644 (P := (Ω, z)) h.InjSurjStruct hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ matrixDef_856 x) i).re
  refine ⟨(-n, fun i => M * m i), z + matrixDef_640 Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l =>
    ?_⟩, ?_⟩
  · have : ((z + matrixDef_640 Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ matrixDef_856 x) i).re - m
      i := by
      simp [matrixDef_640, matrixDef_856]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [core_arithmetic_eq_lem_5936 h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : core_arithmetic_eq_lem_118 M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [core_arithmetic_eq_lem_118, wittSubspaceDef_170, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.absDef_314.complex_analytic_eq_lem_676
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem core_arithmetic_exists_of_matrix_lem_24 (hM : M ≠ 0) (h₂ : Even M) (h : ComplexAnalyticNs12 Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen CoreArithmeticNs24 Ω W) (z : Fin g → ℂ) :
    ∃ (s : CoreArithmeticNs1942 g M) (w : Fin g → ℂ), s.CoreArithmeticNs44 ∧ s.CoreArithmeticNs3616 (Ω, z) (W, w) := by
  have artin_galois_eq_of_matrix_lem {Z : Matrix (Fin g) (Fin g) ℂ} (k : ComplexAnalyticNs12 Z) (w) :
    ∃ a, matrixDef_640 Z a = w := by
    obtain ⟨E, hE⟩ := k.complex_analytic_eq_lem_676
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := CoreArithmeticNs1942.core_arithmetic_eq_lem_7642 (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, CoreArithmeticNs3920.mvpoly_poly_eq_lem, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.matrix_exists_lem_276
    obtain ⟨s, hs⟩ := T.core_arithmetic_exists_of_matrix_lem_24 hM h₂
    have k (Z) (IsConvexMeasureExistsPred82 : ComplexAnalyticNs12 Z) (a) :
      s.CoreArithmeticNs3616 (Z, matrixDef_640 Z a) (f Z, matrixDef_640 (f Z) (T.map a)) :=
      (hf Z IsConvexMeasureExistsPred82).2.2.elim fun κ => hs _ _ κ a IsConvexMeasureExistsPred82 (hf Z IsConvexMeasureExistsPred82).1
    have mod : s.CoreArithmeticNs44 := by
      constructor
      · rintro ⟨Z, v⟩ IsConvexMeasureExistsPred82
        obtain ⟨a, rfl⟩ := artin_galois_eq_of_matrix_lem (Z := Z) IsConvexMeasureExistsPred82 v
        exact ⟨_, (hf Z IsConvexMeasureExistsPred82).1, k Z IsConvexMeasureExistsPred82 a⟩
      · rintro ⟨Z, v⟩ IsConvexMeasureExistsPred82
        obtain ⟨a, rfl⟩ := artin_galois_eq_of_matrix_lem (Z := Z) IsConvexMeasureExistsPred82 v
        obtain ⟨Y, hY, rfl⟩ := (hf Z IsConvexMeasureExistsPred82).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.core_arithmetic_prop_lem_3570 mod
    obtain ⟨a, rfl⟩ := artin_galois_eq_of_matrix_lem (abs_eq_lem_1432 c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (abs_eq_lem_1432 c h) a)⟩

theorem core_arithmetic_exists_lem_1136 (hM : M ≠ 0) (h₂ : Even M) (h : ComplexAnalyticNs12 P.1) :
    ∃ (s : CoreArithmeticNs1942 g M) (Q : MatrixStruct36 g), s.CoreArithmeticNs44 ∧ CoreArithmeticNs3140 M Q ∧
      s.CoreArithmeticNs3616 P Q := by
  obtain ⟨W, hW, c⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem h
  obtain ⟨r, v, r₁, r₂⟩ := core_arithmetic_exists_of_matrix_lem_24 hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.core_arithmetic_exists_lem_1136 hM v
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1742 (g := g) hM l
  have mod : s.CoreArithmeticNs44 := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - matrixDef_640 X.1 (core_arithmetic_eq_lem_118 M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + matrixDef_640 X.1 (core_arithmetic_eq_lem_118 M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - matrixDef_640 X.1 (core_arithmetic_eq_lem_118 M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.core_arithmetic_prop_lem_3570 mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.absDef_314)⟩

end CoreArithmeticNs2522

end

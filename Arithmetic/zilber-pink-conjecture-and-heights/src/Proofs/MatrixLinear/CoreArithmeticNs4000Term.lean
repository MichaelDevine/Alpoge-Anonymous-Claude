import Proofs.ComplexAnalytic.CoreArithmeticNs4000SchemesCurvesNs262
import Proofs.TorusFourier.CoreArithmeticNs4000PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex Filter Topology
variable {g : ℕ}

def term (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((submoduleDef_248 n - y ∘ .inr) ⬝ᵥ τ *ᵥ (submoduleDef_248 n - y ∘ .inr) / 2 + (submoduleDef_248 n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)
def artinGaloisDef_1422 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℂ) : ℂ := ∑' n, term τ y n
def polynomial_rings_prop_of_mvpoly_poly_lem_412 (m : artinGaloisDef_1040 g → ℤ) : ℂ := ex (submoduleDef_248 (m ∘ .inl) ⬝ᵥ submoduleDef_248 (m ∘ .inr) / 2)
def matrixLinearDef_1484 (τ : ArtinGaloisNs1088 g) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ := ex (submoduleDef_248 n ⬝ᵥ τ *ᵥ submoduleDef_248 n / 2 + submoduleDef_248 n ⬝ᵥ z)
theorem sum_eq_lem_1106 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℚ) : mvpolyPolyDef_720 τ y = artinGaloisDef_1422 τ fun i => (y i : ℂ) := by
  unfold mvpolyPolyDef_720 artinGaloisDef_1422 term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, complex_analytic_eq_lem_268, sub_eq_add_neg, neg_div]
theorem matrix_linear_eq_lem_11714 (x y : artinGaloisDef_1040 g → ℂ) : artinGaloisDef_26 (J (Fin g) ℤ) x y = -((x ∘ .inl) ⬝ᵥ (y ∘ .inr)) + (x ∘ .inr) ⬝ᵥ (y ∘ .inl) := by
  simp [artinGaloisDef_26, J, dotProduct, mulVec, matrix_eq_lem_2764, one_apply]
theorem matrix_linear_eq_lem_12874 : PolynomialRingsNs232 (J (Fin g) ℤ) := ⟨J_transpose _ _, J_squared _ _⟩
theorem abs_lt_lem_494 : artin_galois_iff_lem_86 (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, matrix_eq_lem_1920, one_apply]
theorem matrix_linear_eq_lem_13424 {κ : Type} [Fintype κ] (a b : κ → ℤ) : submoduleDef_248 a ⬝ᵥ submoduleDef_248 b = (a ⬝ᵥ b : ℤ) := by simp [dotProduct, complex_analytic_eq_lem_268]
theorem matrix_linear_eq_lem_11084 {τ : ArtinGaloisNs1088 g} (h : τ.IsSymm) (a b : Fin g → ℂ) : a ⬝ᵥ τ *ᵥ b = b ⬝ᵥ τ *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
theorem matrix_linear_eq_lem_2644 (τ : ArtinGaloisNs1088 g) (m : artinGaloisDef_1040 g → ℤ) (y : artinGaloisDef_1040 g → ℂ) :
    artinGaloisDef_1422 τ (y + submoduleDef_248 m) = polynomial_rings_prop_of_mvpoly_poly_lem_412 m * ex (artinGaloisDef_26 (J (Fin g) ℤ) (submoduleDef_248 m) y / 2) * artinGaloisDef_1422 τ y := by
  rw [artinGaloisDef_1422, artinGaloisDef_1422, ← tsum_mul_left, ← (Equiv.addRight (m ∘ .inr)).tsum_eq]
  congr 1; ext n
  have e1 : (y + submoduleDef_248 m) ∘ .inl = y ∘ .inl + submoduleDef_248 (m ∘ .inl) := rfl
  have e2 : (y + submoduleDef_248 m) ∘ .inr = y ∘ .inr + submoduleDef_248 (m ∘ .inr) := rfl
  have matrix_linear_eq_lem_9940 : (submoduleDef_248 m) ∘ .inl = submoduleDef_248 (m ∘ .inl) := rfl
  have matrix_linear_eq_lem_662 : (submoduleDef_248 m) ∘ .inr = submoduleDef_248 (m ∘ .inr) := rfl
  simp only [term, polynomial_rings_prop_of_mvpoly_poly_lem_412, ← artin_galois_eq_lem_10166, Equiv.coe_addRight, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, map_add, add_sub_add_right_eq_sub, matrix_linear_eq_lem_11714]
  refine complex_analytic_exists_lem_2 (n ⬝ᵥ (m ∘ .inl)) ?_
  rw [← matrix_linear_eq_lem_13424]
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm (submoduleDef_248 (m ∘ .inl))]
  ring
theorem matrix_linear_eq_lem_9960 {τ : ArtinGaloisNs1088 g} (h : τ.IsSymm) (w : Fin g → ℂ) : ConvexMeasureConeNs2 (J (Fin g) ℤ) (artinGaloisDef_1422 τ) (Sum.elim (τ *ᵥ w) w) := by
  intro y
  rw [artinGaloisDef_1422, artinGaloisDef_1422, ← tsum_mul_left]
  congr 1; ext n
  have e1 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inl = y ∘ .inl + τ *ᵥ w := rfl
  have e2 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inr = y ∘ .inr + w := rfl
  simp only [term, ← artin_galois_eq_lem_10166, e1, e2, matrix_linear_eq_lem_11714, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  generalize submoduleDef_248 n - y ∘ .inr = u
  congr 1
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub, mulVec_sub, dotProduct_comm (τ *ᵥ w),
    matrix_linear_eq_lem_11084 h w u]
  ring
theorem matrix_linear_eq_lem_7446 {τ : ArtinGaloisNs1088 g} (h : τ.IsSymm) (y : artinGaloisDef_1040 g → ℂ) (n : Fin g → ℤ) : term τ y n =
    ex (((y ∘ .inr) ⬝ᵥ τ *ᵥ (y ∘ .inr) - (y ∘ .inr) ⬝ᵥ (y ∘ .inl)) / 2) * matrixLinearDef_1484 τ (y ∘ .inl - τ *ᵥ (y ∘ .inr)) n := by
  simp only [term, matrixLinearDef_1484, ← artin_galois_eq_lem_10166]
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, matrix_linear_eq_lem_11084 h (y ∘ .inr) (submoduleDef_248 n)]
  ring
theorem prod_eq_lem_174 {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) : Summable fun n : Fin g → ℤ => ∏ i, f (n i) := by
  refine summable_of_sum_le (c := ∏ _i : Fin g, ∑' n, f n) (fun n => Finset.prod_nonneg fun i _ => h0 _) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun n hn => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hn)
    fun n _ _ => Finset.prod_nonneg fun i _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ n => f n]
  gcongr <;> first
    | exact hf.sum_le_tsum _ fun n _ => h0 n
    | exact fun i _ => Finset.sum_nonneg fun n _ => h0 n
    | exact Finset.sum_nonneg fun n _ => h0 n
theorem sum_le_of_matrix_lem_58 {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  obtain ⟨c, hc, H⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le' (f := fun x => x ⬝ᵥ Y *ᵥ x) (a := 0)
    (by unfold mulVec dotProduct; fun_prop) fun x hx => by
      simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)
  refine ⟨c / (g + 1), by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn := norm_pos_iff.2 hx
  have h1 := H (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
  have h2 : ∑ i, x i ^ 2 ≤ g * ‖x‖ ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) (‖x‖ ^ 2) fun i _ =>
      sq_le_sq' (neg_le_of_abs_le (norm_le_pi_norm x i)) (le_of_abs_le (norm_le_pi_norm x i))
    simpa using this
  rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) g),
    mul_pos (mul_pos hn hn) hc]
def core_arithmetic_lt_lem_330 (c R : ℝ) (n : Fin g → ℤ) : ℝ := ∏ i, Real.exp (-Real.pi * (c * (n i) ^ 2 - 2 * R * |n i|))
theorem matrix_linear_eq_lem_13226 {c : ℝ} (hc : 0 < c) (R : ℝ) : Summable (core_arithmetic_lt_lem_330 (g := g) c R) :=
  prod_eq_lem_174 (f := fun n => Real.exp (-Real.pi * (c * n ^ 2 - 2 * R * |n|))) (fun _ => (Real.exp_pos _).le)
    (by simpa using summable_pow_mul_jacobiTheta₂_term_bound R hc 0)
theorem norm_le_of_sum_lem_52 {τ : ArtinGaloisNs1088 g} {c R : ℝ} (hc : ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {z : Fin g → ℂ}
    (hz : ‖z‖ ≤ R) (n : Fin g → ℤ) : ‖matrixLinearDef_1484 τ z n‖ ≤ core_arithmetic_lt_lem_330 c R n := by
  rw [matrixLinearDef_1484, exp_norm_eq_lem_4, core_arithmetic_lt_lem_330, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (submoduleDef_248 n ⬝ᵥ τ *ᵥ submoduleDef_248 n / 2 + submoduleDef_248 n ⬝ᵥ z).im =
      ((fun i => (n i : ℝ)) ⬝ᵥ τ.map im *ᵥ fun i => (n i : ℝ)) / 2 + ∑ i, n i * (z i).im := by
    simp [dotProduct, mulVec, complex_analytic_eq_lem_268]
  have h2 : -∑ i, 2 * R * ((|n i| : ℤ) : ℝ) ≤ 2 * ∑ i, n i * (z i).im := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := ((abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)).trans hz
    have b := neg_abs_le (n i * (z i).im)
    rw [abs_mul] at b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left a (abs_nonneg (n i : ℝ))]
  rw [h1]
  nlinarith [hc fun i => (n i : ℝ), Real.pi_pos]
theorem norm_eq_lem_230 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (z : Fin g → ℂ) : Summable fun n => ‖matrixLinearDef_1484 τ z n‖ := by
  obtain ⟨c, hc, H⟩ := sum_le_of_matrix_lem_58 h.2
  exact (matrix_linear_eq_lem_13226 hc ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_le_of_sum_lem_52 H le_rfl)
theorem diff_norm_eq_lem_6 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (y : artinGaloisDef_1040 g → ℂ) : Summable fun n => ‖term τ y n‖ := by
  simp only [matrix_linear_eq_lem_7446 h.1, norm_mul]; exact (norm_eq_lem_230 h _).mul_left _
theorem sum_mem_of_diff_lem_2 {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℂ} (h : Differentiable ℂ f) : ComplexAnalyticNs196 f :=
  ⟨h.continuous, fun p q => h.comp (by fun_prop)⟩
theorem sum_eq_lem_2562 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : ComplexAnalyticNs196 fun z => ∑' n, matrixLinearDef_1484 τ z n := by
  obtain ⟨c, hc, H⟩ := sum_le_of_matrix_lem_58 h.2
  have ht : ∀ n, ComplexAnalyticNs196 fun z => matrixLinearDef_1484 τ z n := fun n => sum_mem_of_diff_lem_2 (by unfold matrixLinearDef_1484 dotProduct; fun_prop)
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, fun p q ζ => ?_⟩
  · exact (continuousOn_tsum (s := Metric.ball 0 (‖z‖ + 1)) (fun n => (ht n).1.continuousOn) (matrix_linear_eq_lem_13226 hc _)
      fun n x hx => norm_le_of_sum_lem_52 H (mem_ball_zero_iff.1 hx).le n).continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  · refine (differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 (‖ζ‖ + 1))
      (matrix_linear_eq_lem_13226 hc (‖p‖ + (‖ζ‖ + 1) * ‖q‖)) (fun n => ((ht n).2 p q).differentiableOn) Metric.isOpen_ball
      fun n x hx => norm_le_of_sum_lem_52 H ((norm_add_le _ _).trans ?_) n).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
    rw [norm_smul]; gcongr; exact (mem_ball_zero_iff.1 hx).le
theorem matrix_linear_eq_lem_9872 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : ComplexAnalyticNs196 (artinGaloisDef_1422 τ) := by
  unfold artinGaloisDef_1422
  simp only [matrix_linear_eq_lem_7446 h.1, tsum_mul_left]
  refine (sum_mem_of_diff_lem_2 (by unfold mulVec dotProduct Function.comp; fun_prop)).mul ?_
  have := (sum_eq_lem_2562 h).comp (LinearMap.funLeft ℂ ℂ (Sum.inl : _ → artinGaloisDef_1040 g) - τ.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr) 0
  simp only [add_zero] at this; exact this
theorem matrix_linear_ne_zero_lem_256 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : artinGaloisDef_1422 τ ≠ 0 := by
  intro h0
  have := has_sum_eq_of_norm_sum_lem (norm_eq_lem_230 h 0) id (fun t => by
    refine Eq.trans ?_ (congrFun h0 (Sum.elim (sumDef t) 0))
    simp [artinGaloisDef_1422, term, matrixLinearDef_1484, artin_galois_eq_lem_10166]) 0
  have h2 := this.unique (hasSum_single (0 : Fin g → ℤ) fun b hb => by simp [hb.symm])
  simp [matrixLinearDef_1484, torus_fourier_ne_zero_lem] at h2
theorem matrix_linear_iff_lem_160 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℂ) :
    matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ v = I • v ↔ ∃ w, v = Sum.elim (τ *ᵥ w) w := by
  have h1 : ∀ w, matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ Sum.elim (τ *ᵥ w) w = I • Sum.elim (τ *ᵥ w) w := fun w => by
    have := congrArg (· *ᵥ w) ((((l1 g).1 τ h).2.2.2.2 _).2 rfl)
    simp only [← mulVec_mulVec, smul_mulVec, fromRows_mulVec, one_mulVec] at this
    exact this
  refine ⟨fun core_arithmetic_eq_lem_15176 => ⟨v ∘ .inr, ?_⟩, by rintro ⟨w, rfl⟩; exact h1 w⟩
  set z := v ∘ .inl - τ *ᵥ (v ∘ .inr) with hz
  have e : v - Sum.elim (τ *ᵥ (v ∘ .inr)) (v ∘ .inr) = Sum.elim z 0 := by ext (i | i) <;> simp [hz]
  have h2 : matrixMatrixDef_14 (artinGaloisDef_132 τ) *ᵥ Sum.elim z 0 = I • Sum.elim z 0 := by rw [← e, mulVec_sub, core_arithmetic_eq_lem_15176, h1, smul_sub]
  have h3 : matrixMatrixDef_14 (τ.map im)⁻¹ *ᵥ z = 0 := by
    ext i; simpa [artinGaloisDef_132, mulVec, dotProduct, matrix_eq_lem_1272] using congrFun h2 (.inr i)
  have h4 : z = 0 := by
    have := congrArg (matrixMatrixDef_14 (τ.map im) *ᵥ ·) h3
    simpa [← map_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit] using this
  rw [← sub_eq_zero, e, h4]; simp
theorem schemesCurvesDef_320 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : SchemesCurvesNs262 (J (Fin g) ℤ) polynomial_rings_prop_of_mvpoly_poly_lem_412 (artinGaloisDef_132 τ) (artinGaloisDef_1422 τ) := by
  have hH : artinGaloisDef_1422 τ ∈ submoduleMatrixDef (J (Fin g) ℤ) (artinGaloisDef_132 τ) := ⟨matrix_linear_eq_lem_9872 h, fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨w, rfl⟩ := (matrix_linear_iff_lem_160 l1 h v).1 core_arithmetic_eq_lem_15176; exact matrix_linear_eq_lem_9960 h.1 w⟩
  have hL : ∀ m, L (J (Fin g) ℤ) (submoduleDef_248 m) (artinGaloisDef_1422 τ) = polynomial_rings_prop_of_mvpoly_poly_lem_412 m • artinGaloisDef_1422 τ := fun m => complex_analytic_iff_lem_46.2 (matrix_linear_eq_lem_2644 τ m)
  have A : ∀ f ∈ submoduleMatrixDef (J (Fin g) ℤ) (artinGaloisDef_132 τ), (∀ m, L (J (Fin g) ℤ) (submoduleDef_248 m) f = polynomial_rings_prop_of_mvpoly_poly_lem_412 m • f) →
      ComplexAnalyticNs196 (fun z => f (Sum.elim z 0)) ∧ ConvexMeasureNs2114 (fun z => f (Sum.elim z 0)) ∧
        (card_le_lem_14 (fun z => f (Sum.elim z 0)) 0 = 0 → f = 0) := fun f hf hl => by
    have hx := fun w => hf.2 _ ((matrix_linear_iff_lem_160 l1 h _).2 ⟨w, rfl⟩)
    have a1 : ComplexAnalyticNs196 (fun z => f (Sum.elim z 0)) := by
      convert hf.1.comp (fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g)).mulVecLin 0 using 3
      ext (i | i) <;> simp
    have a2 : ConvexMeasureNs2114 (fun z => f (Sum.elim z 0)) := fun z m => by
      have := complex_analytic_iff_lem_46.1 (hl (Sum.elim m 0)) (Sum.elim z 0)
      have e : submoduleDef_248 (Sum.elim m 0 : artinGaloisDef_1040 g → ℤ) = Sum.elim (submoduleDef_248 m) 0 := by ext (i | i) <;> simp [complex_analytic_eq_lem_268]
      rw [e, matrix_linear_eq_lem_11714] at this
      simpa [← Sum.elim_add_add, polynomial_rings_prop_of_mvpoly_poly_lem_412, torus_fourier_ne_zero_lem] using this
    refine ⟨a1, a2, fun h0 => funext fun y => ?_⟩
    have a3 := torus_fourier_eq_zero_lem_4 a1 a2 (fun n => ⟨ex (submoduleDef_248 n ⬝ᵥ τ *ᵥ submoduleDef_248 n / 2), τ *ᵥ (-submoduleDef_248 n), fun z => by
      have mvpoly_poly_eq_lem_1986 := complex_analytic_iff_lem_46.1 (hl (Sum.elim 0 n)) (Sum.elim z 0)
      have e : submoduleDef_248 (Sum.elim 0 n : artinGaloisDef_1040 g → ℤ) = Sum.elim (0 : Fin g → ℂ) (submoduleDef_248 n) := by ext (i | i) <;> simp [complex_analytic_eq_lem_268]
      have polynomial_rings_eq_lem_4406 := hx (-submoduleDef_248 n) (Sum.elim z (submoduleDef_248 n))
      rw [e, matrix_linear_eq_lem_11714] at mvpoly_poly_eq_lem_1986
      rw [matrix_linear_eq_lem_11714] at polynomial_rings_eq_lem_4406
      simp only [← Sum.elim_add_add, polynomial_rings_prop_of_mvpoly_poly_lem_412, Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, zero_add, map_zero,
        zero_dotProduct, zero_div, torus_fourier_ne_zero_lem, neg_zero, one_mul, add_neg_cancel] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      rw [add_comm, polynomial_rings_eq_lem_4406, mvpoly_poly_eq_lem_1986, ← mul_assoc, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166]
      congr 2
      simp only [mulVec_neg, neg_dotProduct, dotProduct_comm (τ *ᵥ submoduleDef_248 n)]
      ring⟩) h0
    have := hx (y ∘ .inr) (Sum.elim (y ∘ .inl - τ *ᵥ (y ∘ .inr)) 0)
    rw [a3, mul_zero, ← Sum.elim_add_add] at this
    simpa using this
  refine ⟨matrix_linear_eq_lem_12874, ((l1 g).1 τ h).1, by rw [abs_lt_lem_494]; exact ((l1 g).1 τ h).2.1, fun m => ?_, hH, hL, matrix_linear_ne_zero_lem_256 h,
    fun f hf hl => ?_⟩
  · rw [polynomial_rings_prop_of_mvpoly_poly_lem_412, ← artin_galois_eq_lem_10166, add_halves, matrix_linear_eq_lem_13424, artin_galois_ne_zero_lem_124]
  · obtain ⟨a1, a2, a3⟩ := A _ hH hL
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := A f hf hl
    have h0 := fun h' => matrix_linear_ne_zero_lem_256 h (a3 h')
    set c := card_le_lem_14 (fun z => f (Sum.elim z 0)) 0 / card_le_lem_14 (fun z => artinGaloisDef_1422 τ (Sum.elim z 0)) 0 with hc
    refine ⟨c, sub_eq_zero.1 ((A _ (sub_mem hf (Submodule.smul_mem _ c hH)) fun m => ?_).2.2 ?_)⟩
    · rw [map_sub, map_smul, hl, hL, smul_sub, smul_comm]
    · have := MeasureTheory.integral_sub (cont_integrable_eq_lem_6 mvpoly_poly_eq_lem_1986.1 polynomial_rings_eq_lem_4406 0) ((cont_integrable_eq_lem_6 a1.1 a2 0).const_mul c)
      rw [MeasureTheory.integral_const_mul] at this
      refine this.trans ?_
      change card_le_lem_14 _ 0 - c * card_le_lem_14 _ 0 = 0
      rw [hc, div_mul_cancel₀ _ h0, sub_self]

end MatrixLinearNs2372.CoreArithmeticNs4000

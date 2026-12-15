import Proofs.ComplexAnalytic.PMatrixLinearNs774
import Proofs.MatrixLinear.MatrixLinearNs2660NormLeMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs630AbsEq972

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P.M
open MatrixLinearNs2372 Matrix Complex Filter Topology MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs2660 MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs630
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 sumDef_598 matrixLinearDef_320 HasSumDerivExpStruct)
variable {g : ℕ}

abbrev IsNormLePred22 (u : Fin g → ℝ) : MatrixLinearNs774 g := fun i => u i
theorem exp_norm_le_lem_76 (u : Fin g → ℝ) : ‖IsNormLePred22 u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa using norm_le_pi_norm u i
theorem exp_norm_exists_lem_8 {F : MatrixLinearNs774 g → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ u, ‖F (IsNormLePred22 u)‖ ≤ A * Real.exp (B * ‖u‖)) : ConvexMeasureDynNs F :=
  ⟨A + B, fun u => (h u).trans (by gcongr <;> linarith)⟩
theorem exp_norm_le_lem_70 {F : MatrixLinearNs774 g → ℂ} (h : ConvexMeasureDynNs F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖F (IsNormLePred22 u)‖ ≤ C * Real.exp (C * ‖u‖) :=
  let ⟨C, h⟩ := h; ⟨C, by simpa using (norm_nonneg _).trans (h 0), h⟩
theorem norm_le_lem_688 (w : MatrixLinearNs774 g) (u : Fin g → ℝ) : ‖IsNormLePred22 u ⬝ᵥ w‖ ≤ g * ‖w‖ * ‖u‖ :=
  (norm_sum_le_lem_132 _ _).trans (by rw [mul_assoc, mul_comm ‖w‖]; gcongr; exact exp_norm_le_lem_76 u)
theorem combinatorics_graph_eq_lem_4928 (z : ℂ) : ConvexMeasureDynNs fun _ : MatrixLinearNs774 g => z := exp_norm_exists_lem_8 (norm_nonneg z) le_rfl fun u => by simp
theorem combinatorics_graph_eq_lem_1172 (w : MatrixLinearNs774 g) : ConvexMeasureDynNs fun u => u ⬝ᵥ w := exp_norm_exists_lem_8 (B := g * ‖w‖) zero_le_one (by positivity) fun u =>
  (norm_le_lem_688 w u).trans (by linarith [Real.add_one_le_exp (g * ‖w‖ * ‖u‖)])
theorem matrix_linear_eq_of_norm_lem_4 {f : MatrixLinearNs774 g → ℂ} (w : MatrixLinearNs774 g) (h : ∀ u, ‖f u‖ ≤ ‖u ⬝ᵥ w‖) : ConvexMeasureDynNs fun u => exp (f u) :=
  exp_norm_exists_lem_8 (B := g * ‖w‖) zero_le_one (by positivity) fun u => by
    rw [one_mul]; exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((h _).trans (norm_le_lem_688 w u)))
theorem combinatorics_graph_eq_lem_3012 {F F' : MatrixLinearNs774 g → ℂ} (h : ConvexMeasureDynNs F) (h' : ConvexMeasureDynNs F') : ConvexMeasureDynNs (F + F') := by
  obtain ⟨C, c, h⟩ := exp_norm_le_lem_70 h
  obtain ⟨C', c', h'⟩ := exp_norm_le_lem_70 h'
  refine exp_norm_exists_lem_8 (A := C + C') (B := C + C') (by positivity) (by positivity) fun u => (norm_add_le _ _).trans ?_
  rw [add_mul C]
  exact add_le_add ((h u).trans (by gcongr; linarith)) ((h' u).trans (by gcongr; linarith))
theorem combinatorics_graph_eq_lem_4396 {F F' : MatrixLinearNs774 g → ℂ} (h : ConvexMeasureDynNs F) (h' : ConvexMeasureDynNs F') : ConvexMeasureDynNs (F * F') := by
  obtain ⟨C, c, h⟩ := exp_norm_le_lem_70 h
  obtain ⟨C', c', h'⟩ := exp_norm_le_lem_70 h'
  refine exp_norm_exists_lem_8 (A := C * C') (B := C + C') (by positivity) (by positivity) fun u => ?_
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h u) (h' u) (norm_nonneg _) (by positivity)
theorem sum_mem_lem_146 {F : MatrixLinearNs774 g → ℂ} (h : ConvexMeasureDynNs F) (k : ℕ) : ConvexMeasureDynNs fun u => F u ^ k := by
  induction k with
  | zero => simpa using combinatorics_graph_eq_lem_4928 1
  | succ k ih => simp only [pow_succ]; exact combinatorics_graph_eq_lem_4396 ih h

theorem subsetLogPrice {Λ : ℕ} (hΛ : 0 < Λ) (a : Fin g → ℝ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : Summable fun n : Fin g → ℤ =>
    Real.exp (C * ‖fun j => a j + Λ * n j‖ - ε * ‖fun j => a j + Λ * n j‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    ((abs_prod_eq_lem_12 (fun _ => (Real.exp_pos _).le) (exp_abs_eq_lem_4 one_pos) g).mul_left
      (Real.exp ((C + g) ^ 2 / (4 * ε) + g * ‖a‖)))
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  set u : Fin g → ℝ := fun j => a j + Λ * n j
  have k : ∀ j, -(‖u‖ + ‖a‖) ≤ -(1 * |(n j : ℝ)|) := fun j => by
    have e : |(Λ : ℝ) * n j| ≤ |u j| + |a j| := by simpa [u] using abs_sub (u j) (a j)
    have := norm_le_pi_norm u j
    have := norm_le_pi_norm a j
    rw [abs_mul, Nat.abs_cast] at e
    simp only [Real.norm_eq_abs] at *
    nlinarith [abs_nonneg (n j : ℝ)]
  have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => k j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have q : (C + g) * ‖u‖ - ε * ‖u‖ ^ 2 ≤ (C + g) ^ 2 / (4 * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (C + g - 2 * ε * ‖u‖)]
  nlinarith

def core_arithmetic_eq_lem_218 (u : MatrixLinearNs774 g) : complexAnalyticDef_90 g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => Real.pi * I * (u ⬝ᵥ sym v *ᵥ u)
    map_add' := fun e e' => by simp only [matrix_lt_lem_146, add_mulVec, dotProduct_add, mul_add]
    map_smul' := fun c e => by simp only [matrix_eq_zero_lem_18, smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem norm_le_lem_1066 (u : MatrixLinearNs774 g) (v : complexAnalyticDef_90 g) : core_arithmetic_eq_lem_218 u v = Real.pi * I * (u ⬝ᵥ sym v *ᵥ u) := rfl
theorem cont_norm_le_lem_10 (u : Fin g → ℝ) : ‖core_arithmetic_eq_lem_218 (IsNormLePred22 u)‖ ≤ Real.pi * (g ^ 2 * ‖u‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [norm_le_lem_1066, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  gcongr
  calc _ ≤ g * ‖sym e *ᵥ IsNormLePred22 u‖ * ‖u‖ := norm_le_lem_688 _ u
    _ ≤ g * (g * (‖e‖ * ‖u‖)) * ‖u‖ := by gcongr; exact (norm_sum_le_lem_78 _ _).trans (by gcongr; exact exp_norm_le_lem_76 u)
    _ = _ := by ring

section
variable (Λ : ℕ) (a b : Fin g → ℝ)
abbrev sumDef_606 (n : Fin g → ℤ) : Fin g → ℝ := fun j => a j + Λ * n j
theorem sum_eq_lem_1492 (F : MatrixLinearNs774 g → ℂ) (v : complexAnalyticDef_90 g) : matrix_linear_le_lem_2338 Λ a b F v =
    ∑' n, F (IsNormLePred22 (sumDef_606 Λ a n)) * ex (IsNormLePred22 (sumDef_606 Λ a n) ⬝ᵥ IsNormLePred22 b) * exp (core_arithmetic_eq_lem_218 (IsNormLePred22 (sumDef_606 Λ a n)) v) := by
  refine tsum_congr fun n => ?_
  have : (fun j => (a j : ℂ) + Λ * n j) = IsNormLePred22 (sumDef_606 Λ a n) := by funext j; simp [IsNormLePred22, sumDef_606]
  simp only [this, ex, norm_le_lem_1066, mul_assoc (F _), ← exp_add]
  congr 2; ring
variable {Λ} (hΛ : 0 < Λ)
include hΛ
theorem exp_norm_exists_lem_6 {F : MatrixLinearNs774 g → ℂ} (hF : ConvexMeasureDynNs F) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) : ∃ r > 0, Summable fun n =>
    ‖F (IsNormLePred22 (sumDef_606 Λ a n)) * ex (IsNormLePred22 (sumDef_606 Λ a n) ⬝ᵥ IsNormLePred22 b)‖ * Real.exp ((core_arithmetic_eq_lem_218 (IsNormLePred22 (sumDef_606 Λ a n)) v).re + r * ‖core_arithmetic_eq_lem_218 (IsNormLePred22 (sumDef_606 Λ a n))‖) := by
  obtain ⟨m, hm, hY⟩ := norm_le_of_matrix_lem_8 core_arithmetic_eq_lem_15176.2
  obtain ⟨C, c, hF⟩ := exp_norm_le_lem_70 hF
  have p := Real.pi_pos
  refine ⟨m / (2 * (g ^ 2 + 1)), by positivity, Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((subsetLogPrice hΛ a C (ε := Real.pi * m / 2) (by positivity)).mul_left C)⟩
  generalize hu : sumDef_606 Λ a n = u
  rw [show (fun j => a j + Λ * n j) = u from hu]
  have e1 : ‖ex (IsNormLePred22 u ⬝ᵥ IsNormLePred22 b)‖ = 1 := by rw [ex, norm_exp]; simp [dotProduct]
  have e2 : (core_arithmetic_eq_lem_218 (IsNormLePred22 u) v).re = -(Real.pi * (u ⬝ᵥ (sym v).map im *ᵥ u)) := by
    rw [norm_le_lem_1066]; simp [dotProduct, mulVec]
  have matrix_linear_eq_lem_9940 : m / (2 * (g ^ 2 + 1)) * ‖core_arithmetic_eq_lem_218 (IsNormLePred22 u)‖ ≤ Real.pi * m / 2 * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (cont_norm_le_lem_10 u) hm.le, mul_nonneg (mul_pos p hm).le (sq_nonneg ‖u‖)]
  rw [norm_mul, e1, mul_one, e2, sub_eq_add_neg, Real.exp_add (C * _), ← mul_assoc]
  refine mul_le_mul (hF u) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hY u) p.le]
theorem exp_eq_of_matrix_lem_2 {F : MatrixLinearNs774 g → ℂ} (hF : ConvexMeasureDynNs F) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) : Summable fun n =>
    ‖F (IsNormLePred22 (sumDef_606 Λ a n)) * ex (IsNormLePred22 (sumDef_606 Λ a n) ⬝ᵥ IsNormLePred22 b) * exp (core_arithmetic_eq_lem_218 (IsNormLePred22 (sumDef_606 Λ a n)) v)‖ := by
  obtain ⟨r, hr, h⟩ := exp_norm_exists_lem_6 a b hΛ hF core_arithmetic_eq_lem_15176
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_mul, norm_exp]; gcongr; exact le_add_of_nonneg_right (by positivity)
theorem matrix_linear_prop_lem_732 (h0 : HasSumDerivExpStruct) : CombinatoricsGraphNs120 (matrix_linear_le_lem_2338 Λ a b) where
  add F F' h h' v core_arithmetic_eq_lem_15176 := by
    simp only [sum_eq_lem_1492, Pi.add_apply, add_mul]
    exact (exp_eq_of_matrix_lem_2 a b hΛ h core_arithmetic_eq_lem_15176).of_norm.tsum_add (exp_eq_of_matrix_lem_2 a b hΛ h' core_arithmetic_eq_lem_15176).of_norm
  smul z F v := by simp only [sum_eq_lem_1492, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  matrix_linear_eq_lem_6810 F h v core_arithmetic_eq_lem_15176 := by
    obtain ⟨r, hr, s⟩ := exp_norm_exists_lem_6 a b hΛ h core_arithmetic_eq_lem_15176
    rw [funext (sum_eq_lem_1492 Λ a b F)]; exact (h0 _ _ _ _ v r hr s).1
  deriv_mem_fld F h v core_arithmetic_eq_lem_15176 Δ := by
    obtain ⟨r, hr, s⟩ := exp_norm_exists_lem_6 a b hΛ h core_arithmetic_eq_lem_15176
    rw [funext (sum_eq_lem_1492 Λ a b F), ← ((h0 _ _ _ _ v r hr s).2 Δ).tsum_eq, sum_eq_lem_1492, ← tsum_mul_left]
    exact tsum_congr fun n => by rw [norm_le_lem_1066 _ Δ]; ring
  gen w k v core_arithmetic_eq_lem_15176 x := by
    let c := fun n => (IsNormLePred22 (sumDef_606 Λ a n) ⬝ᵥ w) ^ k * ex (IsNormLePred22 (sumDef_606 Λ a n) ⬝ᵥ IsNormLePred22 b) * exp (core_arithmetic_eq_lem_218 (IsNormLePred22 (sumDef_606 Λ a n)) v)
    let ℓ := fun n => ContinuousLinearMap.mul ℂ ℂ (IsNormLePred22 (sumDef_606 Λ a n) ⬝ᵥ w)
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h0 ℂ _ c ℓ x 1 one_pos ((exp_eq_of_matrix_lem_2 a b hΛ (combinatorics_graph_eq_lem_4396 (combinatorics_graph_eq_lem_4396 (sum_mem_lem_146 (combinatorics_graph_eq_lem_1172 w) k) (matrix_linear_eq_of_norm_lem_4 (x • w) fun _ => le_rfl))
      (matrix_linear_eq_of_norm_lem_4 (f := fun u => (‖u ⬝ᵥ w‖ : ℝ)) w fun _ => by simp)) core_arithmetic_eq_lem_15176).congr fun n => by
        simp only [c, ℓ, Pi.mul_apply, norm_mul, norm_exp, Real.exp_add, ContinuousLinearMap.opNorm_mul_apply, one_mul,
          ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, ofReal_re, mul_comm x]
        ring)
    have e : (fun x : ℂ => matrix_linear_le_lem_2338 Λ a b (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v) = fun y => ∑' n, c n * exp (ℓ n y) := by
      funext y; rw [sum_eq_lem_1492]
      exact tsum_congr fun n => by
        simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm y]; ring
    rw [e]
    refine linear_recurrence_eq_lem_486.differentiableAt.hasDerivAt.congr_deriv ?_
    rw [sum_eq_lem_1492, deriv, ← (linear_recurrence_eq_lem_500 1).tsum_eq]
    exact tsum_congr fun n => by
      simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm x]; ring
end

theorem matrix_linear_eq_lem_4682 {μ : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ} (f : CombinatoricsGraphNs120 μ) (z : ℂ) : CombinatoricsGraphNs120 fun F v => z * μ F v where
  add F F' h h' v core_arithmetic_eq_lem_15176 := by rw [f.add F F' h h' v core_arithmetic_eq_lem_15176, mul_add]
  smul y F v := by rw [f.smul]; ring
  matrix_linear_eq_lem_6810 F h v core_arithmetic_eq_lem_15176 := analyticAt_const.fun_mul (f.matrix_linear_eq_lem_6810 F h v core_arithmetic_eq_lem_15176)
  deriv_mem_fld F h v core_arithmetic_eq_lem_15176 Δ := by
    rw [fderiv_const_mul (f.matrix_linear_eq_lem_6810 F h v core_arithmetic_eq_lem_15176).differentiableAt, ContinuousLinearMap.smul_apply, f.deriv_mem_fld F h v core_arithmetic_eq_lem_15176, smul_eq_mul]; ring
  gen w k v core_arithmetic_eq_lem_15176 x := (f.gen w k v core_arithmetic_eq_lem_15176 x).const_mul z

theorem matrix_linear_eq_of_sum_lem_68 (M : ℕ) (c : MatrixLinearNs1568 g M) (F : MatrixLinearNs774 g → ℂ) (v : complexAnalyticDef_90 g) : sumDef_210 M c F v = ∑' n : Fin g → ℤ,
    F (fun j => n j - ((c (.inr j) : ℕ) : ℂ) / M) * matrixLinearDef_320 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) n := by
  rw [sumDef_210, matrix_linear_le_lem_2338, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = fun j => (n j : ℂ) - ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; push_cast; ring
  simp only [this, matrixLinearDef_320, ex]
  rw [mul_left_comm, ← exp_add]
  congr 2
  have : (fun j => ((c (.inr j) : ℕ) : ℂ) / M) ⬝ᵥ (fun j => ((c (.inl j) : ℕ) : ℂ) / M) =
      (∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / M ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; push_cast; ring

theorem matrix_linear_lt_of_cont_lem (i j : Fin g) : Continuous fun v : complexAnalyticDef_90 g => polynomialRingsDef_766 v i j := by
  simp only [polynomialRingsDef_766, sym, of_apply]; split_ifs <;> fun_prop
theorem sum_lt_lem_70 (i j : Fin g) (a b : ℝ) (x y : complexAnalyticDef_90 g) : polynomialRingsDef_766 (a • x + b • y) i j = a * polynomialRingsDef_766 x i j + b * polynomialRingsDef_766 y i j := by
  simp only [polynomialRingsDef_766, sym, of_apply]; split_ifs <;> simp
theorem matrix_linear_eq_lem_3952 (v : complexAnalyticDef_90 g) (m : Fin g → ℝ) : m ⬝ᵥ (sym v).map im *ᵥ m = ∑ i, ∑ j, m i * m j * polynomialRingsDef_766 v i j := by
  simp only [dotProduct, mulVec, map_apply, polynomialRingsDef_766, Finset.mul_sum, mul_assoc, mul_comm (m _) (im _)]

theorem matrix_linear_lt_lem_394 (h0 : HasSumDerivExpStruct) : IsConvexLtPred := by
  intro g
  have n0 : (0 : ℝ) < polynomial_rings_eq_lem_2 g := by unfold polynomial_rings_eq_lem_2; positivity
  refine ⟨combinatorics_graph_eq_lem_4928, fun w => ⟨combinatorics_graph_eq_lem_1172 w, matrix_linear_eq_of_norm_lem_4 w fun _ => le_rfl⟩, fun F F' h h' => ⟨combinatorics_graph_eq_lem_3012 h h', combinatorics_graph_eq_lem_4396 h h'⟩, ?_, ?_, ?_,
    fun Λ a b h => matrix_linear_prop_lem_732 a b h h0, fun M c v => ⟨matrix_linear_eq_lem_4682 (matrix_linear_prop_lem_732 _ _ one_pos h0) _, ?_, fun j => matrix_linear_eq_of_sum_lem_68 M c _ v⟩⟩
  · rintro v ⟨h1, -, h3, -⟩
    refine ⟨abs_eq_lem_972 v, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
    · exact isHermitian_iff_isSymm.2 ((abs_eq_lem_972 v).map _)
    · refine (mul_pos_iff_of_pos_left n0).1 ?_
      exact lt_of_le_of_lt (Finset.sum_nonneg fun i _ =>
        mul_nonneg ((mul_pos_iff_of_pos_left n0).1 (zero_lt_one.trans (h1 i))).le (sq_nonneg _)) (h3 m hm)
  · have c := matrix_linear_lt_of_cont_lem (g := g)
    refine isOpen_iff_mem_nhds.2 fun v ⟨h1, h2, h3, h4⟩ => ?_
    have k : ∀ᶠ u in 𝓝 v, ∀ m ∈ Metric.sphere (0 : Fin g → ℝ) 1,
        ∑ i, polynomialRingsDef_766 u i i * m i ^ 2 < polynomial_rings_eq_lem_2 g * ∑ i, ∑ j, m i * m j * polynomialRingsDef_766 u i j :=
      (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun m hm =>
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
          rw [← matrix_linear_eq_lem_3952]; exact h3 m (ne_zero_of_mem_unit_sphere ⟨m, hm⟩))
    filter_upwards [k, eventually_all.2 fun i => ContinuousAt.eventually_lt (f := fun _ => (1 : ℝ))
        (g := fun u => polynomial_rings_eq_lem_2 g * polynomialRingsDef_766 u i i) (by fun_prop) (by fun_prop) (h1 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ContinuousAt.eventually_lt (f := fun u => |polynomialRingsDef_766 u i j|)
        (g := fun u => polynomial_rings_eq_lem_2 g * polynomialRingsDef_766 u i i) (by fun_prop) (by fun_prop) (h2 i j),
      eventually_all.2 fun p => ContinuousAt.eventually_lt (f := fun u : complexAnalyticDef_90 g => |(u p).re|) (g := fun _ => (2 : ℝ))
        (Continuous.continuousAt (by fun_prop)) (by fun_prop) (h4 p)] with u k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_844
    refine ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, fun m hm => ?_, linear_recurrence_eq_lem_844⟩
    have p := norm_pos_iff.2 hm
    have := k (‖m‖⁻¹ • m) (by simp [norm_smul, p.ne'])
    rw [← matrix_linear_eq_lem_3952, mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (polynomialRingsDef_766 u _ _), ← Finset.mul_sum] at this
    exact lt_of_mul_lt_mul_left (a := ‖m‖⁻¹ ^ 2) (this.trans_eq (by ring)) (by positivity)
  · rintro x ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ y ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ a b ha hb hab
    have k : ∀ {p q p' q' : ℝ}, p < q → p' < q' → a * p + b * p' < a * q + b * q' := fun h h' => by
      rcases ha.eq_or_lt with rfl | h1
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    have t : ∀ p p' : ℝ, |a * p + b * p'| ≤ a * |p| + b * |p'| := fun p p' => (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    refine ⟨fun i => ?_, fun i j => ?_, fun m hm => ?_, fun p => ?_⟩
    · have := k (x1 i) (core_arithmetic_le_lem_1694 i); rw [sum_lt_lem_70]; linarith
    · have := k (core_arithmetic_le_lem_5742 i j) (y2 i j); rw [sum_lt_lem_70, sum_lt_lem_70]; linarith [t (polynomialRingsDef_766 x i j) (polynomialRingsDef_766 y i j)]
    · have := k (core_arithmetic_le_lem_5916 m hm) (h_val_hyp_172 m hm)
      simp only [matrix_linear_eq_lem_3952, sum_lt_lem_70, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, mul_left_comm _ a, mul_left_comm _ b,
        ← Finset.mul_sum] at this ⊢
      exact this
    · have := k (core_arithmetic_le_lem_306 p) (IsWittSubspaceLtPred50 p)
      simp only [Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul]
      linarith [t (x p).re (y p).re]
  · rw [matrix_linear_eq_of_sum_lem_68, matrix_linear_eq_zero_of_mvpoly_poly_lem_124, mvpolyPolyDef_720]
    refine tsum_congr fun n => ?_
    simp only [matrixLinearDef_320, Pi.one_apply, one_mul, sub_eq_add_neg]
    congr 1
    push_cast
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]

end CoreArithmeticNs1418.P.M

import Proofs.CoreArithmetic.MatrixLinearNs746MatrixLinearNe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.MatrixLinearNs746
open Matrix Complex PureShimura
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 absDef_314 artinGaloisDef_132 coefficientNorm matrixDef_792 matrixDef_106)
open MatrixLinearNs2372.MatrixLinearNs1428 (mvpolyPolySuppDef_10 sym)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 IsMatrixLinearIffPred110 IsMatrixLinearIffPred138 IsDetIffPred6 matrixMatrixDef_14 tau_2 polynomial_rings_eq_lem_2610 matrixLinearDef_1370 absDef_574 MatrixLinearNs2262 MatrixLinearNs1734 matrix_linear_eq_lem_9940)
variable {ι a b c d : Type} {z : ι → ℝ} {R : Subalgebra ℂ (ι → ℂ)} {g r : ℕ}
theorem up {C X : ℝ} {N N' : ℕ} (h : N ≤ N') : C * (1 + |X|) ^ N ≤ |C| * (1 + |X|) ^ N' :=
  mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (by simp) h) (by positivity) (abs_nonneg C)
def PolynomialRingsNs1260 (z : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, ‖f t‖ ≤ C * (1 + |z t|) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => (norm_mul_le _ _).trans
    ((mul_le_mul (h t) (h' t) (norm_nonneg _) ((norm_nonneg _).trans (h t))).trans_eq (by ring))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun t => (norm_add_le _ _).trans
    ((add_le_add ((h t).trans (up (N.le_add_right N'))) ((h' t).trans (up (N'.le_add_left N)))).trans_eq (by ring))⟩
  algebraMap_mem' c := ⟨‖c‖, 0, fun t => by simp⟩
def CoreArithmeticInjNs2 (z X : ι → ℝ) : Prop := (fun t => (X t : ℂ)) ∈ PolynomialRingsNs1260 z
theorem matrix_linear_le_lem_2338 [Fintype a] {f : a → ι → ℂ} (h : ∀ k, f k ∈ R) : (fun t => ∑ k, f k t) ∈ R := Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
variable {X Y : ι → ℝ} {f : ι → ℂ}
theorem CoreArithmeticInjNs2.le (h : CoreArithmeticInjNs2 z X) (e : ∀ t, ‖f t‖ ≤ X t) : f ∈ PolynomialRingsNs1260 z :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans ((norm_real _).ge.trans (h t)))
theorem norm_sum_eq_lem_28 (h : f ∈ PolynomialRingsNs1260 z) : CoreArithmeticInjNs2 z fun t => ‖f t‖ := h.imp fun _ h => h.imp fun _ h t => by simpa using h t
theorem CoreArithmeticInjNs2.add (h : CoreArithmeticInjNs2 z X) (h' : CoreArithmeticInjNs2 z Y) : CoreArithmeticInjNs2 z fun t => X t + Y t := by simp only [CoreArithmeticInjNs2, ofReal_add]; exact add_mem h h'
theorem poly_coeff_mem_of_mvpoly_lem (x : ℝ) : CoreArithmeticInjNs2 z fun _ => x := (PolynomialRingsNs1260 z).algebraMap_mem _
theorem CoreArithmeticInjNs2.core_arithmetic_prop_lem_8 [Fintype a] {X : a → ι → ℝ} (h : ∀ k, CoreArithmeticInjNs2 z (X k)) : CoreArithmeticInjNs2 z fun t => ∑ k, X k t := by simpa only [CoreArithmeticInjNs2, ofReal_sum] using matrix_linear_le_lem_2338 h
theorem CoreArithmeticInjNs2.tensorPower (h : CoreArithmeticInjNs2 z X) (C : ℝ) (N : ℕ) : CoreArithmeticInjNs2 z fun t => C * X t ^ N := by
  simp only [CoreArithmeticInjNs2, ofReal_mul, ofReal_pow]; exact mul_mem (poly_coeff_mem_of_mvpoly_lem C) (pow_mem h N)
theorem matrixDef_726 [Fintype a] {p : ι → a → ℂ} (h : ∀ k, (fun t => p t k) ∈ PolynomialRingsNs1260 z) : CoreArithmeticInjNs2 z fun t => ‖p t‖ := (CoreArithmeticInjNs2.core_arithmetic_prop_lem_8 fun k => norm_sum_eq_lem_28 (h k)).le fun t => by
  rw [norm_real, norm_norm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => Finset.single_le_sum (fun k _ => norm_nonneg (p t k)) (Finset.mem_univ k)
def CombinatoricsGraphNs978 (R : Subalgebra ℂ (ι → ℂ)) (F : ι → Matrix a b ℂ) : Prop := ∀ i j, (fun t => F t i j) ∈ R
variable {F F' : ι → Matrix a b ℂ}
theorem CombinatoricsGraphNs978.mul [Fintype b] {F' : ι → Matrix b c ℂ} (h : CombinatoricsGraphNs978 R F) (h' : CombinatoricsGraphNs978 R F') : CombinatoricsGraphNs978 R fun t => F t * F' t :=
  fun i j => matrix_linear_le_lem_2338 fun k => mul_mem (h i k) (h' k j)
theorem CombinatoricsGraphNs978.sum_le_lem_556 (h : CombinatoricsGraphNs978 (PolynomialRingsNs1260 z) F) (i j) : CoreArithmeticInjNs2 z (fun t => (F t).map re i j) ∧ CoreArithmeticInjNs2 z fun t => (F t).map im i j :=
  ⟨(norm_sum_eq_lem_28 (h i j)).le fun _ => (norm_real _).trans_le (abs_re_le_norm _), (norm_sum_eq_lem_28 (h i j)).le fun _ => (norm_real _).trans_le (abs_im_le_norm _)⟩
theorem abs_le_lem_1718 [Fintype a] [Fintype b] {f : a → b → ℝ} (h : ∀ i j, 0 ≤ f i j) (i j) : f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => h i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h i j) (Finset.mem_univ i))
theorem deriv_coeff_eq_lem_38 {Y : CoreArithmeticNs1920 g ℝ} (h : Y.PosDef) (i j) : |Y i j| ≤ Y i i + Y j j := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have s : Y j i = Y i j := congrFun (congrFun h.1 i) j
  simp [mulVec_add, mulVec_sub, s] at a b
  exact abs_le.2 ⟨by linarith [h.diag_pos (i := i), h.diag_pos (i := j)], by linarith [h.diag_pos (i := i), h.diag_pos (i := j)]⟩
theorem matrix_linear_le_of_abs_sum_lem {Y : CoreArithmeticNs1920 g ℝ} (h : Y.PosDef) {B : ℝ} (p : 0 < B) (b : ∑ i, ∑ j, |Y⁻¹ i j| ≤ B) (m : IsPolynomialRingsEqPred490 g ℝ) : m ⬝ᵥ m ≤ B * (m ⬝ᵥ Y *ᵥ m) := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (B • m - Y⁻¹ *ᵥ m)
  have e : Y *ᵥ Y⁻¹ *ᵥ m = m := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have s : (Y⁻¹ *ᵥ m) ⬝ᵥ Y *ᵥ m = m ⬝ᵥ m := by rw [dotProduct_mulVec, ← mulVec_transpose, show Yᵀ = Y from h.1, e]
  have q : ∀ i, m i * m i ≤ m ⬝ᵥ m := fun i => Finset.single_le_sum (fun k _ => mul_self_nonneg (m k)) (Finset.mem_univ i)
  have k : (Y⁻¹ *ᵥ m) ⬝ᵥ m ≤ (∑ i, ∑ j, |Y⁻¹ i j|) * (m ⬝ᵥ m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by nlinarith [q i, q j, mul_self_nonneg (m i + m j)],
      by nlinarith [q i, q j, mul_self_nonneg (m i - m j)]⟩) (abs_nonneg _)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, s, smul_eq_mul] at a
  have n : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun k _ => mul_self_nonneg (m k)
  exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right b n]) p
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 {G : ℕ} {τ : ArtinGaloisNs1088 G} (h : τ.IsSymm) : sym (mvpolyPolySuppDef_10 τ) = τ := by
  ext i j
  simp only [sym, mvpolyPolySuppDef_10, of_apply]
  split_ifs
  exacts [rfl, h.apply i j]
theorem matrix_linear_eq_lem_8468 {τ : ι → ArtinGaloisNs1088 g} (m : ∀ t, τ t ∈ absDef_314 g) (h : ∀ i j, CoreArithmeticInjNs2 z fun t => artinGaloisDef_132 (τ t) i j) : CombinatoricsGraphNs978 (PolynomialRingsNs1260 z) τ := by
  have y : CombinatoricsGraphNs978 (PolynomialRingsNs1260 z) fun t => matrixMatrixDef_14 ((τ t).map im) := fun i j =>
    ((norm_sum_eq_lem_28 (h (.inl i) (.inr i))).add (norm_sum_eq_lem_28 (h (.inl j) (.inr j)))).le fun t => by
      have k : ∀ i, (τ t).map im i i ≤ ‖(artinGaloisDef_132 (τ t) (.inl i) (.inr i) : ℂ)‖ := fun i => by
        have := ((m t).2.inv.posSemidef.mul_mul_conjTranspose_same ((τ t).map re)).diag_nonneg (i := i)
        rw [show ((τ t).map re)ᴴ = (τ t).map re from (m t).1.map re] at this
        exact (le_add_of_nonneg_right this).trans ((neg_neg _).ge.trans ((neg_le_abs _).trans (norm_real _).ge))
      exact (norm_real _).trans_le ((deriv_coeff_eq_lem_38 (m t).2 i j).trans (add_le_add (k i) (k j)))
  have x := CombinatoricsGraphNs978.mul (F := fun t => matrixMatrixDef_14 ((τ t).map re * ((τ t).map im)⁻¹)) (fun i j => h (.inl i) (.inl j)) y
  intro i j
  convert add_mem (x i j) ((PolynomialRingsNs1260 z).smul_mem (y i j) I) using 2 with t
  change _ = (matrixMatrixDef_14 _ * matrixMatrixDef_14 _ : ArtinGaloisNs1088 g) i j + _
  rw [← core_arithmetic_eq_lem_13686, nonsing_inv_mul_cancel_right _ _ (m t).2.det_pos.ne'.isUnit]
  simp [matrixMatrixDef_14, mul_comm I]
theorem submodule_mem_lem_284 (M : IsMatrixLinearIffPred110) (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6) {T : ι → ArtinGaloisNs1088 (g + r)} (m : ∀ t, T t ∈ absDef_574 g r) (h : CombinatoricsGraphNs978 (PolynomialRingsNs1260 z) fun t => OptimalSubvarieties.matrixLinearDef_1292 (T t))
    {S : MatrixLinearNs1734 r ℝ} (s : ∀ t, (matrixLinearDef_1370 (T t)).map im = S) {F} (hF : OptimalSubvarieties.MatrixLinearNs1428.IsAnalyticNormExistsPred F) : (fun t => F (mvpolyPolySuppDef_10 (T t))) ∈ PolynomialRingsNs1260 z := by
  have k := h.sum_le_lem_556
  simp only [fun t => (core_arithmetic_eq_lem_3720 M MatrixLinearNs2616 (m t)).1, fun t => (core_arithmetic_eq_lem_3720 M MatrixLinearNs2616 (m t)).2] at k
  have c : ∀ i j, CoreArithmeticInjNs2 z fun t => artinGaloisDef_132 (tau_2 (T t)) i j := fun i j => by simpa only [core_arithmetic_eq_lem_4232] using (k (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inl j))).1
  have v : CombinatoricsGraphNs978 (PolynomialRingsNs1260 z) fun t => matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T t)) := fun i j => show CoreArithmeticInjNs2 z fun t => polynomial_rings_eq_lem_2610 (T t) i j by
    simpa only [matrix_linear_eq_zero_lem_1672] using (k (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))).2
  have τ := matrix_linear_eq_lem_8468 (fun t => (m t).2) c
  have σ : CombinatoricsGraphNs978 (PolynomialRingsNs1260 z) fun t => matrixLinearDef_1370 (T t) := fun i j => by
    convert add_mem ((PolynomialRingsNs1260 z).smul_mem (k (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))).2 2⁻¹) ((PolynomialRingsNs1260 z).algebraMap_mem (S i j * I))
      using 2 with t
    simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, ← s t]
  have w := CombinatoricsGraphNs978.mul (F := fun t => matrixDef_792 (tau_2 (T t))) (by
    rintro i (j | j)
    exacts [(PolynomialRingsNs1260 z).algebraMap_mem _, neg_mem (τ i j)]) v
  have u := CombinatoricsGraphNs978.mul (F := fun t => (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T t)).toRows₂)ᵀ) (fun i j => v (.inr j) i) w
  have u' := CombinatoricsGraphNs978.mul (F := fun t => (matrixDef_792 (tau_2 (T t)) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T t)))ᵀ) (F' := fun t => matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T t)).toRows₂) (fun i j => w j i)
    fun i j => v (.inr i) j
  have a : CombinatoricsGraphNs978 (PolynomialRingsNs1260 z) T := fun i j => by
    rw [funext fun t => congrFun (congrFun ((LinearRecurrenceNs110 g r).1 _ (m t)).1.symm i) j]
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [OptimalSubvarieties.IsConvexMeasureExistsPred2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [τ i j, w i j, w j i, sub_mem (σ i j) ((PolynomialRingsNs1260 z).smul_mem (add_mem (u i j) (u' i j)) _)]
  obtain ⟨-, C, N, hF⟩ := hF
  refine ((((poly_coeff_mem_of_mvpoly_lem (1 + ∑ i, ∑ j, Real.exp |S i j|)).add (.core_arithmetic_prop_lem_8 fun i => .core_arithmetic_prop_lem_8 fun j => norm_sum_eq_lem_28 (a i j))).add
    (.core_arithmetic_prop_lem_8 fun i => .core_arithmetic_prop_lem_8 fun j => norm_sum_eq_lem_28 (c (.inr i) (.inl j)))).tensorPower C N).le fun t => ?_
  have p1 : 0 ≤ ∑ i, ∑ j, Real.exp |S i j| := by positivity
  have p2 : 0 ≤ ∑ i, ∑ j, ‖T t i j‖ := by positivity
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ ∑ i, ∑ j, ‖(artinGaloisDef_132 (tau_2 (T t)) (.inr i) (.inl j) : ℂ)‖ := by positivity
  have q := abs_le_lem_1718 fun i j => norm_nonneg (T t i j)
  refine hF _ ((matrix_linear_eq_of_mvpoly_poly_lem_4 (m t).1).symm ▸ m t :) _ (by linarith) ?_
  rw [OptimalSubvarieties.MatrixLinearNs1428.IsExpNormAbsLePred, MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs466, matrix_linear_eq_of_mvpoly_poly_lem_4 (m t).1, matrix_linear_eq_of_mvpoly_poly_lem_4 (τ := tau_2 (T t)) (m t).2.1]
  refine ⟨⟨fun p => (q _ _).trans (by linarith), matrix_linear_le_of_abs_sum_lem (m t).2.2 (by linarith) ?_⟩, fun p => (q _ _).trans (by linarith), fun i j => ?_⟩
  · simp only [norm_real]
    exact le_add_of_nonneg_left (by linarith)
  · rw [show (matrixLinearDef_1370 (T t) i j).im = S i j from congrFun (congrFun (s t) i) j]
    linarith [abs_le_lem_1718 (fun i j => (Real.exp_pos |S i j|).le) i j]
end MixedShimura.MatrixLinearNs746

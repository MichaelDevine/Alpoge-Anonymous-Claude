import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap
import Proofs.ComplexAnalytic.KAnalyticEqDiff
import Proofs.TorusFourier.TorusFourierNs4ConvexMeasure696

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgClosureLoc10} [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers}
  {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (PolynomialRingsStruct384 n)} {R : Finset (PolynomialRingsStruct384 n)} {F : V n → ℂ}
section
open Complex

theorem core_arithmetic_ne_zero_lem_398 (h : MatrixLinearNs1282 Ω) : ∃ J : V n → V n, (∀ a, convex_measure_exists_lem_240 Ω (J a) = Complex.I • convex_measure_exists_lem_240 Ω a) ∧
    (∀ a b, sym (J a) (J b) = sym a b ∧ sym (J a) b = sym (J b) a) ∧
      ∀ a ≠ 0, 0 < sym (J a) a := by
  obtain ⟨E, hE⟩ := h.polynomial_rings_prop_lem_1754
  choose J matrix_eq_zero_lem_168 using fun a => E.surjective (Complex.I • convex_measure_exists_lem_240 Ω a)
  rw [hE] at matrix_eq_zero_lem_168
  have d := matrix_linear_eq_lem_1368 h.1
  have im : ∀ a b : V n, (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [matrix_linear_eq_lem_8408, ← matrix_linear_eq_lem_12622]
    simp [convex_measure_exists_lem_240, artinGaloisDef_132]
  refine ⟨J, matrix_eq_zero_lem_168, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [matrix_eq_zero_lem_168, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (sym (J a) (J b) : ℂ) = sym a b + Complex.I * (sym (J a) b - sym (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (artinGaloisDef_132 b.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a - artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [matrix_eq_zero_lem_168, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (matrix_eq_zero_lem_168 a)).symm
    simpa [convex_measure_exists_lem_240, a1, a2, artinGaloisDef_132, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def matrixDef_524 (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => convex_measure_exists_lem_240 Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def IsMatrixBijEqPred (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => convex_measure_exists_lem_240 Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bij_prop_lem_48 {T : V n →ₗ[ℝ] V n} (hs : ∀ a b, sym (T a) (T b) = sym a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem det_ne_zero_lem_80 (h : MatrixLinearNs1282 Ω) {T₀ : V n →ₗ[ℝ] V n} (k : ∀ a b, sym (T₀ a) (T₀ b) = sym a b) :
    (IsMatrixBijEqPred Ω T₀).det ≠ 0 ∧ MatrixLinearNs1282 ((IsMatrixBijEqPred Ω T₀)⁻¹ * matrixDef_524 Ω T₀) ∧
      ∀ a, convex_measure_exists_lem_240 Ω (T₀ a) = IsMatrixBijEqPred Ω T₀ *ᵥ convex_measure_exists_lem_240 ((IsMatrixBijEqPred Ω T₀)⁻¹ * matrixDef_524 Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : V n ≃ₗ[ℝ] V n, T₀ = T := ⟨.ofBijective T₀ (bij_prop_lem_48 k), rfl⟩
  replace k : ∀ a b, sym (T a) (T b) = sym a b := k
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := core_arithmetic_ne_zero_lem_398 h
  obtain ⟨E, hE⟩ := h.polynomial_rings_prop_lem_1754
  let φ := T.trans E.toLinearEquiv
  have h_step_hyp_60618 : ∀ a, φ a = convex_measure_exists_lem_240 Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [h_step_hyp_60618, h_step_hyp_60618, T.apply_symm_apply, mvpolyPolyDef_950]
  have k' : ∀ a b, sym (T.symm a) b = sym a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have linear_recurrence_eq_lem_500 : ∀ a b, sym (K a) (K b) = sym a b ∧ sym (K a) b = sym (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (core_arithmetic_eq_lem_9840 _ _).1, k], by rw [k', k', (core_arithmetic_eq_lem_9840 _ _).2]⟩
  have linear_recurrence_eq_lem_320 : ∀ a ≠ 0, 0 < sym (K a) a := fun a ha => k' _ _ ▸ prop_fld_68 _ (by simpa using ha)
  have e : ∀ a : V n, φ a = matrixDef_524 Ω T.toLinearMap *ᵥ artinGaloisDef_132 a.1 + IsMatrixBijEqPred Ω T.toLinearMap *ᵥ artinGaloisDef_132 a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [h_step_hyp_60618]
      ext i
      simp [matrixDef_524, IsMatrixBijEqPred, mulVec, dotProduct, artinGaloisDef_132, mul_comm]
  generalize matrixDef_524 Ω T.toLinearMap = A, IsMatrixBijEqPred Ω T.toLinearMap = N at e ⊢
  have c0 : artinGaloisDef_132 (0 : n → ℝ) = 0 := TorusFourierNs4.torus_fourier_eq_zero_lem_2
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = artinGaloisDef_132 (fun i => (v i).re) + Complex.I • artinGaloisDef_132 fun i => (v i).im := by
        ext i
        simp [artinGaloisDef_132, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have sumDef_200 : ((0, y) : V n) = 0 := by_contra fun m => (linear_recurrence_eq_lem_320 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [sym])
      obtain rfl : y = 0 := congrArg Prod.snd sumDef_200
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ convex_measure_exists_lem_240 (N⁻¹ * A) a = φ a := fun a => by
    rw [convex_measure_exists_lem_240, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := linear_recurrence_eq_lem_500 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [sym, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (h_step_hyp_60618 a).symm.trans (p a).symm⟩
  have := linear_recurrence_eq_lem_320 (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [sym] using this

end

omit [Fintype n] [DecidableEq n] in
theorem core_arithmetic_lt_lem_658 (a b : PolynomialRingsStruct384 n) : linear_recurrence_eq_of_computable_lem (a + b) = linear_recurrence_eq_of_computable_lem a + linear_recurrence_eq_of_computable_lem b := by ext <;> simp [linear_recurrence_eq_of_computable_lem]

omit [DecidableEq n] in
theorem core_arithmetic_eq_lem_3842 (a b : PolynomialRingsStruct384 n) : sym (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem b) = IsMatrixSumEqPred2 a b := by simp [sym, IsMatrixSumEqPred2, linear_recurrence_eq_of_computable_lem, dotProduct]

theorem core_arithmetic_exists_lem_1374 : DenseRange (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 n → V n) :=
  abs_eq_lem_938.mono fun _ => CoreArithmeticNs2794.core_arithmetic_exists_lem_1158

theorem core_arithmetic_eq_lem_18712 {T : PolynomialRingsStruct384 n ≃ₗ[ℚ] PolynomialRingsStruct384 n} (h : ∀ a b, IsMatrixSumEqPred2 (T a) (T b) = IsMatrixSumEqPred2 a b) :
    ∃ T' : V n →L[ℝ] V n, (∀ a, T' (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (T a)) ∧ ∀ a b, sym (T' a) (T' b) = sym a b := by
  let r : PolynomialRingsStruct384 n →ₗ[ℚ] V n := (AddMonoidHom.mk' linear_recurrence_eq_of_computable_lem core_arithmetic_lt_lem_658).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => linear_recurrence_eq_of_computable_lem (T (b' i)))
  have e : ∀ a, T' (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : linear_recurrence_eq_of_computable_lem (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [linear_recurrence_eq_of_computable_lem, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (linear_recurrence_eq_of_computable_lem (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => core_arithmetic_exists_lem_1374.induction_on₂ (p := fun x y => sym (T' x) (T' y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, core_arithmetic_eq_lem_3842, core_arithmetic_eq_lem_3842, h]

end CoreArithmeticNs3620

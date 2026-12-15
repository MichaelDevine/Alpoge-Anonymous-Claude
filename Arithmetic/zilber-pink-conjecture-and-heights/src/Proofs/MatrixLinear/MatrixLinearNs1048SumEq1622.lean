import Proofs.MatrixLinear.UFinrankExists70
import Proofs.PolynomialRings.WCombinatoricsGraphNs186

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.E.MatrixLinearNs1048
open Matrix Module PureShimura.L PureShimura.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem sum_eq_lem_1622 (A : CoreArithmeticNs1920 n F) : LinearMap.trace ℚ (IsPolynomialRingsEqPred490 n F) (A.mulVecLin.restrictScalars ℚ) = Algebra.trace ℚ F A.trace := by
  have e : A.mulVecLin.restrictScalars ℚ = ∑ i, LinearMap.single ℚ (fun _ => F) i ∘ₗ
      (LinearMap.proj i ∘ₗ A.mulVecLin.restrictScalars ℚ) := LinearMap.ext fun v => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.proj_apply]
    exact (Finset.univ_sum_single _).symm
  rw [e, map_sum, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', Algebra.trace_apply]
  exact congrArg _ (LinearMap.ext fun t => by simp [mulVec, dotProduct, Pi.single_apply])
theorem matrix_linear_eventually_lem_2 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Matrix ι ι ℤ) (x : ι → R) :
    (T.det : R) • x = T.adjugate.map (Int.cast : ℤ → R) *ᵥ (T.map (Int.cast : ℤ → R) *ᵥ x) := by
  have : T.adjugate.map (Int.cast : ℤ → R) * T.map (Int.cast : ℤ → R) = (T.det : R) • 1 :=
    (Matrix.map_mul (f := Int.castRingHom R)).symm.trans (by
      rw [adjugate_mul]; ext i j
      simp only [map_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite (Int.castRingHom R),
        map_zero, eq_intCast])
  rw [mulVec_mulVec, this, smul_mulVec, one_mulVec]
open scoped Classical in
theorem finrank_prop_of_irred_lem {t : F} (h : ∀ b : 𝓞 F, ∃ z : ℤ, Algebra.trace ℚ F (t * b) = z) : ∃ b : 𝓞 F, (discr F : F) * t = b := by
  choose z hz using fun i => h (RingOfIntegers.basis F i)
  have hT : Algebra.traceMatrix ℚ (integralBasis F) = (Algebra.traceMatrix ℤ (RingOfIntegers.basis F)).map (Int.cast : ℤ → ℚ) :=
    Algebra.traceMatrix_localizationLocalization ℤ _ F (RingOfIntegers.basis F)
  have e := matrix_linear_eventually_lem_2 (Algebra.traceMatrix ℤ (RingOfIntegers.basis F)) ((integralBasis F).equivFun t)
  rw [← hT, Algebra.traceMatrix_of_basis_mulVec] at e
  have m : (discr F : F) * t ∈ Submodule.span ℤ (Set.range (integralBasis F)) := by
    rw [← (integralBasis F).sum_equivFun t, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have k : (discr F : ℚ) * (integralBasis F).equivFun t i =
        (((Algebra.traceMatrix ℤ (RingOfIntegers.basis F)).adjugate *ᵥ z) i : ℤ) := (congrFun e i).trans (by
      simp only [integralBasis_apply, mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (hz k))
    rw [← Rat.cast_intCast, ← Rat.smul_def, smul_smul, k, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨b, hb⟩ := (mem_span_integralBasis F).1 m
  exact ⟨b, hb.symm⟩
theorem artin_galois_eq_lem_4490 (φ : F →ₗ[ℚ] ℚ) (x : F) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem matrix_eq_lem_2338 (φ : F →ₗ[ℚ] ℚ) (X : CoreArithmeticNs1920 n F) (A : CoreArithmeticNs1920 n ℚ) : (X * mvpolyPolyMvpolyDef_106 F A).map φ = X.map φ * A := Matrix.ext fun i k => by
  simp only [map_apply, mul_apply, mvpolyPolyMvpolyDef_106, map_sum, mul_comm (X i _), artin_galois_eq_lem_4490, mul_comm (φ _)]
theorem matrix_eq_lem_902 (φ : F →ₗ[ℚ] ℚ) (X : CoreArithmeticNs1920 n F) (A : CoreArithmeticNs1920 n ℚ) : (mvpolyPolyMvpolyDef_106 F A * X).map φ = A * X.map φ := Matrix.ext fun i k => by
  simp only [map_apply, mul_apply, mvpolyPolyMvpolyDef_106, map_sum, artin_galois_eq_lem_4490]
theorem matrix_linear_exists_lem_22 (X : CoreArithmeticNs1920 n F) : X = ∑ k, finBasis ℚ F k • mvpolyPolyMvpolyDef_106 F (X.map ((finBasis ℚ F).coord k)) := Matrix.ext fun i j => by
  simp only [Matrix.sum_apply, Matrix.smul_apply, mvpolyPolyMvpolyDef_106, map_apply, smul_eq_mul, mul_comm (finBasis ℚ F _), ← Rat.smul_def]
  exact ((finBasis ℚ F).sum_repr _).symm

section
variable (L : MatrixMatrixSumStruct n) (R : Type) [Field R]
def coeff_eq_lem_6 : Subalgebra R (CoreArithmeticNs1920 n R) := Subalgebra.centralizer R (Set.range (ad L R))
variable {L R} {X Y : CoreArithmeticNs1920 n R}
theorem mvpoly_poly_eq_lem_914 : X ∈ coeff_eq_lem_6 L R ↔ ∀ x, X * ad L R x = ad L R x * X :=
  (Subalgebra.mem_centralizer_iff R).trans (Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm))
theorem submodule_matrix_mem_lem_6 (h : X ∈ coeff_eq_lem_6 L R) (x : IsPolynomialRingsEqPred490 n R) : ad L R (X *ᵥ x) = X * ad L R x := ext_iff_mulVec.2 fun y => by
  rw [matrix_eq_lem_1910, mulVec_mulVec, ← mvpoly_poly_eq_lem_914.1 h, ← mulVec_mulVec, matrix_eq_lem_1910 y, mulVec_neg, neg_neg, mulVec_mulVec]
theorem matrix_linear_mem_lem_1862 (h : X ∈ coeff_eq_lem_6 L R) (u v : IsPolynomialRingsEqPred490 n R) : (X *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ v = u ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ X *ᵥ v := by
  rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, submodule_matrix_mem_lem_6 h, submodule_matrix_mem_lem_6 h, mvpoly_poly_eq_lem_914.1 h u, mul_assoc]
variable [CharZero R]
theorem matrix_linear_eq_lem_2360 {J : IsPolynomialRingsEqPred490 n ℝ} (p : J ∈ matrix_linear_nonempty_lem_12 L) (h : X ∈ coeff_eq_lem_6 L R) (h' : Y ∈ coeff_eq_lem_6 L R) : X * Y = Y * X :=
  ext_iff_mulVec.2 fun x => matrix_inj_exists_lem p (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, submodule_matrix_mem_lem_6 h, submodule_matrix_mem_lem_6 h' x, mvpoly_poly_eq_lem_914.1 h' x, submodule_matrix_mem_lem_6 h', mvpoly_poly_eq_lem_914.1 h' (X *ᵥ x), submodule_matrix_mem_lem_6 h, mul_assoc])
theorem matrix_linear_lt_lem_236 (i : Fin n) : polynomialRingsDef_1212 R (Pi.single i 1) = Pi.single i 1 := funext fun k => by
  by_cases h : k = i <;> simp [polynomialRingsDef_1212, Pi.single_apply, h]
theorem matrix_linear_mem_lem_206 (h : ∀ x, X * mvpolyPolyMvpolyDef_106 R (ad L ℚ x) = mvpolyPolyMvpolyDef_106 R (ad L ℚ x) * X) : X ∈ coeff_eq_lem_6 L R := mvpoly_poly_eq_lem_914.2 fun y => by
  have e : ∀ i, X * matrixDef_478 L R (Pi.single i 1) = matrixDef_478 L R (Pi.single i 1) * X := fun i => by
    rw [← matrix_linear_eq_lem_13338, ← matrix_linear_lt_lem_236, matrix_eq_lem_2538, h]
  rw [matrix_linear_eq_lem_13338, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem matrix_linear_mem_lem_1180 {a : CoreArithmeticNs1920 n ℚ} (h : a ∈ coeff_eq_lem_6 L ℚ) : mvpolyPolyMvpolyDef_106 R a ∈ coeff_eq_lem_6 L R := matrix_linear_mem_lem_206 fun x => by rw [← matrix_eq_lem_2100, mvpoly_poly_eq_lem_914.1 h, matrix_eq_lem_2100]
end
theorem matrix_linear_exists_lem_1448 {L : MatrixMatrixSumStruct n} {X : CoreArithmeticNs1920 n F} (h : X ∈ coeff_eq_lem_6 L F) (φ : F →ₗ[ℚ] ℚ) : X.map φ ∈ coeff_eq_lem_6 L ℚ := mvpoly_poly_eq_lem_914.2 fun x => by
  rw [← matrix_eq_lem_2338, ← matrix_eq_lem_902, ← matrix_eq_lem_2538, mvpoly_poly_eq_lem_914.1 h]

variable {D : PolynomialRingsNs280}
theorem matrix_det_eq_lem_316 (s : W.IsPolynomialRingsNeZeroPred D) {a : CoreArithmeticNs1920 D.n ℚ} (h : a ∈ coeff_eq_lem_6 D.L ℚ) (z : a ≠ 0) : ∃ b ∈ coeff_eq_lem_6 D.L ℚ, a * b = 1 := by
  have k := (s.2 (LinearMap.ker a.mulVecLin) fun x y (e : a *ᵥ y = 0) => show a *ᵥ _ = 0 by
    rw [mulVec_mulVec, mvpoly_poly_eq_lem_914.1 h, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t =>
      z (ext_iff_mulVec.2 fun v => (show a *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm)
  have u := (isUnit_iff_isUnit_det a).1 (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 k))
  refine ⟨a⁻¹, mvpoly_poly_eq_lem_914.2 fun x => ?_, mul_nonsing_inv a u⟩
  rw [← mul_nonsing_inv_cancel_right a (a⁻¹ * _) u, mul_assoc a⁻¹, ← mvpoly_poly_eq_lem_914.1 h, nonsing_inv_mul_cancel_left a _ u]
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (s : W.IsPolynomialRingsNeZeroPred D) {a : CoreArithmeticNs1920 D.n ℚ} (h : a ∈ coeff_eq_lem_6 D.L ℚ) (t : ∀ b ∈ coeff_eq_lem_6 D.L ℚ, (a * b).trace = 0) : a = 0 := by_contra fun z => by
  obtain ⟨b, c, e⟩ := matrix_det_eq_lem_316 s h z
  have := t b c
  rw [e, trace_one, Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at this
  exact s.1 (Subsingleton.elim _ _)
theorem finrank_submodule_matrix_exists_lem (s : W.IsPolynomialRingsNeZeroPred D) (j : CoreArithmeticNs1920 D.n ℚ → F) (mvpolyPolyDef_950 : j 1 = 1)
    (polynomial_rings_eq_of_mvpoly_poly_lem_1282 : ∀ a ∈ coeff_eq_lem_6 D.L ℚ, ∀ b ∈ coeff_eq_lem_6 D.L ℚ, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ ε ∈ coeff_eq_lem_6 D.L F, ε * ε = ε ∧ ε ≠ 0 ∧ (∀ a ∈ coeff_eq_lem_6 D.L ℚ, mvpolyPolyMvpolyDef_106 F a * ε = j a • ε) ∧ ∀ X ∈ coeff_eq_lem_6 D.L F, ∃ t : F, X * ε = t • ε := by
  let Z := Subalgebra.toSubmodule (coeff_eq_lem_6 D.L ℚ)
  let J : Z →ₗ[ℚ] F := (AddMonoidHom.mk' (fun a : Z => j a.1) fun a b => (polynomial_rings_eq_of_mvpoly_poly_lem_1282 _ a.2 _ b.2).1).toRatLinearMap
  let B : Z →ₗ[ℚ] Module.Dual ℚ Z := LinearMap.mk₂ ℚ (fun a b : Z => (a.1 * b.1).trace)
    (fun a a' b => by rw [Submodule.coe_add, add_mul, trace_add]) (fun c a b => by rw [Submodule.coe_smul, smul_mul_assoc, trace_smul])
    (fun a b b' => by rw [Submodule.coe_add, mul_add, trace_add]) fun c a b => by rw [Submodule.coe_smul, mul_smul_comm, trace_smul]
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B) Subspace.dual_finrank_eq.symm).1
    ((injective_iff_map_eq_zero B).2 fun a e => Subtype.ext (polynomial_rings_dvd_of_mvpoly_poly_lem s a.2 fun b c => LinearMap.congr_fun e ⟨b, c⟩))
  choose η hη using fun k => sj ((finBasis ℚ F).coord k ∘ₗ J)
  obtain ⟨H, m, t⟩ : ∃ H ∈ coeff_eq_lem_6 D.L F, ∀ a ∈ coeff_eq_lem_6 D.L ℚ, (H * mvpolyPolyMvpolyDef_106 F a).trace = j a := by
    refine ⟨∑ k, finBasis ℚ F k • mvpolyPolyMvpolyDef_106 F (η k).1, sum_mem fun k _ => Subalgebra.smul_mem _ (matrix_linear_mem_lem_1180 (η k).2) _, fun a c => ?_⟩
    rw [← (finBasis ℚ F).sum_repr (j a), Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ((η k).1 * a).trace = (finBasis ℚ F).repr (j a) k := LinearMap.congr_fun (hη k) ⟨a, c⟩
    rw [smul_mul_assoc, ← matrix_eq_lem_2100, trace_smul, ← this, Rat.smul_def, smul_eq_mul, mul_comm]
    exact congrArg (· * _) (by simp [mvpolyPolyMvpolyDef_106, trace])
  have z : ∀ X ∈ coeff_eq_lem_6 D.L F, (∀ b ∈ coeff_eq_lem_6 D.L ℚ, (X * mvpolyPolyMvpolyDef_106 F b).trace = 0) → X = 0 := fun X c e => by
    rw [matrix_linear_exists_lem_22 X]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [polynomial_rings_dvd_of_mvpoly_poly_lem s (matrix_linear_exists_lem_1448 c _) fun b d => ?_, matrix_sum_eq_zero_lem_10, smul_zero]
    rw [← matrix_eq_lem_2338, ← map_zero ((finBasis ℚ F).coord k), ← e b d, trace, trace, map_sum]
    rfl
  have e1 : ∀ a ∈ coeff_eq_lem_6 D.L ℚ, mvpolyPolyMvpolyDef_106 F a * H = j a • H := fun a c => sub_eq_zero.1 (z _
    (sub_mem (mul_mem (matrix_linear_mem_lem_1180 c) m) (Subalgebra.smul_mem _ m _)) fun b d => by
      rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, t b d, matrix_linear_eq_lem_2360 D.mem (matrix_linear_mem_lem_1180 c) m, mul_assoc, ← matrix_eq_lem_2100,
        t _ (mul_mem c d), (polynomial_rings_eq_of_mvpoly_poly_lem_1282 a c b d).2, smul_eq_mul, sub_self])
  have e2 : ∀ X ∈ coeff_eq_lem_6 D.L F, ∃ t : F, X * H = t • H := fun X c =>
    ⟨∑ k, finBasis ℚ F k * j (X.map ((finBasis ℚ F).coord k)), by
      conv_lhs => rw [matrix_linear_exists_lem_22 X]
      rw [Matrix.sum_mul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc, e1 _ (matrix_linear_exists_lem_1448 c _), smul_smul]⟩
  have t1 : H.trace = 1 := by rw [← mvpolyPolyDef_950, ← t 1 (one_mem _), matrix_eq_lem_1778, mul_one]
  obtain ⟨r, hr⟩ := e2 H m
  have abelianHeightsDef_526 : r ≠ 0 := fun e => not_isNilpotent_one (R := F) (t1 ▸ isNilpotent_trace_of_isNilpotent ⟨2, by rw [pow_two, hr, e, zero_smul]⟩)
  refine ⟨r⁻¹ • H, Subalgebra.smul_mem _ m _, ?_, fun e => ?_, fun a c => by rw [mul_smul_comm, e1 a c, smul_comm], fun X c => ?_⟩
  · rw [smul_mul_smul_comm, hr, smul_smul, inv_mul_cancel_right₀ abelianHeightsDef_526]
  · have := congrArg trace e
    rw [trace_smul, t1, trace_zero, smul_eq_mul, mul_one] at this
    exact inv_ne_zero abelianHeightsDef_526 this
  · obtain ⟨u, hu⟩ := e2 X c
    exact ⟨u, by rw [mul_smul_comm, hu, smul_comm]⟩

end PureShimura.E.MatrixLinearNs1048

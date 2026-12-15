import Proofs.MatrixLinear.CoreArithmeticNs1408FinrankSubmoduleMatrix
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixDerivEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.CoreArithmeticNs304
open Matrix Complex Filter Topology CoreArithmeticNs1408
open MatrixLinearNs2372.MatrixLinearNs1428 (IsAnalyticMatrixMatrixEqPred convexMeasureDef_96 matrix_linear_eq_lem_8370 matrix_linear_eq_lem_13076)
open PureShimura.N.CoreArithmeticNs322 (MatrixLinearNs2564 core_arithmetic_iff_lem_476)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
section
variable {E l m n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype m] {s : Set E} {F : E → Matrix m n ℂ} {q v : E}

omit [Fintype m] in
theorem matrix_mem_lem_30 (A : Matrix m n ℂ) : IsAnalyticMatrixMatrixEqPred ℂ (fun _ : E => A) s := fun _ _ => analyticOnNhd_const
theorem matrix_linear_le_lem_46 (A : Matrix l m ℂ) (h : IsAnalyticMatrixMatrixEqPred ℂ F s) :
    IsAnalyticMatrixMatrixEqPred ℂ (fun x => A * F x) s ∧ ∀ x ∈ s, ∀ v, convexMeasureDef_96 ℂ (fun y => A * F y) x v = A * convexMeasureDef_96 ℂ F x v :=
  ((matrix_linear_eq_lem_8370 ℂ E s).1 l m n _ F (matrix_mem_lem_30 A) h).imp_right fun k x hx v => by
    rw [k x hx, show convexMeasureDef_96 ℂ (fun _ : E => A) x v = 0 from Matrix.ext fun i j => by simp [convexMeasureDef_96], Matrix.zero_mul, zero_add]
theorem matrix_det_deriv_eq_lem [Fintype n] [DecidableEq n] (A : Matrix n m ℂ) (G : Matrix m m ℂ) (h : IsAnalyticMatrixMatrixEqPred ℂ F {q}) (u : (A * G * F q).det ≠ 0) :
    IsAnalyticMatrixMatrixEqPred ℂ (fun p => G * F p * (A * G * F p)⁻¹) {q} ∧ ∀ v (X Y : Matrix m m ℂ) (W : Matrix n n ℂ), G * X = Y * G →
      convexMeasureDef_96 ℂ F q v = X * F q - F q * W →
      ∀ Z : Matrix m n ℂ, Z = G * F q * (A * G * F q)⁻¹ → convexMeasureDef_96 ℂ (fun p => G * F p * (A * G * F p)⁻¹) q v = Y * Z - Z * (A * (Y * Z)) ∧
        fderiv ℂ (fun p => (A * G * F p).det) q v = (A * G * F q).det * ((A * (Y * Z)).trace - W.trace) := by
  obtain ⟨a1, a2⟩ := matrix_linear_le_lem_46 G h
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_le_lem_46 (A * G) h
  obtain ⟨c1, c2⟩ := (matrix_linear_eq_lem_8370 ℂ E {q}).1 _ _ _ _ _ a1 (((matrix_linear_eq_lem_8370 ℂ E {q}).2.2 n _ mvpoly_poly_eq_lem_1986).2.2 fun x hx => hx ▸ u)
  refine ⟨c1, fun v X Y W e d Z z => ?_⟩
  obtain ⟨d1, d2⟩ := matrix_linear_eq_lem_13076 ℂ E n _ q v mvpoly_poly_eq_lem_1986 u
  have e1 : G * convexMeasureDef_96 ℂ F q v = Y * (G * F q) - G * F q * W := by
    rw [d, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
  have e2 : (A * G * F q)⁻¹ * (A * G * convexMeasureDef_96 ℂ F q v) = (A * G * F q)⁻¹ * (A * (Y * (G * F q))) - W := by
    rw [Matrix.mul_assoc A G (convexMeasureDef_96 _ _ _ _), e1, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc A _ W, ← Matrix.mul_assoc A G,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  rw [c2 q rfl, d1, d2, a2 q rfl, polynomial_rings_eq_lem_4406 q rfl, e1, e2, trace_sub, trace_mul_comm, z]
  generalize (A * G * F q)⁻¹ = R
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, and_true]
  abel
end
section
variable {E l m n : Type} [Fintype m] {S : Subring ((E → ℂ) × (E → ℂ))}
def CoreArithmeticNs3660 (S : Subring ((E → ℂ) × (E → ℂ))) (F F' : E → Matrix l n ℂ) : Prop := ∀ i j, ((F · i j), (F' · i j)) ∈ S
theorem CoreArithmeticNs3660.mul {F F' : E → Matrix l m ℂ} {G G' : E → Matrix m n ℂ} (h : CoreArithmeticNs3660 S F F') (k : CoreArithmeticNs3660 S G G') :
    CoreArithmeticNs3660 S (fun q => F q * G q) fun q => F' q * G' q := fun i j => by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => mul_mem (h i l) (k l j) using 1
  ext q <;> simp [mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem CoreArithmeticNs3660.mvpoly_poly_eq_lem_4 {F F' : E → Matrix m m ℂ} (h : CoreArithmeticNs3660 S F F') : (fun q => (F q).trace, fun q => (F' q).trace) ∈ S := by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => h l l using 1
  ext q <;> simp [trace, Prod.fst_sum, Prod.snd_sum]
end
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448)

theorem core_arithmetic_eq_lem_21634 (s : Set (ℂ × (Fin K.N → ℂ))) : IsAnalyticMatrixMatrixEqPred ℂ K.matrix_norm_sum_eq_lem s := ((matrix_linear_eq_lem_8370 ℂ _ s).1 _ _ _ _ _ (fun i j _ _ =>
  MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 K.B.mulVecLin _).comp analyticAt_snd)) i j) (matrix_mem_lem_30 _)).1
include artinGaloisDef_260
theorem core_arithmetic_eq_lem_19498 (p q : ℂ × (Fin K.N → ℂ)) : convexMeasureDef_96 ℂ K.matrix_norm_sum_eq_lem p q = D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) * K.B.map star := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.matrix_linear_eq_lem_4996, abelian_heights_eq_of_ideal_prime_lem (core_arithmetic_eq_lem_176 K _) (core_arithmetic_eq_lem_176 K _), L.sum_eq_zero_lem_176]
  have t := det_eq_lem_342 c (witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K _)) (by rw [← L.matrix_linear_eq_lem_7480, ← mulVec_add, witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K _)])
    (by rw [← L.matrix_linear_eq_lem_7996, ← mulVec_sub, witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K _)])
  have e : ∀ s : ℂ, D.e2 (K.B *ᵥ (p.2 + s • q.2)) = D.e2 (K.B *ᵥ p.2) + s • (D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) +
      s • ((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2)) := fun s => by
    simp only [PolynomialRingsNs280.e2, mulVec_add, mulVec_smul, L.matrix_linear_eq_lem_7480, L.matrix_linear_eq_zero_lem_1314, sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      one_mul, c, mul_assoc, t]
    module
  generalize D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) = M at e ⊢
  generalize (2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2 = M' at e
  ext i a
  refine (N.CoreArithmeticNs322.deriv_eq_lem_6 (c := K.matrix_norm_sum_eq_lem p i a) (ψ := fun s => (M * K.B.map star) i a + s * (M' * K.B.map star) i a)
    (core_arithmetic_eq_lem_21634 K {p} i a p rfl).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [CoreArithmeticNs812.matrix_norm_sum_eq_lem, Prod.snd_add, Prod.smul_snd, e, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul]
  rfl
theorem core_arithmetic_eq_lem_3598 (x : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : convexMeasureDef_96 ℂ K.matrix_norm_sum_eq_lem p (K.V x p) =
    ad D.L ℂ x.2 * K.matrix_norm_sum_eq_lem p - K.matrix_norm_sum_eq_lem p * (K.A.map star * (ad D.L ℂ x.2 * K.matrix_norm_sum_eq_lem p)) ∧
    (K.V x p).1 = p.1 * (x.1 - (K.A.map star * (ad D.L ℂ x.2 * K.matrix_norm_sum_eq_lem p)).trace) := by
  obtain ⟨p1, p2⟩ := matrix_eq_lem_2784 K
  have i := mul_eq_one_comm.1 (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_zero_lem_140 D.mem (N.CoreArithmeticNs322.matrix_eq_zero_lem_152 (N.CoreArithmeticNs322.convexMeasureDef_696 mvpoly_poly_coeff_le_lem_62) (core_arithmetic_eq_lem_176 K p.2)))
  rw [core_arithmetic_eq_lem_19498 K artinGaloisDef_260, matrix_linear_eq_of_zmod_lem_94, core_arithmetic_eq_lem_22218]
  have g := ((artinGaloisDef_260 D).1 _ (witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K p.2))).2 (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)
  rw [mulVec_mulVec, i, one_mulVec] at g
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2 = b at g ⊢
  have m : D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ b = D.pm D.y₀ *ᵥ b := by rw [← core_arithmetic_eq_lem_22218 K b, core_arithmetic_eq_lem_176]
  have k := IsCoreArithmeticLePred342 mvpoly_poly_coeff_le_lem_62 (Z := b - D.pm D.y₀ *ᵥ b) (by rw [mulVec_sub, m, sub_self])
  have pb : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * K.B.map star = K.B.map star := by rw [p1, Matrix.mul_assoc, p2, Matrix.mul_one]
  have ae : K.A.map star * D.e2 (K.B *ᵥ p.2) = K.A.map star := by
    have : K.A.map star * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = K.A.map star := by rw [p1, ← Matrix.mul_assoc, p2, Matrix.one_mul]
    rw [← this, Matrix.mul_assoc, CombinatoricsGraphNs1064.P.poly_prop_of_coeff_lem_4 mvpoly_poly_coeff_le_lem_62 (core_arithmetic_eq_lem_176 K _)]
  replace k := congrArg (· * K.B.map star) k
  simp only [Matrix.mul_assoc, pb] at k
  rw [← Matrix.mul_assoc, L.matrix_linear_eq_lem_7996, mul_sub, core_arithmetic_eq_zero_lem_122 m, sub_zero, Matrix.sub_mul, p1] at k
  simp only [Matrix.mul_assoc] at k
  rw [CoreArithmeticNs812.matrix_norm_sum_eq_lem, ← Matrix.mul_assoc (ad D.L ℂ x.2), ← g, Matrix.mul_assoc _ (ad D.L ℂ b), ← Matrix.mul_assoc (K.A.map star), ae,
    Matrix.mul_assoc _ (K.B.map star), k, ← Matrix.mul_sub, sub_sub_cancel, Matrix.mul_assoc]
  refine ⟨rfl, congrArg (fun t => p.1 * (x.1 - t)) ?_⟩
  change (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * ad D.L ℂ b).trace = _
  rw [p1, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

omit K in
theorem matrix_norm_sum_eq_lem (ch : N.PolynomialRingsMapsNs) : IsFinrankExistsPred178 := by
  intro D K c n
  have u := c.ok.2.2.1.1
  have linear_recurrence_eq_lem_96 : ∀ y ∈ D.X, ∀ s, K.matrix_norm_sum_eq_lem (s, K.cd y) = CombinatoricsGraphNs1064.P.E D y * K.B.map star := fun y hy s =>
    congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
  obtain ⟨Λ, l1, sqrtNormIntegralDef⟩ : ∃ Λ : Matrix (Fin K.N) (Fin K.N) ℂ, K.lam c = c.s * det Λ ∧ (K.matrix_norm_sum_eq_lem (1, K.cd c.y)).map c.σ = c.h⁻¹ * K.matrix_norm_sum_eq_lem (c.s, K.cd c.y') * Λ :=
    ⟨_, rfl, by rw [linear_recurrence_eq_lem_96 _ c.ok.1, linear_recurrence_eq_lem_96 _ c.ok.2.1, Matrix.mul_assoc c.h⁻¹, ← matrixDef_10 K c artinGaloisDef_260 ch, nonsing_inv_mul_cancel_left _ _ u]⟩
  have core_arithmetic_le_lem_1308 : n (c.s, K.cd c.y') * Λ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc c.h⁻¹, ← sqrtNormIntegralDef, ← witt_subspace_eq_lem_6, linear_recurrence_eq_lem_96 _ c.ok.1, (CoreArithmeticNs1408.matrix_norm_sum_eq_lem K artinGaloisDef_260 ch c.ok.1).2.2, submodule_matrix_le_lem]
  have core_arithmetic_le_lem_2090 : (n (c.s, K.cd c.y')).det * Λ.det = 1 := by rw [← det_mul, core_arithmetic_le_lem_1308, det_one]
  have n0 := left_ne_zero_of_mul_eq_one core_arithmetic_le_lem_2090
  have matrix_linear_eq_lem_6810 : ∀ q, AnalyticAt ℂ (fun p => (n p).det) q := fun q =>
    ((matrix_linear_eq_lem_8370 ℂ _ {q}).2.2 _ _ (matrix_linear_le_lem_46 _ (core_arithmetic_eq_lem_21634 K _)).1).1 q rfl
  have R := fun q => matrix_det_deriv_eq_lem ((K.A.map star).map c.σ) c.h⁻¹ (core_arithmetic_eq_lem_21634 K {q})
  have g : ∀ x, c.h⁻¹ * ad D.L ℂ (c.τ x).2 = (ad D.L ℂ x.2).map c.σ * c.h⁻¹ := fun x => by
    have := c.ok.2.2.1.2 (c.σ ∘ x.2)
    rw [← mul_nonsing_inv_cancel_right _ (ad D.L ℂ (c.τ x).2) u, CoreArithmeticNs3204.τ, ← this, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
    exact congrArg (· * _) (matrix_sum_eq_lem_132 (c.σ : ℂ →+* ℂ) x.2)
  have ev := (matrix_linear_eq_lem_6810 _).continuousAt.eventually_ne n0
  obtain ⟨T, hT⟩ : ∃ T : Set ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ P : _ → Prop, (∀ a ∈ T, P a) ↔
      (∀ a, P (fun _ => a, fun _ => c.σ a)) ∧ (∀ i a, P ((K.matrix_norm_sum_eq_lem · i a), fun p => (c.h⁻¹ * K.matrix_norm_sum_eq_lem p * (n p)⁻¹) i a)) ∧
        P (Prod.fst, fun p => p.1 / ((n p).det * K.lam c)) :=
    ⟨{b | (∃ a, _ = b) ∨ (∃ i a, _ = b) ∨ _ = b}, fun P => ⟨fun h => ⟨fun a => h _ (.inl ⟨a, rfl⟩),
      fun i a => h _ (.inr (.inl ⟨i, a, rfl⟩)), h _ (.inr (.inr rfl))⟩, fun h b m =>
        m.elim (fun ⟨a, e⟩ => e ▸ h.1 a) fun m => m.elim (fun ⟨i, a, e⟩ => e ▸ h.2.1 i a) fun e => e ▸ h.2.2⟩⟩
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := (hT (· ∈ Subring.closure T)).1 fun _ h => Subring.subset_closure h
  have m1 := fun x : IsPolynomialRingsEqPred490 D.n ℂ => CoreArithmeticNs3660.mul (F := fun _ => ad D.L ℂ x) (F' := fun _ => (ad D.L ℂ x).map c.σ) (fun i j => t1 _) t2
  have log_sum_prod_exists_lem := fun x => CoreArithmeticNs3660.mul (F := fun _ => K.A.map star) (F' := fun _ => (K.A.map star).map c.σ) (fun i j => t1 _) (m1 x)
  refine ⟨n0, ((hT fun a => K.G c a.1 a.2).1 ((ComplexAnalyticNs114.complex_analytic_eq_lem_96 _ _ K.V (core_arithmetic_eq_lem_13344 K) _ _ _ _).2.2.2.1 T ((hT _).2 ⟨fun a =>
    ⟨analyticAt_const, analyticAt_const, rfl, fun x => ⟨0, zero_mem _, .of_eq (ComplexAnalyticNs114.polynomial_rings_eq_zero_lem_504 a), .of_eq (ComplexAnalyticNs114.polynomial_rings_eq_zero_lem_504 _)⟩⟩,
    fun i a => ⟨core_arithmetic_eq_lem_21634 K {_} i a _ rfl, (R _ n0).1 i a _ rfl, ?_, fun x => ⟨_, sub_mem (m1 x.2 i a) (CoreArithmeticNs3660.mul t2 (log_sum_prod_exists_lem x.2) i a),
      .of_forall fun q => congrFun₂ (core_arithmetic_eq_lem_3598 K artinGaloisDef_260 x q).1 i a, ev.mono fun q h =>
        congrFun₂ ((R q h).2 _ _ _ _ (g x) (core_arithmetic_eq_lem_3598 K artinGaloisDef_260 _ q).1 _ rfl).1 i a⟩⟩,
    analyticAt_fst, analyticAt_fst.div ((matrix_linear_eq_lem_6810 _).mul analyticAt_const) ?_, ?_, fun x => ⟨_, mul_mem matrix_linear_le_lem_2088 (sub_mem (t1 x.1) (log_sum_prod_exists_lem x.2).mvpoly_poly_eq_lem_4),
      .of_forall fun q => (DFunLike.congr_fun fderiv_fst (K.V x q)).trans (core_arithmetic_eq_lem_3598 K artinGaloisDef_260 x q).2, ev.mono fun q h => ?_⟩⟩))).2⟩
  · exact (congrFun₂ sqrtNormIntegralDef i a).trans (by rw [← inv_eq_right_inv core_arithmetic_le_lem_1308])
  · exact l1 ▸ mul_ne_zero n0 (mul_ne_zero c.ok.2.2.2.1 (right_ne_zero_of_mul_eq_one core_arithmetic_le_lem_2090))
  · change c.σ 1 = c.s / _
    rw [l1, mul_left_comm, core_arithmetic_le_lem_2090, mul_one, div_self c.ok.2.2.2.1, map_one]
  have := mvpoly_poly_ne_zero_lem_320 (k := 1) ((K.lam c)⁻¹ • ContinuousLinearMap.fst ℂ ℂ _).differentiableAt (matrix_linear_eq_lem_6810 q).differentiableAt h (K.V (c.τ x) q)
  rw [ContinuousLinearMap.fderiv, ((R q h).2 _ _ _ _ (g x) (core_arithmetic_eq_lem_3598 K artinGaloisDef_260 _ q).1 _ rfl).2, mul_div_cancel_left₀ _ h] at this
  refine ((congrArg (fderiv ℂ · q _) (funext fun p => show p.1 / (_ * _) = _ * p.1 / _ ^ 1 by ring)).trans this).trans ?_
  change (_ * (K.V (c.τ x) q).1 - _ * (_ * q.1)) / _ = q.1 / ((n q).det * K.lam c) * ((c.τ x).1 - trace ((K.A.map star).map c.σ *
    ((ad D.L ℂ x.2).map c.σ * (c.h⁻¹ * K.matrix_norm_sum_eq_lem q * ((K.A.map star).map c.σ * c.h⁻¹ * K.matrix_norm_sum_eq_lem q)⁻¹))))
  rw [(core_arithmetic_eq_lem_3598 K artinGaloisDef_260 _ q).2]
  push_cast
  ring

end PureShimura.MatrixLinearNs826.CoreArithmeticNs304

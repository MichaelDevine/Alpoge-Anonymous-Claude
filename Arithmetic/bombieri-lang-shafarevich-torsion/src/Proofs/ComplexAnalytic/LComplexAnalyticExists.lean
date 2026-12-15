import Proofs.MatrixLinear.LMatrixLinearMem
import Proofs.CoreArithmetic.LPolyCoeffNat

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module
open Complex Filter Topology
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {x y b : IsPolynomialRingsEqPred490 D.n ℝ}

theorem complex_analytic_exists_of_submodule_lem {n : ℕ} {L : MatrixMatrixSumStruct n} {R : Type} [Field R] (V : Submodule R (IsPolynomialRingsEqPred490 n R))
    (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ x = 0) → w = 0) (z : IsPolynomialRingsEqPred490 n R) :
    ∃ b ∈ V, ∀ x ∈ V, (z - b) ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ x = 0 := by
  obtain ⟨b, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm
    (f := (toBilin' (matrix_linear_mem_lem_2370 L R)).restrict V)).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (h w w.2 fun x a =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨x, a⟩))) (toBilin' (matrix_linear_mem_lem_2370 L R) z ∘ₗ V.subtype)
  refine ⟨b, b.2, fun x a => ?_⟩
  rw [sub_dotProduct, sub_eq_zero, ← toBilin'_apply', ← toBilin'_apply']
  exact (LinearMap.congr_fun e ⟨x, a⟩).symm
theorem complex_analytic_eq_zero_lem_56 (h : D.ArtinGaloisNs1668 U y) : ∀ w ∈ matrixLinearDef_666 U, (∀ x ∈ matrixLinearDef_666 U, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0) → w = 0 :=
  fun w a k => by_contra fun polynomial_rings_lt_lem_158 => (matrix_linear_lt_lem_212 h.1 polynomial_rings_lt_lem_158).ne
    (k _ (add_mem a ((matrixLinearDef_666 U).smul_mem _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 w a)))))
theorem complex_analytic_eq_zero_lem_58 {w : IsPolynomialRingsEqPred490 D.n ℚ} (h : ∀ x ∈ U, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) : ∀ x ∈ matrixLinearDef_666 U, matrix_linear_prop_of_prime_lem_26 w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 :=
  fun x a => (toBilin'_apply' _ _ _).symm.trans ((submodule_iff_lem_198 (W := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ) (matrix_linear_prop_of_prime_lem_26 w)))).2 (fun z c =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (h z c))) a)
theorem complex_analytic_eq_zero_of_submodule_lem {n : ℕ} {K : Type} [Field K] (ι : ℤ →+* K) (v : CoreArithmeticNs1920 n ℤ) (N : K) (V : Submodule K (IsPolynomialRingsEqPred490 n K))
    (κ : CoreArithmeticNs1920 n K) (h : ∀ i, (fun j => ι (v j i)) ∈ V ∧ ∀ x ∈ V, (N • Pi.single i (1 : K) - fun j => ι (v j i)) ⬝ᵥ κ *ᵥ x = 0)
    (z : IsPolynomialRingsEqPred490 n K) : v.map ι *ᵥ z ∈ V ∧ ∀ x ∈ V, (N • z - v.map ι *ᵥ z) ⬝ᵥ κ *ᵥ x = 0 := by
  have e : v.map ι *ᵥ z = ∑ i, z i • fun j => ι (v j i) := funext fun j => by simp [mulVec, dotProduct, mul_comm]
  refine ⟨e ▸ sum_mem fun i _ => V.smul_mem _ (h i).1, fun x a => ?_⟩
  rw [e, congrArg (N • ·) (pi_eq_sum_univ' z), Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, (h i).2 x a, smul_zero]
theorem complex_analytic_eq_zero_lem_32 {n : ℕ} (i : Fin n) : submoduleDef_248 (Pi.single i 1) = Pi.single i 1 :=
  funext fun j => by simp [submoduleDef_248, Pi.single_apply]
theorem complex_analytic_prop_lem_120 {N : ℕ} (MatrixLinearNs996 : 0 < N) (v : Fin D.n → IsPolynomialRingsEqPred490 D.n ℤ)
    (h : ∀ i, submoduleDef_248 (v i) ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • Pi.single i (1 : ℚ) - submoduleDef_248 (v i)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) :
    D.MatrixLinearNs80 U N (of v)ᵀ :=
  ⟨MatrixLinearNs996, fun a => (congrArg (fun b => b ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • submoduleDef_248 a - b) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) (funext fun i =>
    (Int.castRingHom ℚ).map_mulVec _ a i)).mpr (complex_analytic_eq_zero_of_submodule_lem (Int.castRingHom ℚ) (of v)ᵀ N U _ h (submoduleDef_248 a))⟩
theorem complex_analytic_exists_lem_92 (h : D.ArtinGaloisNs1668 U y) : ∃ N v, D.MatrixLinearNs80 U N v := by
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun i => complex_analytic_exists_of_submodule_lem U (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (complex_analytic_eq_zero_lem_56 h _ (submodule_iff_lem_144 a) (complex_analytic_eq_zero_lem_58 k)) j)) (Pi.single i 1)
  obtain ⟨N, MatrixLinearNs996, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i j, (b i j).den ∣ N := ⟨∏ p : Fin D.n × Fin D.n, (b p.1 p.2).den,
    Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))⟩
  choose c hc using hN
  refine ⟨N, _, complex_analytic_prop_lem_120 MatrixLinearNs996 (fun i j => c i j * (b i j).num) fun i => ?_⟩
  rw [show (submoduleDef_248 fun j => c i j * (b i j).num) = (N : ℚ) • b i from funext fun j => by
    rw [hc i j]; simp [submoduleDef_248, mul_comm, ← mul_assoc], ← smul_sub]
  exact ⟨U.smul_mem _ (mvpoly_poly_eq_lem_1986 i), fun x a => by rw [smul_dotProduct, polynomial_rings_eq_lem_4406 i x a, smul_zero]⟩
theorem complex_analytic_iff_lem_64 (h : y ∈ D.X) : D.pm y * D.pm y = D.pm y ∧ D.mvpoly_poly_coeff_ne_zero_lem y * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem y := by
  rw [core_arithmetic_eq_lem_25652, core_arithmetic_iff_lem_1020]
  exact convexMeasureDef_370 (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ h)) (by rw [sub_self, sub_self])
theorem complex_analytic_iff_lem (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (h : D.ArtinGaloisNs1668 U y) {N v} (p : D.MatrixLinearNs80 U N v) (a : x ∈ D.X) :
    D.WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) x ↔ D.ArtinGaloisNs1668 U x := by
  have k := complex_analytic_eq_zero_of_submodule_lem (Int.castRingHom ℝ) v N (matrixLinearDef_666 U) (matrix_linear_mem_lem_2370 D.L ℝ) fun i => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single i 1)
    exact ⟨(congrArg (· ∈ matrixLinearDef_666 U) (funext fun j => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248])).mp (submodule_iff_lem_144 p1), fun z c => (congrArg (· ⬝ᵥ _)
      (funext fun j => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])).trans (complex_analytic_eq_zero_lem_58 p2 z c)⟩
  rw [show v.map (Int.cast : ℤ → ℂ) = (v.map (Int.castRingHom ℝ)).map ofReal from
    Matrix.ext fun i j => (ofReal_intCast _).symm]
  generalize v.map (Int.castRingHom ℝ) = w at k
  refine ⟨fun c => ⟨a, h.2.1, fun z m => ?_⟩, fun c => ?_⟩
  · rw [← (matrixLinearDef_666 U).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0), ← mulVec_smul, sub_eq_zero.1 (complex_analytic_eq_zero_lem_56 h _
      (sub_mem ((matrixLinearDef_666 U).smul_mem _ (submodule_iff_lem_144 m)) (k _).1) (k _).2), mulVec_mulVec, ← ((artinGaloisDef_260 D).2.2 x a).2.2.1 w c,
      ← mulVec_mulVec]
    exact (k _).1
  have e : w * ad D.L ℝ x = ad D.L ℝ x * w := ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine sub_eq_zero.1 (complex_analytic_eq_zero_lem_56 h _ (sub_mem (k _).1 (matrix_linear_mem_of_submodule_lem_232 c.2.2 _ (k z).1)) fun u m => ?_)
    rw [← sub_sub_sub_cancel_left _ _ ((N : ℝ) • ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_smul,
      ← mulVec_sub, matrix_eq_lem_1636, (k z).2 _ (matrix_linear_mem_of_submodule_lem_232 c.2.2 u m), neg_zero, sub_zero]
  have e1 : Commute (w.map ofReal) (D.artinGaloisDef_152 x) := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400]
    exact Commute.map e ofRealHom.mapMatrix
  have c1 : Commute _ (D.pm x) := ((e1.smul_right I).sub_right (e1.pow_right 2)).smul_right _
  have c2 : Commute _ (D.mvpoly_poly_coeff_ne_zero_lem x) := (((e1.smul_right I).add_right (e1.pow_right 2)).smul_right _).neg_right
  exact ⟨by rw [← c1.eq, mul_assoc, mul_sub, mul_one, (complex_analytic_iff_lem_64 a).1, sub_self, mul_zero], by
    rw [mul_assoc, c2.eq, ← mul_assoc, sub_mul, one_mul, (complex_analytic_iff_lem_64 a).2, sub_self, zero_mul]⟩
theorem complex_analytic_iff_lem_24 (h : D.ArtinGaloisNs1668 U y) : Lie.IsMvpolyPolyMvpolyLePred2 D.L y b ∈ core_arithmetic_le_lem U ↔ b ∈ matrixLinearDef_666 U := by
  have c : ∀ z ∈ matrixLinearDef_666 U, mvpoly_poly_eq_lem_10 z ∈ core_arithmetic_le_lem U := fun z a => convex_measure_iff_lem_52.2 fun φ =>
    matrix_linear_iff_lem_1258.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)
  exact ⟨fun a => matrix_linear_iff_lem_1258.2 fun φ => (congrArg (· ∈ U) (funext fun i => congrArg φ (inj_eq_lem_396 b i))).mp
    (convex_measure_iff_lem_52.1 a (φ ∘ₗ reLm.restrictScalars ℚ)), fun a => add_mem (c b a) ((core_arithmetic_le_lem U).smul_mem I (c _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 b a)))⟩
theorem finrank_eq_lem_104 (h : D.ArtinGaloisNs1668 U y) : finrank ℂ (D.slice U y) = D.finrankDef_12 U y := by
  have e : (matrixLinearDef_666 U ⊓ D.pp y).map (matrixLinearDef_1410 D y) = (D.slice U y).restrictScalars ℝ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun b a => ⟨(complex_analytic_iff_lem_24 h).2 a.1, _, matrix_linear_exists_lem_264 h.1 a.2⟩) ?_
    rintro ξ ⟨a, η, c⟩
    have k : D.artinGaloisDef_152 y *ᵥ ξ = -I • ξ := by
      rw [← c, mulVecLin_apply, mulVec_mulVec, ← smul_mulVec, PolynomialRingsNs280.pm, mul_smul_comm, mul_sub, ← pow_succ', PolynomialRingsNs280.artinGaloisDef_152,
        matrix_linear_eq_lem_2648 (connectedComponentIn_subset _ _ h.1), mul_smul_comm, ← pow_two]
      congr 1
      match_scalars <;> ring_nf
      simp
      norm_num
    obtain ⟨u, v, rfl⟩ : ∃ u v, ξ = mvpoly_poly_eq_lem_10 u + I • mvpoly_poly_eq_lem_10 v :=
      ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => Complex.ext (by simp [mvpoly_poly_eq_lem_10]) (by simp [mvpoly_poly_eq_lem_10])⟩
    rw [matrix_linear_mem_lem_1558] at k
    obtain rfl : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [mvpoly_poly_eq_lem_10] using congrArg re (congrFun k i)
    exact ⟨u, ⟨(complex_analytic_iff_lem_24 h).1 a, -(ad D.L ℝ y *ᵥ u), funext fun i => by
      simpa [mvpoly_poly_eq_lem_10, mulVec_neg, neg_eq_iff_eq_neg, -mulVec_mulVec] using congrArg im (congrFun k i)⟩, rfl⟩
  have := (Submodule.equivMapOfInjective (matrixLinearDef_1410 D y) inj_eq_lem_448 (matrixLinearDef_666 U ⊓ D.pp y)).finrank_eq
  rw [e, finrank_eq_lem_152 h] at this
  exact (Nat.eq_of_mul_eq_mul_left two_pos (this.trans (finrank_real_of_complex (D.slice U y)))).symm

section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {t : ℂ}
theorem complex_analytic_eq_of_det_lem {A B : ℂ → CoreArithmeticNs1920 n ℂ} (a : AnalyticAt ℂ A t) (b : AnalyticAt ℂ B t) (h : (A t).det ≠ 0) (v : IsPolynomialRingsEqPred490 n ℂ) :
    AnalyticAt ℂ (fun s => ((A s)⁻¹ * B s) *ᵥ v) t := by
  obtain ⟨u, e⟩ := (isUnit_iff_isUnit_det _).2 h.isUnit
  simp only [nonsing_inv_eq_ringInverse]
  exact ((LinearMap.applyₗ v ∘ₗ toLin'.toLinearMap).toContinuousLinearMap.analyticAt _).comp
    (((analyticAt_inverse u).comp_of_eq a e.symm).mul b)
theorem complex_analytic_eq_of_det_lem_6 (P : CoreArithmeticNs1920 n ℂ) (y₀ y b₀ b₁ : IsPolynomialRingsEqPred490 n ℂ) {c : ℂ → IsPolynomialRingsEqPred490 n ℂ} {p : ℂ → CoreArithmeticNs1920 n ℂ}
    (hc : c = fun s => ((1 - ad L ℂ (b₀ + s • b₁))⁻¹ * (1 + ad L ℂ (b₀ + s • b₁))) *ᵥ y)
    (hp : p = fun s => (2 : ℂ)⁻¹ • (I • ad L ℂ (c s) - ad L ℂ (c s) ^ 2)) (h : (1 - ad L ℂ (b₀ + t • b₁)).det ≠ 0)
    (h' : (p t * P + (1 - p t) * (1 - P)).det ≠ 0) :
    AnalyticAt ℂ (fun s => I • ((p s * P + (1 - p s) * (1 - P))⁻¹ *ᵥ p s *ᵥ y₀)) t := by
  have a : ∀ {c : ℂ → IsPolynomialRingsEqPred490 n ℂ}, AnalyticAt ℂ c t → AnalyticAt ℂ (fun s => ad L ℂ (c s)) t := fun h =>
    ((matrixDef_478 L ℂ).toContinuousLinearMap.analyticAt _).comp h
  have a1 := a (c := fun s => b₀ + s • b₁) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have a2 := a (c := c) (hc ▸ complex_analytic_eq_of_det_lem (analyticAt_const.sub a1) (analyticAt_const.add a1) h y)
  have a3 : AnalyticAt ℂ p t := hp ▸ ((a2.const_smul (c := I)).sub (a2.pow 2)).const_smul (c := (2 : ℂ)⁻¹)
  simp only [mulVec_mulVec]
  exact (complex_analytic_eq_of_det_lem ((a3.mul analyticAt_const).add ((analyticAt_const.sub a3).mul analyticAt_const)) a3 h'
    y₀).const_smul (c := I)
end

theorem det_ne_zero_lem_6 (m : b ∈ Lie.core_arithmetic_mem_lem_4 D.L y) : (1 - ad D.L ℂ (mvpoly_poly_eq_lem_10 b)).det ≠ 0 ∧
    ((1 - ad D.L ℂ (mvpoly_poly_eq_lem_10 b))⁻¹ * (1 + ad D.L ℂ (mvpoly_poly_eq_lem_10 b))) *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (Lie.MatrixLinearNs1182 D.L y b) := by
  have u := m.2.det_pos.ne'
  rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, det_mul, det_mul] at u
  have e0 : ad D.L ℂ (mvpoly_poly_eq_lem_10 b) = ofRealHom.mapMatrix (ad D.L ℝ b) := matrix_eq_lem_400 b
  have e1 := congrArg ofRealHom.mapMatrix (mul_nonsing_inv _ (right_ne_zero_of_mul (right_ne_zero_of_mul u)).isUnit)
  rw [map_mul, map_sub, map_one, ← e0] at e1
  refine ⟨det_ne_zero_of_right_inverse e1, ?_⟩
  rw [inv_eq_right_inv e1, e0, ← map_one ofRealHom.mapMatrix, ← map_add, ← map_mul]
  exact (matrix_linear_eq_of_matrix_lem_1158 _ _).symm
theorem complex_analytic_eq_of_diff_on_diff_lem_4 {n : ℕ} {φ : IsPolynomialRingsEqPred490 n ℂ → ℂ} {S} {r : ℂ → IsPolynomialRingsEqPred490 n ℂ} {t : ℝ} (f : DifferentiableOn ℂ φ S) (a : AnalyticAt ℂ r t)
    (v : ∀ᶠ s in 𝓝 (t : ℂ), r s ∈ S) : AnalyticAt ℝ (fun t : ℝ => φ (r t)) t :=
  (((f.comp (s := {s | r s ∈ S ∧ AnalyticAt ℂ r s}) (fun _ h => h.2.differentiableAt.differentiableWithinAt)
    fun _ h => h.1).analyticAt (v.and a.eventually_analyticAt)).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt t)
theorem complex_analytic_mem_lem_114 (ch : N.PolynomialRingsMapsNs) {f} (hf : D.ComplexAnalyticNs154 f) {b₀ b₁ : IsPolynomialRingsEqPred490 D.n ℝ} : ∃ g : ℝ → ℂ, ∀ t, b₀ + t • b₁ ∈ Lie.core_arithmetic_mem_lem_4 D.L y →
    Lie.MatrixLinearNs1182 D.L y (b₀ + t • b₁) ∈ D.X → AnalyticAt ℝ g t ∧ g t = f (Lie.MatrixLinearNs1182 D.L y (b₀ + t • b₁)) := by
  obtain ⟨φ, f1, f2⟩ := hf
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨c, hc⟩ : ∃ c : ℂ → IsPolynomialRingsEqPred490 D.n ℂ, c = fun s =>
    ((1 - ad D.L ℂ (mvpoly_poly_eq_lem_10 b₀ + s • mvpoly_poly_eq_lem_10 b₁))⁻¹ * (1 + ad D.L ℂ (mvpoly_poly_eq_lem_10 b₀ + s • mvpoly_poly_eq_lem_10 b₁))) *ᵥ mvpoly_poly_eq_lem_10 y := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ → CoreArithmeticNs1920 D.n ℂ, p = fun s => (2 : ℂ)⁻¹ • (I • ad D.L ℂ (c s) - ad D.L ℂ (c s) ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ → IsPolynomialRingsEqPred490 D.n ℂ, r = fun s =>
    I • ((p s * D.pm D.y₀ + (1 - p s) * (1 - D.pm D.y₀))⁻¹ *ᵥ p s *ᵥ mvpoly_poly_eq_lem_10 D.y₀) := ⟨_, rfl⟩
  refine ⟨fun t => φ (D.pm D.y₀ *ᵥ r t), fun t m x => ?_⟩
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := ((ch D).1 _ sumDef_200).2 _ x
  obtain ⟨e0, e1⟩ := det_ne_zero_lem_6 m
  rw [show mvpoly_poly_eq_lem_10 (b₀ + t • b₁) = mvpoly_poly_eq_lem_10 b₀ + (t : ℂ) • mvpoly_poly_eq_lem_10 b₁ from funext fun i => by simp [mvpoly_poly_eq_lem_10]] at e0 e1
  generalize Lie.MatrixLinearNs1182 D.L y (b₀ + t • b₁) = z at *
  have e2 : p t = D.pm z := by simp only [hp, hc, e1, PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152]
  have matrix_linear_eq_lem_9940 : D.pm D.y₀ *ᵥ r t = D.co D.y₀ z := by rw [← linear_recurrence_eq_lem_486, hr, PolynomialRingsNs280.co, ← e2]
  have a := complex_analytic_eq_of_det_lem_6 _ (mvpoly_poly_eq_lem_10 D.y₀) _ _ _ hc hp e0 (by rwa [e2])
  rw [← hr] at a
  replace a : AnalyticAt ℂ (fun s => D.pm D.y₀ *ᵥ r s) t :=
    ((D.pm D.y₀).mulVecLin.toContinuousLinearMap.analyticAt _).comp a
  rw [← matrix_linear_eq_lem_9940] at linear_recurrence_eq_lem_320
  exact ⟨complex_analytic_eq_of_diff_on_diff_lem_4 f1 a ((tendsto_nhdsWithin_iff.2 ⟨a.continuousAt.tendsto, .of_forall fun s => by
    rw [Set.mem_setOf, mulVec_mulVec, (complex_analytic_iff_lem_64 sumDef_200).1]⟩).eventually_mem (linear_recurrence_eq_lem_320 _ self_mem_nhdsWithin)), by rw [f2 _ x, ← matrix_linear_eq_lem_9940]⟩

theorem complex_analytic_eq_lem_476 (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) : F.MatrixLinearNs992 := by
  intro D U y h
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320, -, -, -, -, linear_recurrence_eq_lem_500⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h.1)
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := co D y h.1
  replace linear_recurrence_eq_lem_500 := fun b a => (linear_recurrence_eq_lem_500 b a).2.2 _ (matrix_linear_iff_lem_510 h.2.1) (matrix_linear_mem_of_submodule_lem_232 h.2.2)
  have d : ∀ N v, D.MatrixLinearNs80 U N v → D.SchemesCurvesNs30 U N := fun N v p => ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  refine ⟨(complex_analytic_exists_lem_92 h).imp fun N p => p.elim (d N), fun N => ⟨fun p => ?_, fun p => p.elim (d N)⟩,
    (complex_analytic_exists_of_submodule_lem _ (complex_analytic_eq_zero_lem_56 h) y).imp fun a p => ⟨p.1, matrix_linear_iff_lem_1038.2 fun x m => complex_analytic_eq_zero_lem_56 h _ ?_ fun z c => ?_⟩, matrix_linear_mem_lem_254 h, matrix_linear_eq_lem_13516 h.1,
    fun x a => ?_, finrank_eq_lem_104 h, fun f f' a a' e => by_contra fun k => ?_, fun N v p x => complex_analytic_iff_lem artinGaloisDef_260 h p⟩
  · choose v core_arithmetic_eq_lem_15176 using fun i => p.2 (Pi.single i 1)
    exact ⟨_, complex_analytic_prop_lem_120 p.1 v (by simpa only [complex_analytic_eq_zero_lem_32] using core_arithmetic_eq_lem_15176)⟩
  · rw [mulVec_sub, matrix_eq_lem_1910]
    exact sub_mem (neg_mem (matrix_linear_mem_of_submodule_lem_232 h.2.2 x m)) (matrix_linear_iff_lem_510 h.2.1 x m a p.1)
  · exact (matrix_eq_lem_1636 _ _ _).trans (neg_eq_zero.2 (p.2 _ (matrix_linear_iff_lem_510 h.2.1 x m z c)))
  · obtain ⟨b, mvpoly_poly_eq_lem_1986, rfl⟩ := linear_recurrence_eq_lem_486.surjOn (c1.ge a)
    rw [(matrix_linear_eq_lem_12938 b mvpoly_poly_eq_lem_1986).1]
    exact ⟨fun m => ⟨(complex_analytic_iff_lem_24 h).2 ((linear_recurrence_eq_lem_500 b mvpoly_poly_eq_lem_1986).1 m.2), _, matrix_linear_exists_lem_264 h.1 (c2.le mvpoly_poly_eq_lem_1986.1)⟩, fun m => ⟨a, (linear_recurrence_eq_lem_500 b mvpoly_poly_eq_lem_1986).2 ((complex_analytic_iff_lem_24 h).1 m.1)⟩⟩
  push Not at k
  obtain ⟨⟨x, x1, core_arithmetic_le_lem_5742⟩, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := k
  obtain ⟨u, u1, rfl⟩ := linear_recurrence_eq_lem_486.surjOn (c1.ge x1.1)
  obtain ⟨v, v1, rfl⟩ := linear_recurrence_eq_lem_486.surjOn (c1.ge matrix_linear_mem_lem_1776.1)
  obtain ⟨g, g1⟩ := complex_analytic_mem_lem_114 (y := y) (b₀ := u) (b₁ := v - u) ch a
  obtain ⟨g', g2⟩ := complex_analytic_mem_lem_114 (y := y) (b₀ := u) (b₁ := v - u) ch a'
  have m := fun t (i : t ∈ Set.Icc (0 : ℝ) 1) => linear_recurrence_eq_lem_320.add_smul_sub_mem u1 v1 i
  replace g1 := fun t i => g1 t (m t i) (c1.le (linear_recurrence_eq_lem_486.mapsTo (m t i)))
  replace g2 := fun t i => g2 t (m t i) (c1.le (linear_recurrence_eq_lem_486.mapsTo (m t i)))
  refine (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun t i => (g1 t i).1) (fun t i => (g2 t i).1) (fun t i => ?_)
    isPreconnected_Icc).elim (fun k => core_arithmetic_le_lem_5742 ?_) fun k => matrix_linear_ne_zero_lem_38 ?_
  · rw [(g1 t i).2, (g2 t i).2]
    exact e _ ⟨c1.le (linear_recurrence_eq_lem_486.mapsTo (m t i)), (linear_recurrence_eq_lem_500 _ (m t i)).2 (add_mem ((linear_recurrence_eq_lem_500 u u1).1 x1.2)
      ((matrixLinearDef_666 U).smul_mem t (sub_mem ((linear_recurrence_eq_lem_500 v v1).1 matrix_linear_mem_lem_1776.2) ((linear_recurrence_eq_lem_500 u u1).1 x1.2))))⟩
  · simpa using (g1 0 (by simp)).2.symm.trans (k 0 (by simp))
  · simpa using (g2 1 (by simp)).2.symm.trans (k 1 (by simp))

end PureShimura.L

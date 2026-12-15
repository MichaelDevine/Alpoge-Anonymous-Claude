import Proofs.MatrixLinear.CoreArithmeticNs2332Small
import Proofs.ComplexAnalytic.RMatrixEq710

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open W (CoreArithmeticNs4008 IsPolynomialRingsNeZeroPred SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 IsDiffAbsExistsPred IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open Z.PolynomialRingsNs1000 (det_eq_lem_310)

variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {γ : matrixLinearDef_768 D.n} {γ' : matrixLinearDef_768 H.n}
theorem artin_galois_le_lem_3720 {a b : ℕ} {φ : Matrix (Fin a) (Fin b) ℚ} (r : φ.rank = b) : ∃ ψ : Matrix (Fin b) (Fin a) ℚ, ψ * φ = 1 := by
  obtain ⟨s, e⟩ := φ.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := φ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = b from r] at this
    omega))
  exact ⟨LinearMap.toMatrix' s, mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e v)⟩
theorem core_arithmetic_eq_lem_20068 (D : PolynomialRingsNs280) : submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) = matrix_linear_mem_lem_2370 D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrixLinearDef_906 {n : ℕ} (γ : matrixLinearDef_768 n) : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) = artinGaloisDef_1108 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_eq_lem_1990 (γ : matrixLinearDef_768 D.n) : IsAbsPropPred2 D γ = (artinGaloisDef_1108 ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem linear_recurrence_mem_lem_40 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : γ ∈ (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 hy).core_arithmetic_eq_of_matrix_lem_476 M :=
  let p := ((card_abs_eq_lem_4 D M).1 γ).1 g
  Subgroup.subset_closure ⟨⟨p.1.1, (matrix_linear_iff_lem_1008 hy).symm ▸ p.1.2⟩, p.2⟩
theorem linear_recurrence_prop_lem_82 (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ∀ x, ad D.L ℝ z *ᵥ matrix_linear_prop_of_prime_lem_26 (φ *ᵥ x) = 0)
    (m : ∀ y ∈ H.X, submoduleMatrixMatrixDef_2 φ *ᵥ y + z ∈ D.X) (k : φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q • matrix_linear_mem_lem_2370 H.L ℚ) : MatrixLinearNs2500 H D (submoduleMatrixMatrixDef_2 φ) z q where
  hom x := by
    induction (matrix_linear_mem_lem_2534 : x ∈ _) using Submodule.span_induction with
    | mem x b =>
      obtain ⟨x, -, rfl⟩ := b
      rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, ← a, matrix_eq_lem_2850]
    | zero => simp [sum_eq_zero_lem_176]
    | add x z _ _ a b => rw [mulVec_add, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, matrix_eq_lem_650 a b]
    | smul c x _ a => rw [mulVec_smul, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, matrix_eq_lem_384 c a]
  submoduleDef_248 := Matrix.ext fun i j => by simpa [matrix_linear_prop_of_prime_lem_26, submoduleMatrixMatrixDef_2, mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (c (Pi.single j 1)) i
  mem := m
  inj := let ⟨ψ, e⟩ := artin_galois_le_lem_3720 r
    Function.LeftInverse.injective (g := (submoduleMatrixMatrixDef_2 ψ).mulVec) fun v => by rw [mulVec_mulVec, ← matrix_eq_lem_2850, e, matrix_eq_lem_870, one_mulVec]
  matrix_linear_mem_lem_2370 := by
    rw [← core_arithmetic_eq_lem_20068, ← core_arithmetic_eq_lem_20068, show (submoduleMatrixMatrixDef_2 φ)ᵀ = submoduleMatrixMatrixDef_2 φᵀ from rfl, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, k]
    exact Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem tensor_liouville_eq_lem_842 (s : MatrixStruct80 D l H φ z) (k : φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q • matrix_linear_mem_lem_2370 H.L ℚ) : MatrixLinearNs2500 H D (submoduleMatrixMatrixDef_2 φ) z q :=
  linear_recurrence_prop_lem_82 s.hom.2.1 (fun x => (s.hom.2.2 x).1) (fun x => (s.hom.2.2 x).2) (fun y m => (s.IsAbsExistsPred156.subset ⟨y, m, rfl⟩).1) k
theorem linear_recurrence_lt_lem_2 (s : MatrixStruct80 D l H φ z) (k : φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q • matrix_linear_mem_lem_2370 H.L ℚ) : 0 < q := by
  obtain ⟨q', p, k'⟩ := s.matrix_linear_mem_lem_2370
  have : NeZero H.n := ⟨(MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 s.hom.1).ne'⟩
  rwa [smul_left_injective ℚ (fun e => det_ne_zero_lem_14 (R := ℚ) H.mem (by rw [e, det_zero])) (k.symm.trans k')]
theorem ideal_prime_eq_zero_lem (sum_eq_lem_2258 : IsCoprimeMemPred4) (s : IsPolynomialRingsNeZeroPred H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3)
    (e : matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ') (p : ∀ y ∈ H.X, arithmeticAction γ' y ∈ H.X) : artinGaloisDef_1108 ℝ γ' ∈ CoreArithmeticNs4008 H := by
  obtain ⟨ψ, i⟩ := artin_galois_le_lem_3720 r
  have c : ∀ A B : CoreArithmeticNs1920 H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  obtain ⟨B, hB⟩ := primeCardDef m
  refine matrixLinearDef_906 γ' ▸ sum_eq_lem_2258 H (matrixMatrixDef_106 γ') 1 s ⟨MatrixLinearNs2072.tensor_liouville_prop_lem_2.2 (.of_mul_eq_one _ (matrix_linear_eq_lem_8980 γ').1), rfl, fun x => c _ _ ?_, fun y k => (congrArg (· *ᵥ y)
    (matrixLinearDef_906 γ')).symm ▸ p y k⟩ (by decide) ?_
  · rw [← linear_recurrence_eq_lem_226 e (a x).symm, ← linear_recurrence_eq_lem_226 (a _).symm e, ← matrix_linear_eq_zero_lem_964 e]
    exact congrArg (· * φ) (matrix_linear_eq_lem_11240 (((card_abs_eq_lem_4 D 3).1 γ).1 m).1 _)
  · refine ⟨B.charpoly, B.charpoly_monic, c _ _ ?_⟩
    have k : ∀ P : Polynomial ℤ, Polynomial.aeval (B.map (Int.castRingHom ℚ)) P * φ =
        φ * Polynomial.aeval ((((1 : ℕ) : ℚ) / 3) • (matrixMatrixDef_106 γ' - 1)) P := fun P => by
      induction P using Polynomial.induction_on with
      | C a => rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, matrix_linear_eq_lem_12524, Matrix.mul_smul]
      | add _ _ u v => rw [map_add, map_add, matrix_eq_lem_650 u v]
      | monomial _ _ u =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X]
        refine linear_recurrence_eq_lem_226 u ((congrArg (· * φ) (Matrix.ext fun i j => ?_)).trans (matrix_eq_lem_384 _ (matrix_eq_lem_2072 e matrix_linear_eq_lem_12524)))
        simp [matrixMatrixDef_106, hB, one_apply, -zsmul_eq_mul]
    refine (k _).symm.trans ?_
    rw [show B.map _ = (Int.castRingHom ℚ).mapMatrix.toIntAlgHom B from rfl, Polynomial.aeval_algHom_apply, aeval_self_charpoly]
    simp
theorem polynomial_rings_exists_lem_56 (s : MatrixStruct80 D l H φ z) (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ') (f : matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ) {y : IsPolynomialRingsEqPred490 H.n ℝ} (hy : y ∈ H.X) :
    (artinGaloisDef_1108 ℝ γ * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * artinGaloisDef_1108 ℝ γ' ∧ artinGaloisDef_1108 ℝ γ *ᵥ z = z) ∧ arithmeticAction γ' y ∈ H.X := by
  obtain ⟨q, -, k⟩ := s.matrix_linear_mem_lem_2370
  have h := tensor_liouville_eq_lem_842 s k
  have a := (((card_abs_eq_lem_4 D 3).1 γ).1 m).1
  have e' : artinGaloisDef_1108 ℝ γ * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * artinGaloisDef_1108 ℝ γ' := by rw [← matrixLinearDef_906, ← matrixLinearDef_906, ← matrix_eq_lem_2850, e, matrix_eq_lem_2850]
  have f' : submoduleMatrixMatrixDef_2 l * artinGaloisDef_1108 ℝ γ = artinGaloisDef_1108 ℝ γ * submoduleMatrixMatrixDef_2 l := by rw [← matrixLinearDef_906, ← matrix_eq_lem_2850, ← f, matrix_eq_lem_2850]
  obtain ⟨x, hx, t⟩ := s.IsAbsExistsPred156.superset (show artinGaloisDef_1108 ℝ γ *ᵥ (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) from ⟨(det_eq_lem_310 a).2 _ (h.mem y hy),
    (matrix_linear_eq_zero_lem_964 f' _).trans (congrArg _ (s.IsAbsExistsPred156.subset ⟨y, hy, rfl⟩).2)⟩)
  replace t : submoduleMatrixMatrixDef_2 φ *ᵥ (x - artinGaloisDef_1108 ℝ γ' *ᵥ y) = artinGaloisDef_1108 ℝ γ *ᵥ z - z := by
    rw [mulVec_sub, ← matrix_linear_eq_zero_lem_964 e', sub_eq_sub_iff_add_eq_add, ← mulVec_add, add_comm z]; exact t
  have u : x - artinGaloisDef_1108 ℝ γ' *ᵥ y = 0 := matrix_linear_eq_zero_lem_210 H.mem (IsMatrixLinearLePred76 fun v => h.inj (by
    rw [← matrix_linear_eq_zero_lem_964 (h.hom _), t, matrix_linear_eq_lem_7996, sub_mulVec, mulVec_mulVec v (ad _ _ z), h.submoduleDef_248, ← one_mulVec v, ← (matrix_linear_eq_lem_8980 γ').1, ← mulVec_mulVec,
      ← matrix_linear_eq_zero_lem_964 e', matrix_linear_eq_zero_lem_964 (matrix_linear_eq_lem_11240 a z).symm, mulVec_mulVec _ (ad _ _ z), h.submoduleDef_248]
    simp))
  rw [u, mulVec_zero] at t
  exact ⟨⟨e', sub_eq_zero.1 t.symm⟩, (sub_eq_zero.1 u ▸ hx :)⟩
theorem up (k : ArtinGaloisStruct496) (s : MatrixStruct80 D l H φ z) (i : D.MatrixLinearNs62 D l) (matrix_linear_eq_lem_6526 : l * l = 1) {f : IsPolynomialRingsEqPred490 H.n ℝ → ℂ} (a : H.ComplexAnalyticNs154 f) :
    ∃ F, D.ComplexAnalyticNs154 F ∧ ∀ y ∈ H.X, f y = F (coreArithmeticDef_224 φ y + z) := by
  obtain ⟨q, -, t⟩ := s.matrix_linear_mem_lem_2370
  have h := tensor_liouville_eq_lem_842 s t
  obtain ⟨ψ, e⟩ := artin_galois_le_lem_3720 s.hom.2.1
  obtain ⟨F, p, r⟩ := a
  have sumDef_200 := s.IsAbsExistsPred156.subset ⟨_, mvpoly_poly_coeff_le_lem_62, rfl⟩
  have I : Is D.L D.L (submoduleMatrixMatrixDef_2 l) (submoduleMatrixMatrixDef_2 l) := ⟨by rw [← matrix_eq_lem_2850, matrix_linear_eq_lem_6526, matrix_eq_lem_870], submodule_abs_mem_lem_16 i.2.2⟩
  have c : ∀ x, D.co (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) (submoduleMatrixMatrixDef_2 l *ᵥ x) = (submoduleMatrixMatrixDef_2 l).map ofReal *ᵥ D.co (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) x := fun x =>
    (congrArg (D.co · _) sumDef_200.2).symm.trans (I.co _ x)
  have b : ∀ y ∈ H.X, (submoduleMatrixMatrixDef_2 ψ).map ofReal *ᵥ D.co (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) = H.co H.y₀ y := fun y m => by
    rw [h.co mvpoly_poly_coeff_le_lem_62 m, mulVec_mulVec, ← matrix_eq_lem_2202, ← matrix_eq_lem_2850, e, matrix_eq_lem_870]; simp
  let T := ((submoduleMatrixMatrixDef_2 ψ).map ofReal).mulVecLin ∘ₗ ((2 : ℂ)⁻¹ • (LinearMap.id + ((submoduleMatrixMatrixDef_2 l).map ofReal).mulVecLin))
  refine ⟨_, ((k D _ sumDef_200.1).1 _).2 ⟨F ∘ T, p.comp (LinearMap.toContinuousLinearMap T).differentiableOn ?_, fun _ _ => rfl⟩,
    fun y m => (r y m).trans (congrArg F ((b y m).symm.trans (congrArg _ ?_)))⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, o⟩ := R.convex_eq_lem_2 sumDef_200.1 ⟨x, hx, rfl⟩ ⟨_, i.2.2.2 x hx, c x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    replace o : D.co (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) w = (2 : ℂ)⁻¹ • (D.co (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) x + (submoduleMatrixMatrixDef_2 l).map ofReal *ᵥ D.co (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) x) :=
      o.trans (funext fun i => by simp [mul_add]; rfl)
    obtain ⟨y, m, rfl⟩ := s.IsAbsExistsPred156.superset ⟨hw, R.complex_analytic_eq_lem_920 sumDef_200.1 (i.2.2.2 w hw) hw ((c w).trans ((by
      rw [o, mulVec_smul, mulVec_add, mulVec_mulVec, I.mvpoly_poly_eq_lem_1066, one_mulVec, add_comm] : _ = D.co (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) w)))⟩
    exact ⟨y, m, (b y m).symm.trans (congrArg _ o)⟩
  · have := c (submoduleMatrixMatrixDef_2 φ *ᵥ y + z)
    rw [show submoduleMatrixMatrixDef_2 l *ᵥ (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) = submoduleMatrixMatrixDef_2 φ *ᵥ y + z from (s.IsAbsExistsPred156.subset ⟨y, m, rfl⟩).2] at this
    change _ = (2 : ℂ)⁻¹ • (D.co (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) + _ *ᵥ D.co (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) (submoduleMatrixMatrixDef_2 φ *ᵥ y + z))
    rw [← this]; module
theorem matrix_linear_mem_of_tendsto_lem_2 (cn : IsDiffAbsExistsPred) (k : ArtinGaloisStruct496) (sum_eq_lem_2258 : IsCoprimeMemPred4) : IsNormIffPred2 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z deriv_norm_integral_le_lem_2 _ i matrix_linear_eq_lem_6526 s t => ?_⟩
  have h := tensor_liouville_eq_lem_842 s t
  have q0 := Rat.num_pos.2 (linear_recurrence_lt_lem_2 s t)
  have matrixLinearDef_184 : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := IsSuppProdMemPred h cn k
  refine ⟨fun f => ⟨up k s i matrix_linear_eq_lem_6526, fun ⟨F, a, b⟩ => (h.artin_galois_prop_lem_1672 k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 H) u1 _, CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 (pow_mem (S := CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 H) core_arithmetic_eq_lem_20322 _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (matrixMatrixDef_4 H y), ← h.IsCoreArithmeticEqPred2272.matrixMatrixDef_4 cn rfl matrixLinearDef_184 m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (wittMvpolyPolyDef_84 y m).2.1]
    rfl
  have a := det_eq_lem_310 (((card_abs_eq_lem_4 D 3).1 γ).1 g).1
  have b := polynomial_rings_exists_lem_56 s g e f m
  have c := (wittMvpolyPolyDef_84 y m).2.2 _ (arithmeticAction γ' y) (Z.PolynomialRingsNs1000.det_eq_lem_268 a.1) (complexAnalyticDef_112 b.1 y ▸ Z.PolynomialRingsNs1000.combinatorics_graph_eq_lem_684 a (h.mem y m))
  have d := matrix_linear_eventually_lem_106 (D := CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)) h.IsCoreArithmeticEqPred2272 cn rfl matrixLinearDef_184 (linear_recurrence_mem_lem_40 _ g)
    (ideal_prime_eq_zero_lem sum_eq_lem_2258 s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (polynomial_rings_exists_lem_56 s g e f m).2) b.1 deriv_norm_integral_le_lem_2 m
  rw [matrix_eq_lem_1990, matrix_eq_lem_1990, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332

import Proofs.CoreArithmetic.CoreArithmeticNs2228MatrixMatrix4
import Proofs.ArtinGalois.TensorRestrictsArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs2628MatrixAbsLe
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.WittSubspace.TWittSubspace234
import Proofs.SchemesCurves.TMatrixDetSum
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixMatrixExists
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights.P.CombinatoricsGraphNs624
open Matrix PolynomialRingsNs410 CoreArithmeticNs1168.K CoreArithmeticNs3620 TorsionPoints.P.CoreArithmeticNs2228
open TorsionPoints (IsAbsPropPred2 matrix_eq_lem_372 matrix_eq_lem_586)
open MatrixLinearNs2372 (artinGaloisDef_1040 absDef_314 matrixDef_792 matrixMatrixDef_250)
open ArtinGaloisNs790 (AlgebraicNumbers)
variable {h : ℕ} {W : MatrixLinearNs2372.ArtinGaloisNs1088 h}

theorem artin_galois_mem_lem_416 {e : AlgebraicNumbers →+* ℂ} {ε θ c} (finrankDef_12 : MatrixLinearNs1644 e W c ε θ) {a b : PolynomialRingsStruct384 (Fin h)} (q : polynomialRingsDef_1212 4 ε θ a = polynomialRingsDef_1212 4 ε θ b) :
    a - b ∈ MatrixLinearNs2444 (Fin h) := by
  have v : ∀ a, CoreArithmeticNs1168.K.suppCoeffDef 4 W (linear_recurrence_eq_of_computable_lem a) = c • (e ∘ polynomialRingsDef_1212 4 ε θ a) := fun a => by
    rw [← SchemesCurvesNs286.T.SchemesCurvesNs448.witt_subspace_eq_lem_2528]
    funext i
    simp only [polynomialRingsDef_1212, finrankDef_12.mvpolyPolyDef_720, ← finrankDef_12.ex, map_mul, Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  obtain ⟨l, hl⟩ := SchemesCurvesNs286.T.SchemesCurvesNs448.inj finrankDef_12.sg (a := linear_recurrence_eq_of_computable_lem a) (a' := linear_recurrence_eq_of_computable_lem b) (c := 1) (by rw [one_smul, v, v, q])
  refine CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, ?_⟩
  rw [← add_sub_cancel_left (linear_recurrence_eq_of_computable_lem b) (polynomial_rings_ne_zero_of_matrix_abs_lem l), ← hl]
  ext <;> simp [linear_recurrence_eq_of_computable_lem]

theorem artin_galois_mem_lem_972 {N N' : ℕ} (d : N ∣ N') {a : PolynomialRingsStruct384 (Fin h)} (ha : N • a ∈ MatrixLinearNs2444 (Fin h)) : N' • a ∈ MatrixLinearNs2444 (Fin h) := by
  obtain ⟨m, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha m

theorem matrix_linear_mem_lem_1994 {e : AlgebraicNumbers →+* ℂ} {ε θ c} (finrankDef_12 : MatrixLinearNs1644 e W c ε θ) (k : IntermediateField ℚ AlgebraicNumbers)
    (H : ∀ (s : AlgebraicNumbers ≃ₐ[k] AlgebraicNumbers) (N : ℕ), N ≠ 0 → ∃ U, SchemesCurvesNs286.IsCoreArithmeticPropPred12 ε θ s (32 * N) U ∧
      ∀ a, N • a ∈ MatrixLinearNs2444 (Fin h) → s ∘ polynomialRingsDef_1212 4 ε θ a = polynomialRingsDef_1212 4 ε θ (U a)) : TorsionPoints.Over (k.map e.toRatAlgHom) W := by
  refine ⟨finrankDef_12.sg, fun σ hσ => ?_⟩
  choose! U hU using H (TorsionPoints.P.TensorRestricts.g e (k := k.map e.toRatAlgHom) (fun x => ⟨x, x.2, rfl⟩)
    ⟨σ, (mem_fixingSubgroup_iff (RingAut ℂ)).2 hσ⟩)
  have d : ∀ N : ℕ, N ∣ 32 * N := fun N => dvd_mul_left N 32
  obtain ⟨u, mk, -⟩ := core_arithmetic_eq_lem_14220 finrankDef_12 (σ := σ) (fun x => TorsionPoints.P.TensorRestricts.artin_galois_eq_lem_1668 e σ x) U
    (fun N n => ⟨(hU N n).1.1, fun a ha => ⟨((hU N n).1.2 a (artin_galois_mem_lem_972 (d N) ha)).1,
      fun b hb => ((hU N n).1.2 a (artin_galois_mem_lem_972 (d N) ha)).2 b (artin_galois_mem_lem_972 (d N) hb)⟩⟩)
    fun N N' n' mvpoly_poly_det_exists_lem_2 a ha => artin_galois_mem_lem_416 finrankDef_12 (((hU N (ne_zero_of_dvd_ne_zero n' mvpoly_poly_det_exists_lem_2)).2 a ha).symm.trans ((hU N' n').2 a (artin_galois_mem_lem_972 mvpoly_poly_det_exists_lem_2 ha)))
  refine ⟨W, u, 1, mk, ?_⟩
  have o : MatrixLinearNs2372.combinatoricsGraphDef_32 (1 : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint h).1 = 1 := by
    ext i l
    simp [MatrixLinearNs2372.combinatoricsGraphDef_32, one_apply]
  rw [(MatrixLinearNs2372.abelian_heights_eq_lem_1568 h).1, o]
  exact ((MatrixLinearNs2372.abelian_heights_eq_lem_1568 h).2.2.1 W).1

def sumDef (y : artinGaloisDef_1040 h → ℝ) : V (Fin h) := (-(y ∘ .inr), y ∘ .inl)
theorem artin_galois_exists_lem_750 (a : V (Fin h)) : ∃ y, sumDef y = a := ⟨Sum.elim a.2 (-a.1), by ext <;> simp [sumDef]⟩
theorem artin_galois_eq_lem_7184 (W : MatrixLinearNs2372.ArtinGaloisNs1088 h) (y : artinGaloisDef_1040 h → ℝ) : convex_measure_exists_lem_240 W (sumDef y) = matrixDef_792 W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [convex_measure_exists_lem_240, sumDef, matrixDef_792, CoreArithmeticNs1168.K.artinGaloisDef_132, mulVec, dotProduct, one_apply, add_comm]
theorem inj_mem_lem_4 (x y : artinGaloisDef_1040 h → ℝ) : sym (sumDef x) (sumDef y) = x ⬝ᵥ IsAbsPropPred2 ℝ (-J (Fin h) ℤ) *ᵥ y := by
  simp [sym, sumDef, J, dotProduct, mulVec, one_apply, add_comm]
theorem artin_galois_eq_of_inj_lem_10 (s : W ∈ absDef_314 h) : Function.Injective fun x : artinGaloisDef_1040 h → ℝ => matrixDef_792 W *ᵥ fun i => (x i : ℂ) := fun x y e => by
  have := SchemesCurvesNs286.T.schemes_curves_eq_lem_946 s ((artin_galois_eq_lem_7184 W x).trans (e.trans (artin_galois_eq_lem_7184 W y).symm))
  ext (i | i)
  exacts [congrFun (congrArg Prod.snd this) i, neg_injective (congrFun (congrArg Prod.fst this) i)]
theorem matrix_eq_lem_978 : matrixDef_792 W * (fromRows 1 0 : Matrix (artinGaloisDef_1040 h) (Fin h) ℝ).map Complex.ofReal = 1 := by
  ext i l
  simp [matrixDef_792, mul_apply, one_apply, apply_ite Complex.ofReal]

def artinGaloisDef_58 (b : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ) : PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h) := co.toLinearMap ∘ₗ (IsAbsPropPred2 ℚ b).mulVecLin ∘ₗ co.symm.toLinearMap
theorem artin_galois_eq_lem_9192 (b : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ) (y : artinGaloisDef_1040 h → ℚ) : artinGaloisDef_58 b (co y) = co (IsAbsPropPred2 ℚ b *ᵥ y) := by simp [artinGaloisDef_58]
def artinGaloisDef_684 : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ →+ (PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)) := .mk' artinGaloisDef_58 fun a b => LinearMap.ext fun v => by
  obtain ⟨y, rfl⟩ := co.surjective v
  rw [LinearMap.add_apply, artin_galois_eq_lem_9192, artin_galois_eq_lem_9192, artin_galois_eq_lem_9192, matrix_eq_lem_586, add_mulVec, map_add]
theorem artin_galois_mem_lem_1376 (b : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ) : ∀ l ∈ MatrixLinearNs2444 (Fin h), artinGaloisDef_58 b l ∈ MatrixLinearNs2444 (Fin h) := fun l m => by
  obtain ⟨y, rfl⟩ := co.surjective l
  obtain ⟨z, rfl⟩ := abs_lt_lem_346.1 m
  rw [artin_galois_eq_lem_9192]
  exact abs_lt_lem_346.2 ⟨b *ᵥ z, by ext i; simp [mulVec, dotProduct]⟩
theorem artin_galois_exists_lem_740 (y : PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)) (hy : ∀ l ∈ MatrixLinearNs2444 (Fin h), y l ∈ MatrixLinearNs2444 (Fin h)) : ∃ a, artinGaloisDef_58 a = y := by
  choose m hm using fun k : artinGaloisDef_1040 h => abs_lt_lem_346.1 (show co (co.symm (y (co (Pi.single k 1)))) ∈ _ by
    rw [co.apply_symm_apply]
    exact hy _ (abs_lt_lem_346.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
  refine ⟨(of m)ᵀ, LinearMap.ext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := co.surjective v
  have : IsAbsPropPred2 ℚ (of m)ᵀ = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ y ∘ₗ co.toLinearMap) := by
    ext i k
    simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
  rw [artin_galois_eq_lem_9192, this, LinearMap.toMatrix'_mulVec]
  exact co.apply_symm_apply _
theorem matrix_linear_mem_lem_14 (s : W ∈ absDef_314 h) {a : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ} (l : IsMatrixMatrixExistsPred6 W W (artinGaloisDef_58 a)) : IsAbsPropPred2 ℝ a * -MatrixLinearNs2372.artinGaloisDef_132 W = -MatrixLinearNs2372.artinGaloisDef_132 W * IsAbsPropPred2 ℝ a := by
  obtain ⟨N, hN⟩ := l
  exact matrix_linear_prop_of_mvpoly_poly_lem_16 s (core_arithmetic_eq_lem_22880 s) (artin_galois_eq_of_inj_lem_10 s) (N := N) (D := 1) fun x => by rw [one_smul, ← core_arithmetic_eq_lem_3100, ← core_arithmetic_eq_lem_3100, ← artin_galois_eq_lem_9192, hN]

theorem artin_galois_eq_lem_6228 (s : W ∈ absDef_314 h) {b : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ} (c : IsAbsPropPred2 ℝ b * -MatrixLinearNs2372.artinGaloisDef_132 W = -MatrixLinearNs2372.artinGaloisDef_132 W * IsAbsPropPred2 ℝ b) :
    (IsAbsPropPred2 ℝ b)ᵀ * matrixMatrixDef_250 W * IsAbsPropPred2 ℝ b = matrixMatrixDef_250 W * IsAbsPropPred2 ℝ (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)) := by
  have o : -J (Fin h) ℤ * J (Fin h) ℤ = 1 := by rw [Matrix.neg_mul, J_squared, neg_neg]
  rw [← TorsionPoints.P.CoreArithmeticNs2628.matrix_linear_eq_lem_3952 s, Matrix.mul_assoc (-MatrixLinearNs2372.artinGaloisDef_132 W)ᵀ, ← matrix_eq_lem_372, ← Matrix.mul_assoc (-J (Fin h) ℤ), o, Matrix.one_mul,
    matrix_eq_lem_372, matrix_eq_lem_372, ← Matrix.mul_assoc (IsAbsPropPred2 ℝ b)ᵀ, ← transpose_mul, ← c, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl

theorem ExpStruct28 (s : W ∈ absDef_314 h) {b : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ} {N : MatrixLinearNs2372.ArtinGaloisNs1088 h} {C : ℝ} (c : IsAbsPropPred2 ℝ b * -MatrixLinearNs2372.artinGaloisDef_132 W = -MatrixLinearNs2372.artinGaloisDef_132 W * IsAbsPropPred2 ℝ b)
    (hN : ∀ x : artinGaloisDef_1040 h → ℝ, (matrixDef_792 W *ᵥ fun i => ((IsAbsPropPred2 ℝ b *ᵥ x) i : ℂ)) = N *ᵥ matrixDef_792 W *ᵥ fun i => (x i : ℂ))
    (hq : ∀ x, (IsAbsPropPred2 ℝ b *ᵥ x) ⬝ᵥ matrixMatrixDef_250 W *ᵥ (IsAbsPropPred2 ℝ b *ᵥ x) ≤ C * (x ⬝ᵥ matrixMatrixDef_250 W *ᵥ x)) :
    (∀ a, convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem (artinGaloisDef_58 b a)) = N *ᵥ convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem a)) ∧ ∀ a a' v v', convex_measure_exists_lem_240 W a' = Complex.I • convex_measure_exists_lem_240 W a →
      convex_measure_exists_lem_240 W v = N *ᵥ convex_measure_exists_lem_240 W a → convex_measure_exists_lem_240 W v' = N *ᵥ convex_measure_exists_lem_240 W a' → sym v' v ≤ C * sym a' a := by
  refine ⟨fun a => ?_, fun a a' v v' e1 e2 matrix_linear_eq_lem_9940 => ?_⟩
  · obtain ⟨y, rfl⟩ := co.surjective a
    rw [artin_galois_eq_lem_9192, core_arithmetic_eq_lem_3100, core_arithmetic_eq_lem_3100]
    have := hN fun i => (y i : ℝ)
    simp only [Complex.ofReal_ratCast] at this
    rw [← this]
    congr 1
    ext i
    simp [mulVec, dotProduct]
  obtain ⟨x, rfl⟩ := artin_galois_exists_lem_750 a
  obtain ⟨x', rfl⟩ := artin_galois_exists_lem_750 a'
  obtain ⟨w, rfl⟩ := artin_galois_exists_lem_750 v
  obtain ⟨w', rfl⟩ := artin_galois_exists_lem_750 v'
  rw [artin_galois_eq_lem_7184, artin_galois_eq_lem_7184] at e1 e2 matrix_linear_eq_lem_9940
  obtain rfl : x' = (-MatrixLinearNs2372.artinGaloisDef_132 W) *ᵥ x := artin_galois_eq_of_inj_lem_10 s (e1.trans (by
    rw [← smul_mulVec, ← core_arithmetic_eq_lem_22880 s, ← mulVec_mulVec]
    refine congrArg (matrixDef_792 W *ᵥ ·) (funext fun i => ?_)
    generalize -MatrixLinearNs2372.artinGaloisDef_132 W = j
    simp [mulVec, dotProduct]))
  obtain rfl : w = IsAbsPropPred2 ℝ b *ᵥ x := artin_galois_eq_of_inj_lem_10 s (e2.trans (hN x).symm)
  obtain rfl : w' = IsAbsPropPred2 ℝ b *ᵥ (-MatrixLinearNs2372.artinGaloisDef_132 W) *ᵥ x := artin_galois_eq_of_inj_lem_10 s (matrix_linear_eq_lem_9940.trans (hN _).symm)
  have q : ∀ z, sym (sumDef ((-MatrixLinearNs2372.artinGaloisDef_132 W) *ᵥ z)) (sumDef z) = z ⬝ᵥ matrixMatrixDef_250 W *ᵥ z := fun z => by
    rw [inj_mem_lem_4, ← TorsionPoints.P.CoreArithmeticNs2628.matrix_linear_eq_lem_3952 s, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
  rw [mulVec_mulVec, c, ← mulVec_mulVec, q, q]
  exact hq x

end CanonicalHeights.P.CombinatoricsGraphNs624

import Proofs.MatrixLinear.MatrixLinearNs1048SumEq1622

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.E.MatrixLinearNs1048
open Matrix Module PureShimura.L PureShimura.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {ε : CoreArithmeticNs1920 n F}
  {P : Matrix (Fin n) (Fin m) F}

abbrev matrixLinearDef_1582 (F : Type) [Field F] : 𝓞 F →+* F := algebraMap (𝓞 F) F
abbrev matrixMatrixDef_106 (A : Matrix (Fin m) (Fin k) ℤ) : Matrix (Fin m) (Fin k) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem matrix_sum_eq_lem_132 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem sum_eq_lem_322 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : IsPolynomialRingsEqPred490 n R) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext fun i => f.map_mulVec A x i
theorem matrix_eq_lem_758 (A : Matrix (Fin m) (Fin k) ℤ) : mvpolyPolyMvpolyDef_106 F (matrixMatrixDef_106 A) = A.map (Int.cast : ℤ → F) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_linear_eq_lem_12772 (c : ℚ) (x : IsPolynomialRingsEqPred490 m ℚ) : polynomialRingsDef_1212 F (c • x) = (c : F) • polynomialRingsDef_1212 F x := funext fun _ => Rat.cast_mul _ _
theorem matrix_linear_eq_lem_2242 (x y : IsPolynomialRingsEqPred490 m ℚ) : polynomialRingsDef_1212 F (x - y) = polynomialRingsDef_1212 F x - polynomialRingsDef_1212 F y := funext fun _ => Rat.cast_sub _ _
variable (L ε P) in
structure ArtinGaloisFramesNs : Prop where
  cf : ε ∈ coeff_eq_lem_6 L F
  id : ε * ε = ε
  int : ∃ P₀ : Matrix (Fin n) (Fin m) (𝓞 F), P = ε * P₀.map (matrixLinearDef_1582 F)
  inj : ∀ x, P *ᵥ polynomialRingsDef_1212 F x = 0 → x = 0
  combinatorics_graph_eq_lem_462 : ∀ v : IsPolynomialRingsEqPred490 n (𝓞 F), ∃ x, P *ᵥ polynomialRingsDef_1212 F (submoduleDef_248 x) = ε *ᵥ (matrixLinearDef_1582 F ∘ v)
theorem polynomial_rings_ne_zero_of_matrix_abs_lem (c : ε ∈ coeff_eq_lem_6 L F) (i : ε * ε = ε) : ∃ (m : ℕ) (P : Matrix (Fin n) (Fin m) F), m ≤ n * finrank ℚ F ∧ ArtinGaloisFramesNs L ε P := by
  let π : IsPolynomialRingsEqPred490 n (𝓞 F) →ₗ[ℤ] IsPolynomialRingsEqPred490 n F := (ε.mulVecLin.toAddMonoidHom.comp ((matrixLinearDef_1582 F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap
  let b := finBasis ℤ (LinearMap.range π)
  choose v core_arithmetic_eq_lem_15176 using fun k => LinearMap.mem_range.1 (b k).2
  have li : LinearIndependent ℚ fun k => (b k).1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (LinearMap.range π).subtype (Submodule.ker_subtype _))
  have e : ∀ x, (of fun i k => (b k).1 i) *ᵥ polynomialRingsDef_1212 F x = ∑ k, x k • (b k).1 := fun x => funext fun i => by
    simp only [mulVec, dotProduct, of_apply, polynomialRingsDef_1212, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  refine ⟨_, of fun i k => (b k).1 i, π.finrank_range_le.trans_eq ?_, c, i, ⟨of fun i k => v k i, Matrix.ext fun i k =>
    (congrFun (core_arithmetic_eq_lem_15176 k) i).symm⟩, fun x z => funext (Fintype.linearIndependent_iff.1 li x ((e x).symm.trans z)), fun w => ?_⟩
  · rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, RingOfIntegers.rank, smul_eq_mul]
  · refine ⟨b.repr ⟨π w, w, rfl⟩, (e _).trans (Eq.trans ?_ (congrArg Subtype.val (b.sum_repr ⟨π w, w, rfl⟩)))⟩
    simp only [submoduleDef_248, Int.cast_smul_eq_zsmul, Submodule.coe_sum, Submodule.coe_smul]

namespace ArtinGaloisFramesNs
variable (h : ArtinGaloisFramesNs L ε P)
include h
theorem polynomial_rings_exists_lem : ε * P = P := by
  obtain ⟨P₀, e⟩ := h.int
  rw [e, ← Matrix.mul_assoc, h.id]
theorem matrix_eq_lem_410 {x y : IsPolynomialRingsEqPred490 m ℚ} (e : P *ᵥ polynomialRingsDef_1212 F x = P *ᵥ polynomialRingsDef_1212 F y) : x = y :=
  sub_eq_zero.1 (h.inj _ (by rw [matrix_linear_eq_lem_2242, mulVec_sub, e, sub_self]))
theorem matrix_exists_lem_128 {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * mvpolyPolyMvpolyDef_106 F A = P * mvpolyPolyMvpolyDef_106 F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.matrix_eq_lem_410 (by rw [← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, mulVec_mulVec, e])
theorem matrix_linear_exists_lem_1328 (w : IsPolynomialRingsEqPred490 n F) : ∃ x, P *ᵥ polynomialRingsDef_1212 F x = ε *ᵥ w := by
  classical
  obtain ⟨N, MatrixLinearNs996, hN⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image w)
  obtain ⟨x, e⟩ := h.combinatorics_graph_eq_lem_462 fun i => ⟨N • w i, hN _ (Finset.mem_image_of_mem w (Finset.mem_univ i))⟩
  refine ⟨(N : ℚ)⁻¹ • submoduleDef_248 x, ?_⟩
  rw [matrix_linear_eq_lem_12772, mulVec_smul, e, ← mulVec_smul]
  refine congrArg _ (funext fun i => ?_)
  change _ * (N • w i) = _
  rw [zsmul_eq_mul, Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 MatrixLinearNs996)]
theorem matrix_eq_lem_888 (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * mvpolyPolyMvpolyDef_106 F B = ε * A := by
  choose x hx using fun j => h.matrix_linear_exists_lem_1328 fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem matrix_eq_lem_218 (A : Matrix (Fin n) (Fin k) (𝓞 F)) :
    ∃ B : Matrix (Fin m) (Fin k) ℤ, P * mvpolyPolyMvpolyDef_106 F (matrixMatrixDef_106 B) = ε * A.map (matrixLinearDef_1582 F) := by
  choose x hx using fun j => h.combinatorics_graph_eq_lem_462 fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem matrix_exists_lem_132 (v : IsPolynomialRingsEqPred490 n F) : ad L F (ε *ᵥ v) * P = ad L F v * P := by
  rw [submodule_matrix_mem_lem_6 h.cf, mvpoly_poly_eq_lem_914.1 h.cf, Matrix.mul_assoc, h.polynomial_rings_exists_lem]
theorem sum_eq_lem_6 : ∃ L' : MatrixMatrixSumStruct m, MatrixLinearNs2806 L' L P := by
  obtain ⟨P₀, e⟩ := h.int
  choose c hc using fun i => h.matrix_eq_lem_218 (ad L (𝓞 F) (fun a => P₀ a i) * P₀)
  have c2 : ∀ i, P * (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ Pi.single i 1) * P := fun i => by
    have q : P *ᵥ Pi.single i 1 = ε *ᵥ (matrixLinearDef_1582 F ∘ fun a => P₀ a i) := by
      rw [e, ← mulVec_mulVec, mulVec_single_one]; rfl
    refine ((congrArg (P * ·) (matrix_eq_lem_758 _).symm).trans (hc i)).trans ?_
    rw [q, h.matrix_exists_lem_132, Matrix.map_mul, matrix_sum_eq_lem_132, ← Matrix.mul_assoc, mvpoly_poly_eq_lem_914.1 h.cf, Matrix.mul_assoc, ← e]
  have matrix_linear_le_lem_2338 : ∀ x : IsPolynomialRingsEqPred490 m F, P * ∑ i, x i • (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ x) * P := fun x => by
    rw [congrArg P.mulVec (pi_eq_sum_univ' x)]
    simp only [matrix_linear_eq_lem_13338, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, P *ᵥ polynomialRingsDef_1212 F (submoduleDef_248 fun a => c i a j) = ad L F (P *ᵥ Pi.single i 1) *ᵥ P *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, ← c2, ← mulVec_mulVec, mulVec_single_one, ← matrix_eq_lem_758 (F := F)]; rfl
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) (h.matrix_exists_lem_128 ?_)⟩, matrix_linear_le_lem_2338⟩
  · have : (submoduleDef_248 fun a => c i a j) = (-1 : ℚ) • submoduleDef_248 fun a => c j a i := h.matrix_eq_lem_410 (by
      rw [matrix_linear_eq_lem_12772, mulVec_smul, hw, hw, matrix_eq_lem_1910, Rat.cast_neg, Rat.cast_one, neg_one_smul])
    have := congrFun this a
    rw [Pi.smul_apply, neg_one_smul, submoduleDef_248, submoduleDef_248] at this
    exact_mod_cast this
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → F) = ∑ a, polynomialRingsDef_1212 F (submoduleDef_248 fun a => c i a j) a • (c a).map (Int.cast : ℤ → F) :=
      Matrix.ext fun p q => by
        simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, polynomialRingsDef_1212, submoduleDef_248, Rat.cast_intCast]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → F) = (c i).map (Int.cast : ℤ → F) * (c j).map (Int.cast : ℤ → F) -
        (c j).map (Int.cast : ℤ → F) * (c i).map (Int.cast : ℤ → F) := Matrix.ext fun p q => by simp [mul_apply]
    rw [matrix_eq_lem_758, matrix_eq_lem_758, s, t, matrix_linear_le_lem_2338, hw, matrix_linear_eq_lem_4996, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2,
      Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
theorem mvpoly_poly_eq_lem_4 {A : CoreArithmeticNs1920 n F} {B : CoreArithmeticNs1920 m ℚ} (e : P * mvpolyPolyMvpolyDef_106 F B = A * P) (e' : A * ε = A) : B.trace = Algebra.trace ℚ F A.trace := by
  let T : IsPolynomialRingsEqPred490 m ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  have hT : ∀ x, T x = P *ᵥ polynomialRingsDef_1212 F x := fun _ => rfl
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ polynomialRingsDef_1212 F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ polynomialRingsDef_1212 F x)
    rw [mulVec_mulVec _ A, ← e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.polynomial_rings_exists_lem, matrix_linear_eq_of_matrix_lem_294, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← sum_eq_lem_1622]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ polynomialRingsDef_1212 F (S (ε *ᵥ w)) = A *ᵥ w
  obtain ⟨x, hx⟩ := h.matrix_linear_exists_lem_1328 w
  rw [← hx, s, hx, mulVec_mulVec, e']
variable (l : MatrixLinearNs2806 L' L P)
include l
theorem coreArithmeticDef_26 (u v : IsPolynomialRingsEqPred490 m ℚ) : u ⬝ᵥ matrix_linear_mem_lem_2370 L' ℚ *ᵥ v = Algebra.trace ℚ F ((P *ᵥ polynomialRingsDef_1212 F u) ⬝ᵥ matrix_linear_mem_lem_2370 L F *ᵥ P *ᵥ polynomialRingsDef_1212 F v) := by
  rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614]
  refine h.mvpoly_poly_eq_lem_4 ?_ ?_
  · rw [matrix_eq_lem_2100, ← matrix_eq_lem_2538, ← matrix_eq_lem_2538, ← Matrix.mul_assoc, l, Matrix.mul_assoc, l, Matrix.mul_assoc]
  · rw [mul_assoc, ← mvpoly_poly_eq_lem_914.1 h.cf, ← submodule_matrix_mem_lem_6 h.cf, mulVec_mulVec _ ε, h.polynomial_rings_exists_lem]
theorem det_sum_exists_lem {u : IsPolynomialRingsEqPred490 m ℚ} {i : Fin n} {t : F} (e : P *ᵥ polynomialRingsDef_1212 F u = ε *ᵥ Pi.single i t) (x : IsPolynomialRingsEqPred490 m ℚ) :
    u ⬝ᵥ matrix_linear_mem_lem_2370 L' ℚ *ᵥ x = Algebra.trace ℚ F ((matrix_linear_mem_lem_2370 L F *ᵥ P *ᵥ polynomialRingsDef_1212 F x) i * t) := by
  rw [h.coreArithmeticDef_26 l, e, matrix_linear_mem_lem_1862 h.cf, mulVec_mulVec _ ε, h.polynomial_rings_exists_lem, single_dotProduct, mul_comm]
theorem det {J : IsPolynomialRingsEqPred490 n ℝ} (p : J ∈ matrix_linear_nonempty_lem_12 L) : (matrix_linear_mem_lem_2370 L' ℚ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  refine x0 (h.inj x (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 p) (funext fun i => by_contra fun w => ?_)))
  obtain ⟨u, hu⟩ := h.matrix_linear_exists_lem_1328 (Pi.single i ((matrix_linear_mem_lem_2370 L F *ᵥ P *ᵥ polynomialRingsDef_1212 F x) i)⁻¹)
  have := h.det_sum_exists_lem l hu x
  rw [e, dotProduct_zero, mul_inv_cancel₀ w, ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, nsmul_one] at this
  exact finrank_pos.ne' (Nat.cast_eq_zero.1 this.symm)
theorem den {x : IsPolynomialRingsEqPred490 m ℚ} {z : IsPolynomialRingsEqPred490 m ℤ} (e : matrix_linear_mem_lem_2370 L' ℚ *ᵥ x = submoduleDef_248 z) : ∃ x', submoduleDef_248 x' = ((discr F * (matrix_linear_mem_lem_2370 L ℤ).det : ℤ) : ℚ) • x := by
  have : ∀ i, ∃ b : 𝓞 F, (discr F : F) * (matrix_linear_mem_lem_2370 L F *ᵥ P *ᵥ polynomialRingsDef_1212 F x) i = b := fun i => finrank_prop_of_irred_lem fun b => by
    obtain ⟨u, hu⟩ := h.combinatorics_graph_eq_lem_462 (Pi.single i b)
    rw [show matrixLinearDef_1582 F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
      by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
    exact ⟨u ⬝ᵥ z, by rw [← h.det_sum_exists_lem l hu, e]; simp [dotProduct, submoduleDef_248]⟩
  choose b hb using this
  obtain ⟨x', q⟩ := h.combinatorics_graph_eq_lem_462 ((matrix_linear_mem_lem_2370 L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F) *ᵥ b)
  refine ⟨x', h.matrix_eq_lem_410 ?_⟩
  have s : matrixLinearDef_1582 F ∘ b = (discr F : F) • (matrix_linear_mem_lem_2370 L ℤ).map (Int.cast : ℤ → F) *ᵥ P *ᵥ polynomialRingsDef_1212 F x := funext fun i => (hb i).symm
  have t : ((matrix_linear_mem_lem_2370 L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F)).map (matrixLinearDef_1582 F) = (matrix_linear_mem_lem_2370 L ℤ).adjugate.map (Int.cast : ℤ → F) :=
    Matrix.ext fun _ _ => map_intCast (matrixLinearDef_1582 F) _
  rw [q, sum_eq_lem_322, s, t, mulVec_smul, ← matrix_linear_eventually_lem_2, smul_smul, mulVec_smul, mulVec_mulVec _ ε, h.polynomial_rings_exists_lem, matrix_linear_eq_lem_12772, mulVec_smul,
    Rat.cast_intCast, Int.cast_mul]
theorem bound {J : IsPolynomialRingsEqPred490 n ℝ} (p : J ∈ matrix_linear_nonempty_lem_12 L) : (matrix_linear_mem_lem_2370 L' ℤ).det.natAbs ≤ ((discr F).natAbs * (matrix_linear_mem_lem_2370 L ℤ).det.natAbs) ^ m := by
  choose x hx using fun i => h.den l (x := (matrix_linear_mem_lem_2370 L' ℚ)⁻¹ *ᵥ submoduleDef_248 (Pi.single i 1)) (z := Pi.single i 1) (by
    rw [mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec])
  have e : matrix_linear_mem_lem_2370 L' ℤ * of (fun a i => x i a) = (discr F * (matrix_linear_mem_lem_2370 L ℤ).det) • 1 := Matrix.ext fun a i => by
    have := congrFun (congrArg (matrix_linear_mem_lem_2370 L' ℚ).mulVec (hx i)) a
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec] at this
    refine Int.cast_injective (α := ℚ) (Eq.trans ?_ (this.trans ?_))
    · simp [mul_apply, mulVec, dotProduct, submoduleDef_248, matrix_linear_mem_lem_2370]
    · simp only [submoduleDef_248, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply, smul_eq_mul, Int.cast_mul]
  have d : (matrix_linear_mem_lem_2370 L ℤ).det ≠ 0 := fun z => det_ne_zero_lem_14 (R := ℚ) p ((Int.cast_det (matrix_linear_mem_lem_2370 L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  rw [← Int.natAbs_mul, ← Int.natAbs_pow]
  refine Int.natAbs_le_of_dvd_ne_zero ⟨(of fun a i => x i a).det, ?_⟩ (pow_ne_zero _ (mul_ne_zero (discr_ne_zero F) d))
  rw [← det_mul, e, det_smul, det_one, mul_one, Fintype.card_fin]
end ArtinGaloisFramesNs

end PureShimura.E.MatrixLinearNs1048

import Proofs.MatrixLinear.MatrixLinearNs1520CardLeMvpoly
import Proofs.ArtinGalois.PolynomialRingsNs402ArtinGaloisEq
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1520
open Matrix NumberField MatrixLinearNs2200
open L (MatrixLinearNs2814 matrixDef_210 matrix_eq_lem_1910 matrix_linear_eq_zero_lem_1314 matrix_linear_eq_lem_7996 matrix_linear_eq_lem_7480 sum_mem_lem_2116 sum_eq_zero_lem_176 matrix_linear_eq_lem_2948 matrix_linear_eq_lem_290)
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 euclid_norm_eq_lem_8)
open W (coreArithmeticDef_224)

section
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {L₁ : MatrixMatrixSumStruct m} {T : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (R : MatrixLinearNs932 L T) {e ε π : CoreArithmeticNs1920 n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : MatrixLinearNs904 L L₁ J J' ε) {Y : IsPolynomialRingsEqPred490 m ℂ} {u : IsPolynomialRingsEqPred490 n ℂ}
def IsMvpolyPolyMvpolyLePred2 (L : MatrixMatrixSumStruct n) (π : CoreArithmeticNs1920 n ℂ) (u : IsPolynomialRingsEqPred490 n ℂ) : ℂ := u ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ π *ᵥ u
theorem matrix_linear_eq_lem_10408 (σ : ℂ ≃+* ℂ) : σ (IsMvpolyPolyMvpolyLePred2 L π u) = IsMvpolyPolyMvpolyLePred2 L (π.map σ) (σ ∘ u) := by simp [IsMvpolyPolyMvpolyLePred2, dotProduct, mulVec, matrix_linear_mem_lem_2370, map_sum]
theorem core_arithmetic_ne_zero_lem_632 (k : Fin R.m) (a b : IsPolynomialRingsEqPred490 n ℂ) : (R.π (R.matrix_linear_eq_lem_8260 k) *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ b = a ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← matrix_linear_eq_lem_332, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem matrix_linear_le_lem_162 (artin_galois_eq_lem_918 : IsFinrankLogPrimeExistsPred) (v : Val ℂ) {b r : ℝ} (matrix_linear_eq_lem_4104 : 0 ≤ b) (abelianHeightsDef_526 : 0 ≤ r) (h : MatrixLinearNs2280 v b π) (q : ConvexMeasureSitesNs v r u) :
    v.ν (IsMvpolyPolyMvpolyLePred2 L π u) ≤ r * (1 * (b * r)) := sum_le_lem_10 Finset.univ (by positivity) fun i _ => (map_mul v.ν _ _).trans_le (mul_le_mul (q i)
  (MatrixLinearNs2280.suppCoeffDef (A := matrix_linear_mem_lem_2370 L ℂ) (fun _ _ => (artin_galois_eq_lem_918 2).2.1 v _ (isIntegral_intCast _)) (h.suppCoeffDef q matrix_linear_eq_lem_4104 abelianHeightsDef_526) one_pos.le (by positivity) i) (v.ν.nonneg _) abelianHeightsDef_526)
theorem matrix_eq_lem_2652 (d : (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0) {x : IsPolynomialRingsEqPred490 n ℂ} (t : x - e *ᵥ x ∈ T) (k : Fin R.m) (h : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (R.z j) * e = 0)
    (o : IsMvpolyPolyMvpolyLePred2 L (R.π k) u ≠ 0) : ad L ℂ x * R.π k = R.π k * ad L ℂ x := by
  have a : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (e *ᵥ x) * R.π j = 0 := fun j w => matrix_eq_lem_776 fun y => by
    obtain ⟨c, q⟩ := submodule_matrix_mem_lem_16 R j y
    rw [← mulVec_mulVec, ← q, mulVec_smul, matrix_eq_lem_1910, mulVec_mulVec, h j w, zero_mulVec, neg_zero, smul_zero, zero_mulVec]
  have b : R.π k * ad L ℂ (e *ᵥ x) = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← matrix_linear_eq_lem_332, mul_assoc, ← neg_neg (matrix_linear_mem_lem_2370 L ℂ * _), ← matrix_linear_eq_lem_290, mul_neg, ← mul_assoc, ← transpose_mul,
      a _ fun w => o (by rw [IsMvpolyPolyMvpolyLePred2, ← core_arithmetic_ne_zero_lem_632, w, zero_dotProduct]), transpose_zero, zero_mul, neg_zero])
  rw [← sub_add_cancel x (e *ᵥ x), matrix_linear_eq_lem_7480, add_mul, mul_add, b, sum_eq_lem_418 R k t, matrix_linear_eq_lem_562 R k t,
    a k fun w => o (by rw [IsMvpolyPolyMvpolyLePred2, w, mulVec_zero, dotProduct_zero])]
include p
theorem matrix_eq_lem_2712 : IsMvpolyPolyMvpolyLePred2 L π (J' *ᵥ Y) = Y ⬝ᵥ matrix_linear_mem_lem_2370 L₁ ℂ *ᵥ J *ᵥ π *ᵥ J' *ᵥ Y := by rw [matrix_linear_eq_lem_2948, det_deriv_eq_lem_6 p, matrix_linear_eq_lem_2948, IsMvpolyPolyMvpolyLePred2]
theorem matrix_eq_lem_2552 {ι : Matrix (Fin m) (Fin n) ℂ} (h : J * J' * ι = J) : J' * ι = ε := by
  rw [← p.c, ← p.a, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc J, h]
theorem matrix_linear_eq_lem_8116 {x : IsPolynomialRingsEqPred490 m ℂ} {t : GL (Fin m) ℂ} (h : MatrixLinearNs2814 L₁ t.1) (c : ∀ M, M * ad L₁ ℂ x = ad L₁ ℂ x * M → M * t.1 = t.1 * M)
    (q : ad L ℂ (J' *ᵥ x) * π = π * ad L ℂ (J' *ᵥ x)) : IsMvpolyPolyMvpolyLePred2 L π (J' *ᵥ t.1 *ᵥ Y) = IsMvpolyPolyMvpolyLePred2 L π (J' *ᵥ Y) := by
  have := congrArg (· *ᵥ Y) (c (J * π * J') (matrix_eq_lem_776 fun y => by
    simp only [← mulVec_mulVec]; rw [matrix_det_prod_ne_zero_lem p, IsCardProdExistsPred12 p, mulVec_mulVec _ π, ← q, ← mulVec_mulVec]))
  simp only [← mulVec_mulVec] at this
  rw [matrix_eq_lem_2712 p, matrix_eq_lem_2712 p, this, ← vecMul_transpose t.1 Y, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.matrix_linear_mem_lem_2370 t.mul_inv]
theorem nil' (h : IsNilpotent (ad L₁ ℂ Y)) {w : IsPolynomialRingsEqPred490 n ℂ} {c : ℂ} (polynomial_rings_lt_lem_158 : w ≠ 0) (q : ad L ℂ (J' *ᵥ Y) *ᵥ w = c • w) : c = 0 := by
  by_cases z : J *ᵥ w = 0
  · rw [matrix_eq_lem_1910, ← matrix_linear_eq_lem_7460 p, z, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, neg_zero, eq_comm, smul_eq_zero] at q
    exact q.resolve_right polynomial_rings_lt_lem_158
  · exact witt_subspace_exists_lem_2 h z (by rw [IsCardProdExistsPred12 p, q, mulVec_smul])
theorem matrix_linear_eq_zero_lem_170 (z : MatrixLinearNs2828 R e) (h : IsNilpotent (ad L₁ ℂ Y))
    (q : ∀ j, ad L ℂ (R.z j) * e ≠ 0 → ∀ a ∈ T, (R.π j * J' * ad L₁ ℂ Y * J) *ᵥ a = 0) :
    (∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0) ∧ ad L ℂ (J' *ᵥ Y) * e = 0 := by
  have a : ∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0 := fun j w => by_contra fun o => by
    have t : R.c j ∈ T := (R.co j).1
    have := q j o _ t
    simp only [← mulVec_mulVec] at this
    rw [matrix_eq_lem_1910, mulVec_neg, mulVec_neg, matrix_linear_eq_lem_7460 p, core_arithmetic_eq_lem_60 R t, IsCoreArithmeticEqPred2, neg_eq_zero, smul_eq_zero] at this
    exact this.elim two_ne_zero w
  have t := (R.dec (J' *ᵥ Y)).1
  have b : ad L ℂ (J' *ᵥ Y - ∑ k, R.π k *ᵥ J' *ᵥ Y) * e = ad L ℂ (J' *ᵥ Y) * e := by
    rw [matrix_linear_eq_lem_7996, sum_mem_lem_2116, sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    obtain ⟨c, w⟩ := submodule_matrix_mem_lem_16 R k (J' *ᵥ Y)
    by_cases o : R.π k *ᵥ J' *ᵥ Y = 0
    · rw [o, sum_eq_zero_lem_176, zero_mul]
    · rw [← w, matrix_linear_eq_zero_lem_1314, smul_mul_assoc, a k o, smul_zero]
  refine ⟨a, b ▸ matrix_eq_lem_776 fun y => (mulVec_mulVec _ _ _).symm.trans ((artinGaloisDef_8 R z (LinearMap.ker (mulVecLin _)) (R.norm_le_of_matrix_abs_lem_2 _ t).1
    (fun k w => (((R.norm_le_of_matrix_abs_lem_2 _ t).2 k).1).trans ?_) y).trans (zero_mulVec y).symm)⟩
  have := congrArg (· *ᵥ R.z k) b
  simp only [← mulVec_mulVec, w] at this
  rw [nil' p h (R.matrix_linear_iff_of_submodule_lem_24 k).1 (this.symm.trans ((R.norm_le_of_matrix_abs_lem_2 _ t).2 k).1), zero_smul]
theorem artin_galois_le_lem_16 {x r : IsPolynomialRingsEqPred490 m ℝ} (hx : x ∈ matrix_linear_nonempty_lem_12 L₁) (t : J' *ᵥ mvpoly_poly_eq_lem_10 x ∈ T) (a : J.map val_lt_lem_128 = J) (a' : J'.map val_lt_lem_128 = J') (k : Fin R.m)
    (c : (R.π k).map val_lt_lem_128 = R.π (R.matrix_linear_eq_lem_8260 k)) : ‖IsMvpolyPolyMvpolyLePred2 L (R.π k) (J' *ᵥ mvpoly_poly_eq_lem_10 r)‖ ≤ r ⬝ᵥ (-(matrix_linear_mem_lem_2370 L₁ ℝ * matrixDef_210 L₁ x)) *ᵥ r ∧
      (IsMvpolyPolyMvpolyLePred2 L (R.π k) (J' *ᵥ mvpoly_poly_eq_lem_10 r) = 0 → R.π k *ᵥ J' *ᵥ mvpoly_poly_eq_lem_10 r = 0) := by
  have s : star (mvpoly_poly_eq_lem_10 r) = mvpoly_poly_eq_lem_10 r := funext fun i => Complex.conj_ofReal _
  have i : R.π k *ᵥ J' *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ mvpoly_poly_eq_lem_10 r = R.π k *ᵥ J' *ᵥ mvpoly_poly_eq_lem_10 r := by
    rw [mulVec_mulVec _ J' J, p.a, mulVec_mulVec, mulVec_mulVec, matrix_mem_lem_110 R k p.e, ← mulVec_mulVec, mulVec_mulVec _ ε, p.c]
  have M : (-(matrix_linear_mem_lem_2370 L₁ ℝ * matrixDef_210 L₁ x)).map Complex.ofReal = -(matrix_linear_mem_lem_2370 L₁ ℂ * matrixDef_210 L₁ (mvpoly_poly_eq_lem_10 x)) := by
    change Complex.ofRealHom.mapMatrix _ = _
    rw [matrixDef_210, matrixDef_210, two_smul, two_smul, map_neg, map_mul, map_add, map_add, map_one, map_pow, PureShimura.L.matrix_linear_mem_lem_940, PureShimura.L.matrix_eq_lem_400]; rfl
  rw [matrix_eq_lem_2712 p]
  have b := IsCardProdExistsPred12 p (mvpoly_poly_eq_lem_10 x) (R.π k *ᵥ J' *ᵥ mvpoly_poly_eq_lem_10 r)
  have o : star (mvpoly_poly_eq_lem_10 r - J *ᵥ R.π k *ᵥ J' *ᵥ mvpoly_poly_eq_lem_10 r) ⬝ᵥ matrix_linear_mem_lem_2370 L₁ ℂ *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ mvpoly_poly_eq_lem_10 r = 0 := by
    rw [star_sub, show star (J *ᵥ _) = _ from matrix_eq_lem_2548 val_lt_lem_128 _ _, matrix_eq_lem_2548, matrix_eq_lem_2548, show val_lt_lem_128 ∘ mvpoly_poly_eq_lem_10 r = _ from s, s, a, a', c, sub_dotProduct,
      det_deriv_eq_lem_6 p, core_arithmetic_ne_zero_lem_632, i, ← matrix_eq_lem_2712 p, IsMvpolyPolyMvpolyLePred2, sub_self]
  rw [mulVec_mulVec _ (ad L ℂ _), sum_eq_lem_418 R k t, smul_mulVec, mulVec_smul] at b
  obtain ⟨w, hw⟩ : ∃ w, w = J *ᵥ R.π k *ᵥ J' *ᵥ mvpoly_poly_eq_lem_10 r := ⟨_, rfl⟩
  rw [← hw] at b o i ⊢
  obtain ⟨μ, q, u⟩ : ∃ μ : ℂ, matrix_linear_mem_lem_2370 L₁ ℂ *ᵥ w = μ • (-(matrix_linear_mem_lem_2370 L₁ ℂ * matrixDef_210 L₁ (mvpoly_poly_eq_lem_10 x))) *ᵥ w ∧ ‖μ‖ = 1 := by
    obtain rfl | polynomial_rings_lt_lem_158 := eq_or_ne w 0
    · exact ⟨1, by simp, norm_one⟩
    obtain ⟨μ, q⟩ : ∃ μ : ℂ, matrixDef_210 L₁ (mvpoly_poly_eq_lem_10 x) *ᵥ w = μ • w := ⟨1 + 2 * R.α k (J' *ᵥ mvpoly_poly_eq_lem_10 x) * R.α k (J' *ᵥ mvpoly_poly_eq_lem_10 x), by
      rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, b, smul_smul, smul_smul, add_smul,
        one_smul]⟩
    have h : μ * μ = 1 := smul_left_injective ℂ polynomial_rings_lt_lem_158 (show _ • w = _ • w by
      rw [mul_smul, ← q, ← mulVec_smul, ← q, mulVec_mulVec, PureShimura.L.matrix_linear_eq_lem_4560 (PureShimura.L.matrix_linear_eq_lem_2648 hx), one_mulVec, one_smul])
    exact ⟨-μ, by rw [neg_mulVec, neg_smul_neg, ← mulVec_mulVec, q, mulVec_smul, smul_smul, h, one_smul], by
      rw [norm_neg]; exact (mul_self_eq_one_iff.1 h).elim (· ▸ norm_one) (· ▸ (norm_neg _).trans norm_one)⟩
  have := core_arithmetic_eq_lem_19180 (r := r ⬝ᵥ (-(matrix_linear_mem_lem_2370 L₁ ℝ * matrixDef_210 L₁ x)) *ᵥ r) (PureShimura.L.artin_galois_lt_lem_414 hx.2) (q.trans (congrArg (μ • · *ᵥ w) M.symm)) u o (by
    rw [s, ← PureShimura.L.matrix_linear_eq_of_matrix_lem_1158]; simp only [dotProduct, mvpoly_poly_eq_lem_10, Complex.ofReal_sum, Complex.ofReal_mul]; rfl)
  rw [s] at this
  exact ⟨this.1, fun z => by rw [← i, this.2 z, mulVec_zero, mulVec_zero]⟩
end
theorem prime_exists_of_ideal_lem_2 {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q) {w : IsPolynomialRingsEqPred490 D₁.n ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ *ᵥ w = 0) : w = 0 := by
  rw [← one_mulVec w, ← b.rat.2.2.2.2.2, sum_mulVec]
  exact Finset.sum_eq_zero fun σ _ => by rw [complex_analytic_eq_of_matrix_lem_20, ← mulVec_mulVec, h, mulVec_zero]

variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q c₁ C C' q₁ : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s} (κ : MatrixLinearNs2634 τ c₁ C C' q₁)
theorem IsMvpolyPolyCardExistsPred10 (artin_galois_eq_lem_918 : IsFinrankLogPrimeExistsPred) (v : Val ℂ) {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) {U : IsPolynomialRingsEqPred490 κ.D₁.n ℂ} (h : ConvexMeasureSitesNs v r U) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    v.ν (IsMvpolyPolyMvpolyLePred2 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ U)) ≤ (v.ν q₁)⁻¹ ^ 3 * r ^ 2 :=
  have matrix_linear_eq_lem_4104 := inv_nonneg.2 (v.ν.nonneg q₁)
  (matrix_linear_le_lem_162 artin_galois_eq_lem_918 v matrix_linear_eq_lem_4104 (mul_nonneg matrix_linear_eq_lem_4104 abelianHeightsDef_526) (matrix_linear_le_of_matrix_lem_40 (.refl ℂ) artin_galois_eq_lem_918 v (s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr j).2.1 κ.num.1 κ.b.complexAnalyticDef_134.2.1)
    ((matrix_linear_le_of_matrix_lem_40 σ artin_galois_eq_lem_918 v κ.b.rat.2.2.2.1 dvd_rfl κ.b.complexAnalyticDef_134.2.1).suppCoeffDef h matrix_linear_eq_lem_4104 abelianHeightsDef_526)).trans_eq (by ring)
theorem matrix_linear_le_lem_1370 (artin_galois_eq_lem_918 : IsFinrankLogPrimeExistsPred) {l : CoreArithmeticInjNs2} (m : l ∈ τ.𝓛) {y : IsPolynomialRingsEqPred490 κ.D₁.n ℚ_[l]} {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r)
    (h : (∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ ((τ.v l).κ ∘ y) ≠ 0 → ad D.L ℂ (s.R'.z j) * i.e = 0) ∧
      ad D.L ℂ (κ.b.J' *ᵥ ((τ.v l).κ ∘ y)) * i.e = 0)
    (sp : ad κ.D₁.L ℚ_[l] y * (κ.d l m).e = 0 → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) r ((κ.d l m).t₀⁻¹.1 *ᵥ y)) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    (τ.v l).ν (IsMvpolyPolyMvpolyLePred2 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ ((τ.v l).κ ∘ y))) ≤ ((τ.v l).ν q₁)⁻¹ ^ 3 * r ^ 2 := by
  have abs_exists_lem_148 := (κ.on l m).2.2.2.2.2.2
  generalize κ.d l m = d at *
  generalize τ.v l = v at *
  have p := sum_eq_lem_696 κ.b s.det_le_lem_16.1.fa.2.2.1
  have complex_analytic_eq_lem_432 : ∀ σ ρ, CoreArithmeticNs3388 i.F σ ρ → κ.b.J'.map σ = κ.b.J'.map ρ := fun σ ρ a => Matrix.ext fun x y => a _ (κ.b.rat.2.1 x y)
  have U := IsMvpolyPolyCardExistsPred10 κ artin_galois_eq_lem_918 v.toVal abelianHeightsDef_526 (U := v.κ ∘ (d.t₀⁻¹.1 *ᵥ y)) fun k => (v.nm _).trans_le (sp (matrix_eq_lem_776 fun w => MatrixLinearNs1282.artin_galois_mem_lem_416 v.κ (by
    rw [zero_mulVec, MatrixLinearNs1282.artin_galois_eq_zero_lem]
    refine prime_exists_of_ideal_lem_2 κ.b fun σ => ?_
    by_cases supp_coeff_eq_lem_16 : ∃ ρ, v.ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 i.F σ ρ
    · obtain ⟨ρ, supp_coeff_eq_lem_16, a⟩ := supp_coeff_eq_lem_16
      rw [complex_analytic_eq_lem_432 σ ρ a, ← show ρ ∘ v.κ ∘ _ = v.κ ∘ _ from funext fun k => supp_coeff_eq_lem_16 _, ← matrix_eq_lem_2548, matrix_eq_lem_2548 v.κ, complex_analytic_eq_of_matrix_lem_20, matrix_sum_eq_lem_132, mulVec_mulVec,
        ← Matrix.mul_assoc, p.matrix_linear_eq_lem_12790, Matrix.mul_assoc, abs_exists_lem_148.on.2.1, ← Matrix.mul_assoc, h.2, Matrix.zero_mul, zero_mulVec, MatrixLinearNs1282.artin_galois_eq_zero_lem]
    · rw [← d.cut.2.2.1, ← mul_assoc, ← d.cut.1, mul_assoc, ← mulVec_mulVec, matrix_eq_lem_2548, mulVec_mulVec, (abs_exists_lem_148.off σ supp_coeff_eq_lem_16).1,
        zero_mulVec])) k)
  obtain ⟨t, tendstoDef_4, t1, t2⟩ := MatrixLinearNs1282.tor ((MatrixLinearNs1282.matrix_iff_lem_164 v.κ).2 d.ty.1.sum_prop_of_coeff_lem.2.1) (u := (l.1 : ℂ) ^ (τ.a l : ℤ))
    (zpow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero))
  have := MatrixLinearNs1282.matrix_linear_eq_of_abs_lem_14 d.ty.1.sum_prop_of_coeff_lem.2.1 (fun y => t.1 *ᵥ (v.κ ∘ y) = v.κ ∘ (d.t₀.1 *ᵥ y)) (by rw [mulVec_zero, MatrixLinearNs1282.artin_galois_eq_zero_lem, mulVec_zero])
    (fun x y a b => by rw [mulVec_add, MatrixLinearNs1282.matrix_linear_eq_lem_172, MatrixLinearNs1282.matrix_linear_eq_lem_172, mulVec_add, a, b]) (fun k _ y a => by
      rw [t1 k _ ((MatrixLinearNs1282.matrix_linear_mem_lem_306 v.κ).2 a), d.tt.2.2 k y a, MatrixLinearNs1282.submodule_mem_lem_406, map_zpow₀, map_natCast, _root_.zpow_mul]) (d.t₀⁻¹.1 *ᵥ y)
  simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  by_cases supp_coeff_eq_lem_16 : ∃ ρ, v.ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 i.F σ ρ
  · obtain ⟨ρ, supp_coeff_eq_lem_16, a⟩ := supp_coeff_eq_lem_16
    obtain ⟨k, hk⟩ := (s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr j).2.2.2.2.2 ρ.symm
    rw [complex_analytic_eq_lem_432 σ ρ a, ← show ρ ∘ v.κ ∘ y = v.κ ∘ y from funext fun k => supp_coeff_eq_lem_16 _, ← matrix_eq_lem_2548,
      show s.R'.π j = (s.R'.π k).map ρ from Matrix.ext fun x y => by simp [← hk], ← matrix_linear_eq_lem_10408, v.iso ρ supp_coeff_eq_lem_16]
    by_cases o : IsMvpolyPolyMvpolyLePred2 D.L (s.R'.π k) (κ.b.J' *ᵥ (v.κ ∘ y)) = 0
    · rw [o, map_zero]; positivity
    rw [← this, matrix_linear_eq_lem_8116 p (MatrixLinearNs1282.submodule_iff_lem_66.1 tendstoDef_4).1 t2 (matrix_eq_lem_2652 s.R' (L.det_ne_zero_lem_14 D.mem) ?_ k h.1 o)]
    · exact U (.refl ℂ) k
    rw [abs_exists_lem_148.on.2.2.2]
    obtain w | w := τ.submoduleDef_184.mem.2.2.2.2 <;> rw [w]
    exacts [Submodule.span_mono (Set.image_mono s.det_le_lem_16.2.1) s.det_le_lem_16.1.mu.2.2.2.2.1, (sub_self τ.x).symm ▸ zero_mem _]
  · rw [← this, matrix_linear_eq_lem_8116 (p.map σ) (MatrixLinearNs1282.submodule_iff_lem_66.1 tendstoDef_4).1 t2 (by
      rw [← d.cut.2.2.2.1, matrix_eq_lem_2548, mulVec_mulVec, (abs_exists_lem_148.off σ supp_coeff_eq_lem_16).1, zero_mulVec, sum_eq_zero_lem_176, zero_mul, mul_zero])]
    exact U σ j

theorem matrix_linear_eq_of_mvpoly_poly_lem_4 (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (artin_galois_eq_lem_2298 : IsFinrankPrimeNormExistsPred2) (artin_galois_eq_lem_918 : IsFinrankLogPrimeExistsPred) (core_arithmetic_eq_lem_20068 : IsContExistsPred12) : CurveReduction := by
  intro c c₁
  refine (prod_mem_of_submodule_lem_12 c₁).imp fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e matrixLinearDef_216 pa matrix_linear_le_lem_2338
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := deriv_eq_lem_6 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := sum_eq_lem_696 κ.b s.det_le_lem_16.1.fa.2.2.1
  have q0 := κ.b.complexAnalyticDef_134.2.1
  have IsAbsLePred194 : polynomial_rings_eq_of_matrix_lem_166 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y')) := matrix_sum_eq_lem_132 (Rat.castHom ℂ) y'
  have coreArithmeticDef_1150 : IsNilpotent (ad κ.D₁.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y'))) := IsAbsLePred194 ▸ matrixLinearDef_216.map (Rat.castHom ℂ).mapMatrix
  have ce := matrix_linear_eq_zero_lem_170 s.R' p (complexAnalyticDef_58 s core_arithmetic_eq_lem_20068) coreArithmeticDef_1150 (IsAbsLePred194 ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y')) = κ.b.J'.map σ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y') := fun σ =>
    (matrix_eq_lem_2548 σ _ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => artin_galois_le_lem_16 s.R' (p.map σ) (r := matrix_linear_prop_of_prime_lem_26 y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.complexAnalyticDef_134.2.2.1.2.2.2.1 _ s.IsMvpolyPolyCoeffNeZeroPred.2.1.pt.1.1)) (by
      rw [MatrixLinearNs2634.x', coreArithmeticDef_224, L.matrix_linear_eq_of_matrix_lem_1158, show Matrix.map _ Complex.ofReal = (matrixMatrixDef_208 ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [matrixMatrixDef_208],
        mulVec_mulVec, ← complex_analytic_eq_of_matrix_lem_20, matrix_eq_lem_2552 p κ.b.combinatoricsGraphDef_306.2.2.2.1]
      exact matrix_linear_mem_lem_1748 s.R' (p.map σ).e (L.convex_measure_iff_lem_52.2 fun φ =>
        L.matrix_linear_iff_lem_1258.1 s.IsMvpolyPolyCoeffNeZeroPred.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (linear_recurrence_eq_of_computable_lem s κ.b.rat.1 σ) (linear_recurrence_eq_of_computable_lem s κ.b.rat.2.1 σ) k (s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr k).2.2.2.2.1
  have sum_le_lem_288 : ∀ (l : CoreArithmeticInjNs2) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (IsMvpolyPolyMvpolyLePred2 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [MatrixLinearNs1282.matrix_lt_lem_16 _ h]; exact one_le_pow₀ (sum_le_lem_8 l)
    have h_step_hyp_48574 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 (Rat.castHom ℚ_[l] ∘ submoduleDef_248 y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have mvpolyPolyMvpolyDef_202 : Rat.castHom ℚ_[l] ∘ y' = (convexMeasureDef_662 l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ submoduleDef_248 y) := e ▸ matrix_eq_lem_2548 _ _ _
    rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, polynomialRingsDef_192, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine matrix_linear_le_lem_1370 κ artin_galois_eq_lem_918 m (by positivity) ce (fun z => matrix_le_lem_144 (sp l m k ((κ.on l m).2.2.1 ▸ polynomialRingsDef_192) _ z ?_) ?_) σ j
      · rw [mvpolyPolyMvpolyDef_202, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ MatrixLinearNs2280.suppCoeffDef kK.1.2.1.1 h_step_hyp_48574 one_pos.le one_pos.le
      · rw [pow_mul', ← MatrixLinearNs1282.matrix_lt_lem_16 (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine IsMvpolyPolyCardExistsPred10 κ artin_galois_eq_lem_918 _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [mvpolyPolyMvpolyDef_202]
      refine (MatrixLinearNs2280.suppCoeffDef ((tr.2.2 l).1 m).1 h_step_hyp_48574 (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← matrix_norm_eq_lem_2 (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have IsMvpolyPolyMatrixExistsPred80 : ∀ k, (κ.b.J' *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      core_arithmetic_eq_lem_90 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * IsMvpolyPolyMvpolyLePred2 D.L (s.R'.π j) (κ.b.J' *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (IsMvpolyPolyMatrixExistsPred80 k)
        (core_arithmetic_eq_lem_90 (A := matrix_linear_mem_lem_2370 D.L ℂ) (fun _ _ => intCast_mem _ _) (core_arithmetic_eq_lem_90 (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr j).2.2.1 a b)) IsMvpolyPolyMatrixExistsPred80) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * IsMvpolyPolyMvpolyLePred2 D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y')) := fun φ => by
      obtain ⟨σ, h⟩ := PolynomialRingsNs606.PolynomialRingsNs402.artin_galois_eq_lem_8568 (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [matrix_linear_eq_lem_10408, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ euclid_norm_eq_lem_8 κ.D₁ κ.x' (matrix_linear_prop_of_prime_lem_26 y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := artin_galois_eq_lem_2298 _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * euclid_norm_eq_lem_8 κ.D₁ κ.x' (matrix_linear_prop_of_prime_lem_26 y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (sum_le_lem_288 ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) matrix_linear_le_lem_2338 Module.finrank_pos.ne').not_ge this)
  have t := convex_measure_mem_lem_12 s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y') = 0 := L.matrix_linear_eq_zero_lem_210 D.mem (sum_eq_of_matrix_lem_110 s.R' (fun b w => by rw [zero_mulVec, (s.R'.norm_le_of_matrix_abs_lem_2 _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.norm_le_of_matrix_abs_lem_2 _ t).2 k).1, nil' p coreArithmeticDef_1150 (s.R'.matrix_linear_iff_of_submodule_lem_24 k).1 ((s.R'.norm_le_of_matrix_abs_lem_2 _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (prime_exists_of_ideal_lem_2 κ.b fun σ => by rw [← sY, u, MatrixLinearNs1282.artin_galois_eq_zero_lem]) k))
  have : submoduleDef_248 y = 0 := by rw [← one_mulVec (submoduleDef_248 y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1520

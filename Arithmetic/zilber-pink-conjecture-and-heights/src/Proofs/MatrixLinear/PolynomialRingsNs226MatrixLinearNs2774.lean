import Proofs.MatrixLinear.MatrixLinearNs150ArtinGaloisExists
import Proofs.MatrixLinear.MatrixLinearNs150Abs436
import Proofs.ArtinGalois.CoreArithmeticNs3752PolyCoeffNat
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.W.PolynomialRingsNs226
open Matrix Finset PureShimura PureShimura.L PolynomialRingsNs274 PureShimura.MatrixLinearNs1676 PureShimura.MatrixLinearNs1676.MatrixLinearNs150 PureShimura.MatrixLinearNs1676.CoreArithmeticNs170 Filter
open PureShimuraBounds.CoreArithmeticNs3752 (Sc MatrixLinearNs2588 poly_coeff_nat_deg_eq_lem core_arithmetic_prop_of_sum_lem_68 artin_galois_iff_lem_370)
open PureShimura.W (coreArithmeticDef_224 artin_galois_iff_lem_86 Pair)
open PureShimura.CoreArithmeticNs3740 (ArtinGaloisNs2300)
section
variable {K a b c : Type} [Field K] {R i k : ℕ} {x y : K} {M M' : Matrix a b K}
def Z (R k : ℕ) (x : K) : Prop := PolynomialRingsNs410 (tensorPower^[4 * k] R) x
def MatrixLinearNs2774 (R k : ℕ) (M : Matrix a b K) : Prop := ∀ i j, Z R k (M i j)
theorem matrix_linear_le_lem_32 (h : PolynomialRingsNs410 (tensorPower^[4] (tensorPower^[4 * k] R)) x) : Z R (k + 1) x := by rwa [← Function.iterate_add_apply, add_comm] at h
theorem Z.up (h : Z R i x) (e : i ≤ k := by omega) : Z R k x := polynomial_rings_le_lem_1476 h (polynomial_rings_le_lem_1484 (by omega) R)
theorem MatrixLinearNs2774.up (h : MatrixLinearNs2774 R i M) (e : i ≤ k := by omega) : MatrixLinearNs2774 R k M := fun u v => (h u v).up e
theorem Z.core_arithmetic_prop_lem_8 {s : Finset a} {f : a → K} (n : #s ≤ R) (h : ∀ j, Z R k (f j)) : Z R (k + 1) (∑ j ∈ s, f j) :=
  matrix_linear_le_lem_32 (card_sum_prod_le_lem_10 (n.trans (polynomial_rings_le_lem_384 _ R)) fun j _ => h j)
theorem MatrixLinearNs2774.core_arithmetic_prop_lem_8 {s : Finset c} {f : c → Matrix a b K} (n : #s ≤ R) (h : ∀ j, MatrixLinearNs2774 R k (f j)) : MatrixLinearNs2774 R (k + 1) (∑ j ∈ s, f j) := fun u v =>
  Matrix.sum_apply u v s f ▸ Z.core_arithmetic_prop_lem_8 n fun j => h j u v
theorem matrix_linear_eq_zero_lem_680 {m : ℕ} {M : CoreArithmeticNs1920 m ℚ} (h : (CoreArithmeticNs3752.CoreArithmeticNs3798 M).p R) : MatrixLinearNs2774 R k (artin_galois_iff_lem_86 M) := fun u v => Z.up (i := 0) (_root_.PureShimuraBounds.K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℝ) (poly_coeff_nat_deg_eq_lem (h u v)))
variable (g : ContainsSpecialLinear R)
include g
theorem IsCoreArithmeticEqPred2 (k : ℕ) : 2 ≤ tensorPower^[k] R := le_trans (le_trans (by norm_num) g) (polynomial_rings_le_lem_384 k R)
theorem sumDef_8 {z : ℤ} (h : |z| ≤ 2) : Z R k (z : K) := have := IsCoreArithmeticEqPred2 g (4 * k); polynomial_rings_le_of_abs_lem_8 (by omega) (by omega)
theorem Z.add (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x + y) := matrix_linear_le_lem_32 (polynomial_rings_le_lem_932 h h' (IsCoreArithmeticEqPred2 g _))
theorem Z.mul (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x * y) := matrix_linear_le_lem_32 (card_sum_le_lem_134 h h' (IsCoreArithmeticEqPred2 g _))
theorem MatrixLinearNs2774.add (h : MatrixLinearNs2774 R k M) (h' : MatrixLinearNs2774 R k M') : MatrixLinearNs2774 R (k + 1) (M + M') := fun u v => (h u v).add g (h' u v)
theorem MatrixLinearNs2774.smul (h : Z R k x) (h' : MatrixLinearNs2774 R k M) : MatrixLinearNs2774 R (k + 1) (x • M) := fun u v => h.mul g (h' u v)
theorem MatrixLinearNs2774.mvpoly_poly_eq_lem [DecidableEq a] : MatrixLinearNs2774 R k (1 : Matrix a a K) := fun u v => by
  rw [one_apply]
  split_ifs
  exacts [by simpa using sumDef_8 (K := K) g (z := 1) (by simp), by simpa using sumDef_8 (K := K) g (z := 0) (by simp)]
variable {n : ℕ} (l : n ≤ R)
include l
theorem sum_eq_lem_42 {u v : Fin n → K} (p : ∀ j, Z R k (u j)) (r : ∀ j, Z R k (v j)) : Z R (k + 2) (∑ j, u j * v j) :=
  Z.core_arithmetic_prop_lem_8 ((card_fin n).trans_le l) fun j => (p j).mul g (r j)
theorem MatrixLinearNs2774.mul {A : Matrix a (Fin n) K} {C : Matrix (Fin n) c K} (h : MatrixLinearNs2774 R k A) (h' : MatrixLinearNs2774 R k C) : MatrixLinearNs2774 R (k + 2) (A * C) :=
  fun u v => sum_eq_lem_42 g l (h u) (h' · v)
theorem MatrixLinearNs2774.det {A : CoreArithmeticNs1920 n K} (h : MatrixLinearNs2774 R k A) : Z R (k + 3) A.det := by
  rw [det_apply']
  refine matrix_linear_le_lem_32 (card_sum_prod_le_lem_10 ?_ fun σ _ => Z.mul g (sumDef_8 g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; simp))
    (matrix_linear_le_lem_32 (prod_le_of_card_lem_2 (((card_fin n).trans_le l).trans (polynomial_rings_le_lem_384 _ R)) fun j _ => h _ j)))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  exact ((Nat.factorial_le l).trans (polynomial_rings_le_lem_838 R)).trans (polynomial_rings_le_lem_1484 (k := 1) (by omega) R)
theorem MatrixLinearNs2774.core_arithmetic_eq_lem_90 {A : CoreArithmeticNs1920 n K} (h : MatrixLinearNs2774 R k A) : MatrixLinearNs2774 R (k + 4) A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine MatrixLinearNs2774.smul g (poly_coeff_nat_deg_ne_zero_lem (h.det g l)) fun x y => adjugate_apply A x y ▸ MatrixLinearNs2774.det g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using sumDef_8 (K := K) g (z := 1) (by simp), by simpa using sumDef_8 (K := K) g (z := 0) (by simp), h u v]
omit l
variable {L : MatrixMatrixSumStruct n} (s : ConvexMeasurePermNs L R)
include s
theorem matrix_linear_eq_lem_9860 (u v w) : Z R k (L.c u v w : K) := polynomial_rings_le_of_abs_lem_8 ((s.2 u v w).trans (Nat.cast_le.2 (polynomial_rings_le_lem_384 _ R))) (one_le_two.trans (IsCoreArithmeticEqPred2 g _))
theorem matrix_eq_lem_1860 {v : IsPolynomialRingsEqPred490 n K} (h : ∀ j, Z R k (v j)) : MatrixLinearNs2774 R (k + 2) (ad L K v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using sum_eq_lem_42 g s.1 h fun j => matrix_linear_eq_lem_9860 g s j x y
theorem matrix_linear_eq_lem_3686 : MatrixLinearNs2774 R 3 (matrix_linear_mem_lem_2370 L K) := fun u v => by
  simpa [matrix_linear_mem_lem_2370, trace, mul_apply] using Z.core_arithmetic_prop_lem_8 (s := univ) ((card_fin n).trans_le s.1) fun x => sum_eq_lem_42 (K := K) (k := 0) g s.1 (matrix_linear_eq_lem_9860 g s u x) (matrix_linear_eq_lem_9860 g s v · x)
end

theorem matrix_linear_le_lem_1822 {n : ℕ} {M : CoreArithmeticNs1920 n ℝ} (h : M.PosDef) (x : IsPolynomialRingsEqPred490 n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
theorem abs_le_lem_1932 {m R : ℕ} (g : ContainsSpecialLinear R) (l : m ≤ R) {Q b : CoreArithmeticNs1920 m ℝ} (h : Q.PosDef) (p : MatrixLinearNs2774 R 20 Q) (r : MatrixLinearNs2774 R 20 b) :
    ∃ C : ℕ, C ≤ A 1 R ∧ ∀ u, |u ⬝ᵥ b *ᵥ u| ≤ C * (u ⬝ᵥ Q *ᵥ u) := by
  have matrixLinearDef_184 : ∀ x : ℝ, Z R 24 x → |x| ≤ (tensorPower^[96] R + 1 : ℕ) := fun x e => by
    rw [Nat.cast_succ, ← Real.norm_eq_abs, ← Complex.norm_real]
    exact (_root_.PureShimuraBounds.K.MatrixLinearNs2644.norm_le_lem_130 _ _ (_root_.PureShimuraBounds.K.MatrixLinearNs2644.coeff_ne_zero_lem_18 Complex.ofRealHom e)).1
  have t := IsCoreArithmeticEqPred2 g 96
  have l' := l.trans (polynomial_rings_le_lem_384 96 R)
  refine ⟨(tensorPower^[96] R + 1) ^ 4, (artin_galois_le_of_nat_deg_lem (x := tensorPower^[96] R) (by omega) (by omega)).trans
    ((Function.iterate_succ_apply' _ _ _).ge.trans (mvpoly_poly_le_lem_174 g (k := 97))), fun u => ?_⟩
  have q0 : 0 ≤ u ⬝ᵥ Q *ᵥ u := h.posSemidef.dotProduct_mulVec_nonneg u
  have k := fun i => (matrix_linear_le_lem_1822 h u i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (matrixLinearDef_184 _ (p.core_arithmetic_eq_lem_90 g l i i))) q0)
  replace r := fun i j => matrixLinearDef_184 _ ((r i j).up (k := 24))
  replace l' : (m : ℝ) ≤ (tensorPower^[96] R + 1 : ℕ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_pow]
  have MatrixLinearNs2180 : (0 : ℝ) ≤ (tensorPower^[96] R + 1 : ℕ) := Nat.cast_nonneg _
  clear matrixLinearDef_184 t p
  generalize ((tensorPower^[96] R + 1 : ℕ) : ℝ) = T, u ⬝ᵥ Q *ᵥ u = S at *
  have s : ∀ (f : Fin m → ℝ) (c : ℝ), 0 ≤ c → (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ T * c := fun f c c0 e =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => e i).trans (by
      rw [card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right l' c0))
  refine (s _ (T * (T * (T * S))) (by positivity) fun i => ?_).trans_eq (by ring)
  rw [mulVec, dotProduct, mul_sum]
  refine s _ _ (by positivity) fun j => ?_
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul (r i j) (abs_le.2 ⟨by linarith [k i, k j, sq_nonneg (u i + u j), add_sq (u i) (u j)],
    by linarith [k i, k j, sq_nonneg (u i - u j), sub_sq (u i) (u j)]⟩) (abs_nonneg _) MatrixLinearNs2180
theorem sum_dvd_lem_14 {b : ℕ} (A : CoreArithmeticNs1920 b ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem matrixMatrixDef_4 {n m : ℕ} {ρ B : Fin n → CoreArithmeticNs1920 m ℚ} (h : ∑ k, ρ k * B k = 1) : ∑ k, ρ k * ((ρ k)ᵀ * (∑ k, ρ k * (ρ k)ᵀ)⁻¹) = 1 := by
  simp only [← Matrix.mul_assoc]
  rw [← sum_mul]
  refine mul_nonsing_inv _ (Ne.isUnit fun z => ?_)
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have := congrArg (v ⬝ᵥ ·) e
  simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_zero, mulVec_transpose, dotProduct_mulVec] at this
  have k := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ => mul_self_nonneg ((v ᵥ* ρ k) j)).1 this
  refine v0 ((vecMul_one v).symm.trans ?_)
  rw [← h, vecMul_sum]
  exact sum_eq_zero fun j m => by rw [← vecMul_vecMul, dotProduct_self_eq_zero.1 (k j m), zero_vecMul]

variable [Sc] {D : PolynomialRingsNs280} {m : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem abelian_heights_le_lem_14 (M : ℕ) : CoreArithmeticNs3752.ArtinGaloisNs1958 (CoreArithmeticNs3752.CoreArithmeticNs3798 M) (CoreArithmeticNs3752.CoreArithmeticNs3798 ((M.factorial + 1 + (M + 1) * M) * 20 + (M + M + M + M * M * M.factorial ^ 2 * M * M))) 99 :=
  inferInstance
theorem den (ψ a y z t e) {B : Fin D.n → CoreArithmeticNs1920 m ℚ} (h : ∑ k, ρ k * B k = 1) : CoreArithmeticNs3752.WittSubspaceNs304 (MatrixLinearNs2588 ρ ψ a y z t e) 3 CoreArithmeticNs3752.CoreArithmeticNs3798 fun N : ℕ => ∃ B : Fin D.n → CoreArithmeticNs1920 m ℚ, ∑ k, ρ k * B k = 1 ∧
    (((∀ k u v, (ρ k u v).den ∣ N.factorial) ∧ ∀ k u v, (B k u v).den ∣ N.factorial) ∧ (∀ k u v, (e k u v).den ∣ N.factorial) ∧
      ∀ u v, (ψ u v).den ∣ N.factorial) ∧ (∀ u v, (ψ⁻¹ u v).den ∣ N.factorial) ∧ (∀ u v, (a u v).den ∣ N.factorial) ∧
        ∀ u v, ((matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ u v).den ∣ N.factorial :=
  .abelianHeightsDef_120 (j := 1) (((((eventually_all.2 fun k => sum_dvd_lem_14 (ρ k)).and (eventually_all.2 fun k => sum_dvd_lem_14 (B k))).and
    ((eventually_all.2 fun k => sum_dvd_lem_14 (e k)).and (sum_dvd_lem_14 ψ))).and ((sum_dvd_lem_14 ψ⁻¹).and ((sum_dvd_lem_14 a).and (sum_dvd_lem_14 (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹)))).exists.imp
      fun _ k => ⟨B, h, k⟩) fun R g s => by
    have d := (artin_galois_iff_lem_370.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have o : ∀ {n} {M : CoreArithmeticNs1920 n ℚ}, MatrixLinearNs2774 R 9 M → ∀ u v, (M u v).den ∣ (A 1 R).factorial := fun h u v =>
      Nat.dvd_factorial (Rat.den_pos _) (core_arithmetic_prop_of_sum_lem_68 (polynomial_rings_le_lem_1476 (h u v) (mvpoly_poly_le_lem_174 g))).2
    have q : ∀ {M : CoreArithmeticNs1920 m ℚ}, (CoreArithmeticNs3752.CoreArithmeticNs3798 M).p R → MatrixLinearNs2774 R 0 M := fun h u v => poly_coeff_nat_deg_eq_lem (h u v)
    have r := fun k => q (s.2.2.1 k)
    have r' : ∀ k, MatrixLinearNs2774 R 0 (ρ k)ᵀ := fun k u v => r k v u
    exact ⟨_, le_rfl, _, matrixMatrixDef_4 h, ⟨⟨fun k => o (r k).up, fun k => o (MatrixLinearNs2774.mul g l (r' k).up ((MatrixLinearNs2774.core_arithmetic_prop_lem_8 ((card_fin _).trans_le d.1) fun k =>
      (r k).mul g l (r' k)).core_arithmetic_eq_lem_90 g l))⟩, fun k => o (q (s.2.2.2.2.2.2 k)).up, o (q s.2.2.2.1).up⟩, o ((q s.2.2.2.1).core_arithmetic_eq_lem_90 g l).up,
      o (q s.2.2.2.2.1).up, o ((matrix_linear_eq_lem_3686 g d).core_arithmetic_eq_lem_90 g d.1).up⟩
theorem abs_le_lem_1658 (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ a z t e) (h : y ∈ D.X) : CoreArithmeticNs3752.WittSubspaceNs304 (MatrixLinearNs2588 ρ ψ a y z t e) 3 CoreArithmeticNs3752.CoreArithmeticNs3798 fun C : ℕ => ∀ u,
    |u ⬝ᵥ (of fun k l => (artin_galois_iff_lem_86 (ρ k) * artin_galois_iff_lem_86 (ρ l)).trace) *ᵥ u| ≤ C * (u ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ u) :=
  .abelianHeightsDef_120 (j := 1) (matrix_linear_eq_lem_10708 (MatrixLinearNs2372.CoreArithmeticNs4000.sum_le_of_matrix_lem_58 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h)) _) fun R g s => by
    have d := (artin_galois_iff_lem_370.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have u := matrix_eq_lem_1860 (k := 0) g d s.1.2.1
    refine abs_le_lem_1932 g d.1 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h) ?_ fun k j => Z.up (Z.core_arithmetic_prop_lem_8 ((card_fin _).trans_le l) fun i =>
      MatrixLinearNs2774.mul (k := 0) g l (matrix_linear_eq_zero_lem_680 (s.2.2.1 k)) (matrix_linear_eq_zero_lem_680 (s.2.2.1 j)) i i)
    have := MatrixLinearNs2774.smul g (sumDef_8 g (z := -1) (by simp)) (MatrixLinearNs2774.mul g d.1 ((matrix_linear_eq_lem_3686 g d).up (k := 6)) ((MatrixLinearNs2774.mvpoly_poly_eq_lem g).add g
      (MatrixLinearNs2774.smul g (sumDef_8 g (z := 2) (by simp)) (u.mul g d.1 u))))
    rw [Int.cast_neg, Int.cast_one, neg_one_smul, Int.cast_ofNat, ← sq] at this
    exact this.up
theorem abs_le_lem_2450 (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ a y z t e) : CoreArithmeticNs3752.WittSubspaceNs304 (MatrixLinearNs2588 ρ ψ a y z t e) 3 CoreArithmeticNs3752.CoreArithmeticNs3798 fun C : ℕ => ∀ u,
    |u ⬝ᵥ (artin_galois_iff_lem_86 a * artin_galois_iff_lem_86 a) *ᵥ u| ≤ C * (u ⬝ᵥ (1 : CoreArithmeticNs1920 m ℝ) *ᵥ u) :=
  .abelianHeightsDef_120 (j := 1) (matrix_linear_eq_lem_10708 (MatrixLinearNs2372.CoreArithmeticNs4000.sum_le_of_matrix_lem_58 .one) _) fun _ g s =>
    abs_le_lem_1932 g s.2.1 .one (MatrixLinearNs2774.mvpoly_poly_eq_lem g) (MatrixLinearNs2774.mul (k := 18) g s.2.1 (matrix_linear_eq_zero_lem_680 s.2.2.2.2.1) (matrix_linear_eq_zero_lem_680 s.2.2.2.2.1))
theorem submoduleMatrixMatrixDef_2 (p : Pair D m ρ ψ a z t e) (hy : y ∈ D.X) (f : ∀ i, coreArithmeticDef_224 (t i) y = y) : CoreArithmeticNs3752.WittSubspaceNs304 (MatrixLinearNs2588 ρ ψ a y z t e) 3 CoreArithmeticNs3752.CoreArithmeticNs3798 fun q : ℚ => 0 < q ∧
    ∀ i, ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v → (combinatoricsGraphDef_26 ρ v ^ 2 * artin_galois_iff_lem_86 (e i)).trace = q * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) :=
  .abelianHeightsDef_120 (j := 1) (matrix_linear_lt_lem_138 p hy f) fun R g s => by
    by_cases o : ∀ i, ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v → v = 0
    · have := one_le_two.trans ((IsCoreArithmeticEqPred2 g 0).trans (mvpoly_poly_le_lem_174 g))
      exact ⟨1, ⟨this, this⟩, one_pos, fun i v a b => by simp [o i v a b, combinatoricsGraphDef_26]⟩
    push Not at o
    obtain ⟨i, _, ⟨w, rfl⟩, matrix_linear_eq_lem_4104, c0⟩ := o
    refine (matrix_linear_lt_lem_138 p hy f).imp fun q h => ⟨core_arithmetic_prop_of_sum_lem_68 ?_, h⟩
    have d := (artin_galois_iff_lem_370.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have c : artin_galois_iff_lem_86 (t i) * ad D.L ℝ y = ad D.L ℝ y * artin_galois_iff_lem_86 (t i) :=
      (submodule_abs_mem_lem_16 (p.inv i).1.2.2 y).trans (congrArg (ad D.L ℝ · * _) (f i))
    have tt : artin_galois_iff_lem_86 (t i) * artin_galois_iff_lem_86 (t i) = 1 := ((Rat.castHom ℝ).mapMatrix.map_mul _ _).symm.trans (by rw [(p.inv i).2.1, map_one])
    have IsMatrixLinearExistsPred624 := MatrixLinearNs2774.mul g d.1 (matrix_eq_lem_1860 (k := 0) g d s.1.2.1) ((MatrixLinearNs2774.mvpoly_poly_eq_lem g).add g (matrix_linear_eq_zero_lem_680 (s.1.2.2 i)))
    have fx : artin_galois_iff_lem_86 (t i) * (ad D.L ℝ y * (1 + artin_galois_iff_lem_86 (t i))) = ad D.L ℝ y * (1 + artin_galois_iff_lem_86 (t i)) := by
      rw [← mul_assoc, c, mul_assoc, mul_add, mul_one, tt, add_comm]
    obtain ⟨k, n⟩ : ∃ k, (ad D.L ℝ y * (1 + artin_galois_iff_lem_86 (t i))) *ᵥ Pi.single k 1 ≠ 0 := by
      by_contra! z
      have := congrArg (· *ᵥ w) (show ad D.L ℝ y * (1 + artin_galois_iff_lem_86 (t i)) = 0 from Matrix.ext fun u v =>
        congrFun ((mulVec_single_one _ v).symm.trans (z v)) u)
      simp only [mul_add, mul_one, ← c, add_mulVec, ← mulVec_mulVec, zero_mulVec] at this
      exact c0 (funext fun j => add_self_eq_zero.1 (congrFun ((congrArg (ad D.L ℝ y *ᵥ w + ·) matrix_linear_eq_lem_4104.symm).trans this) j))
    have mv : (ad D.L ℝ y * (1 + artin_galois_iff_lem_86 (t i))) *ᵥ Pi.single k 1 ∈ D.pp y := ⟨_, (mulVecLin_apply _ _).trans (mulVec_mulVec _ _ _)⟩
    have artinGaloisDef_98 : ∀ j, Z R 4 (((ad D.L ℝ y * (1 + artin_galois_iff_lem_86 (t i))) *ᵥ Pi.single k 1) j) := fun j => by rw [mulVec_single_one]; exact IsMatrixLinearExistsPred624 j k
    have e1 := h.2 i _ mv ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) fx))
    generalize (ad D.L ℝ y * (1 + artin_galois_iff_lem_86 (t i))) *ᵥ Pi.single k 1 = v at n mv artinGaloisDef_98 e1
    have linear_recurrence_eq_lem_476 : v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v ≠ 0 := (matrix_linear_iff_lem_772 ((submodule_iff_lem_126 hy).1 mv) v).symm.trans_ne ((WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).dotProduct_mulVec_pos n).ne'
    have card_iff_lem_18 : MatrixLinearNs2774 R 6 (combinatoricsGraphDef_26 ρ v) := MatrixLinearNs2774.core_arithmetic_prop_lem_8 ((card_fin _).trans_le d.1) fun j => MatrixLinearNs2774.smul g (artinGaloisDef_98 j) (matrix_linear_eq_zero_lem_680 (s.2.2.1 j))
    have matrix_linear_mem_lem_1776 : Z R 11 (combinatoricsGraphDef_26 ρ v ^ 2 * artin_galois_iff_lem_86 (e i)).trace := sq (combinatoricsGraphDef_26 ρ v) ▸ Z.core_arithmetic_prop_lem_8 ((card_fin _).trans_le l) fun j =>
      MatrixLinearNs2774.mul g l (card_iff_lem_18.mul g l card_iff_lem_18) (matrix_linear_eq_zero_lem_680 (s.2.2.2.2.2.2 i)) j j
    have matrix_linear_ne_zero_lem_38 : Z R 11 (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := Z.up (sum_eq_lem_42 (k := 6) g d.1 (fun j => (artinGaloisDef_98 j).up) fun j =>
      sum_eq_lem_42 g d.1 (fun u => (matrix_linear_eq_lem_3686 g d j u).up) artinGaloisDef_98)
    obtain ⟨P, p0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := polynomial_rings_le_lem_1476 (matrix_linear_mem_lem_1776.mul g (poly_coeff_nat_deg_ne_zero_lem matrix_linear_ne_zero_lem_38)) (mvpoly_poly_le_lem_174 g)
    rw [e1, mul_inv_cancel_right₀ linear_recurrence_eq_lem_476] at core_arithmetic_ne_zero_lem_70
    exact ⟨P, p0, p1, p2, (Rat.castHom ℝ).injective (((Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).symm.trans core_arithmetic_ne_zero_lem_70).trans
      (map_zero _).symm)⟩
open CoreArithmeticNs3752 (ArtinGaloisNs1958 MatrixLinearNs2282) in
theorem fin {n N submoduleDef_248 matrix_deriv_coeff_eq_lem C₁ C₂ i j j' k : ℕ} {matrix_linear_le_lem_368 : Fin 2 → ℕ} (bN : ArtinGaloisNs1958 (MatrixLinearNs2588 ρ ψ a y z t e) (CoreArithmeticNs3752.CoreArithmeticNs3798 N) 3) (mvpoly_poly_eq_lem_1986 : ArtinGaloisNs1958 (MatrixLinearNs2588 ρ ψ a y z t e) (CoreArithmeticNs3752.CoreArithmeticNs3798 C₁) 3)
    (polynomial_rings_eq_lem_4406 : ArtinGaloisNs1958 (MatrixLinearNs2588 ρ ψ a y z t e) (CoreArithmeticNs3752.CoreArithmeticNs3798 C₂) 3) (combinatoricsGraphDef_40 : ArtinGaloisNs1958 ((CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 .top) (CoreArithmeticNs3752.CoreArithmeticNs3798 submoduleDef_248) i) (poly_prop_of_coeff_lem_4 : ArtinGaloisNs1958 (CoreArithmeticNs3752.CoreArithmeticNs3798 (n * n)) (CoreArithmeticNs3752.CoreArithmeticNs3798 matrix_deriv_coeff_eq_lem) j)
    (mvpolyPolyDef_504 : ∀ u, ArtinGaloisNs1958 ((CoreArithmeticNs3752.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (CoreArithmeticNs3752.CoreArithmeticNs3798 (t u))) (CoreArithmeticNs3752.CoreArithmeticNs3798 (matrix_linear_le_lem_368 u)) j') (l : 99 + (i + j + j' + 3) ≤ k) :
    ArtinGaloisNs1958 ((MatrixLinearNs2588 ρ ψ a y z t e).core_arithmetic_eq_lem_264 (CoreArithmeticNs3752.CoreArithmeticNs3798 n))
      (CoreArithmeticNs3752.CoreArithmeticNs3798 ((N.factorial + 1 + (submoduleDef_248 + 1) * matrix_deriv_coeff_eq_lem) * 20 + (matrix_linear_le_lem_368 0 + matrix_linear_le_lem_368 1 + C₁ + n * n * N.factorial ^ 2 * C₂ * m))) k := ⟨fun R s => by
  have u : ∀ {x h : ℕ}, x ≤ MatrixLinearNs2282 h R → h ≤ i + j + j' + 3 → x ≤ MatrixLinearNs2282 (i + j + j' + 3) R := fun p q => p.trans (CoreArithmeticNs3752.mono_eq_lem_126 q le_rfl)
  have h1 := u (bN.le R s.1) (by omega)
  have h2 := u (mvpoly_poly_eq_lem_1986.le R s.1) (by omega)
  have h3 := u (polynomial_rings_eq_lem_4406.le R s.1) (by omega)
  have h4 := u (combinatoricsGraphDef_40.le R ⟨s.2, trivial⟩) (by omega)
  have h5 := u (le_trans (poly_prop_of_coeff_lem_4.le _ (((Nat.mul_le_mul s.2 s.2).trans (CoreArithmeticNs3752.tensorPower R).2.1).trans (CoreArithmeticNs3752.matrix_linear_mem_of_mvpoly_poly_lem_134 R).1)) (CoreArithmeticNs3752.inj_eq_lem_186 j 1 R).ge) (by omega)
  have core_arithmetic_eq_lem_23628 := fun v => u ((mvpolyPolyDef_504 v).le R ⟨s.1.1.1.1, s.1.1.2.2 v⟩) (by omega)
  have h7 := u (h := 0) s.2 (by omega)
  have h_dvd_hyp_98 := u (h := 0) s.1.2.1 (by omega)
  refine le_trans ?_ ((CoreArithmeticNs3752.inj_eq_lem_186 _ _ R).ge.trans (CoreArithmeticNs3752.mono_eq_lem_126 l le_rfl))
  generalize MatrixLinearNs2282 (i + j + j' + 3) R = M at h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98
  refine le_trans ?_ ((abelian_heights_le_lem_14 M).le M le_rfl)
  have := Nat.factorial_le h1
  have := core_arithmetic_eq_lem_23628 0
  have := core_arithmetic_eq_lem_23628 1
  show _ ≤ _
  gcongr⟩

end PureShimuraBounds.W.PolynomialRingsNs226

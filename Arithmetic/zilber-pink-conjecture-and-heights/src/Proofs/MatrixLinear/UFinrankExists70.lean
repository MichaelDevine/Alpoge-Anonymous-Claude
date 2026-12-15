import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.CoreArithmetic.LDerivEqCont
import Proofs.ArtinGalois.TopCoreArithmeticNs2402

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix Module PureShimura.L NormedSpace
variable {n m k : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {L'' : MatrixMatrixSumStruct k}

theorem finrank_exists_lem_70 {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] V)
    (a : ∀ x y, B x y = -B y x) (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) :
    ∃ (L : MatrixMatrixSumStruct (finrank ℚ V)) (e : V ≃ₗ[ℚ] IsPolynomialRingsEqPred490 (finrank ℚ V) ℚ), ∀ x y, e (B x y) = ad L ℚ (e x) *ᵥ e y := by
  let b₀ := finBasis ℚ V
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin (finrank ℚ V) × Fin (finrank ℚ V) × Fin (finrank ℚ V) => b₀.repr (B (b₀ p.1) (b₀ p.2.2)) p.2.1)
  have d0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hd)
  choose c hc using h
  let b := b₀.isUnitSMul fun _ => d0.isUnit
  have hb : ∀ i, b i = (d : ℚ) • b₀ i := fun i => b₀.isUnitSMul_apply _ i
  let Φ : V →ₗ[ℚ] CoreArithmeticNs1920 (finrank ℚ V) ℚ := (LinearMap.toMatrix b b).toLinearMap ∘ₗ B
  have core_arithmetic_eq_lem_15176 : ∀ x y, Φ x *ᵥ b.equivFun y = b.equivFun (B x y) := fun x y => LinearMap.toMatrix_mulVec_repr b b (B x) y
  have e : ∀ i j, B (b i) (b j) = ∑ k, (c (i, k, j) : ℚ) • b k := fun i j => by
    have : ∀ k, (c (i, k, j) : ℚ) = d * b₀.repr (B (b₀ i) (b₀ j)) k := fun k => (hc (i, k, j)).trans (zsmul_eq_mul _ _)
    simp only [hb, this, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← b₀.sum_repr (B (b₀ i) (b₀ j))]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have r : ∀ i j k, (c (i, k, j) : ℚ) = b.repr (B (b i) (b j)) k := fun i j k => by rw [e, b.repr_sum_self]
  have p : ∀ i, (of fun k j => c (i, k, j)).map (Int.cast : ℤ → ℚ) = Φ (b i) := fun i => Matrix.ext fun k j =>
    (r i j k).trans (LinearMap.toMatrix_apply b b (B (b i)) k j).symm
  refine ⟨⟨fun i => of fun k j => c (i, k, j), fun i j k => Int.cast_injective (α := ℚ) ?_, fun i i' => ?_⟩, b.equivFun,
    fun x y => ?_⟩
  · simp only [of_apply, Int.cast_neg, r]
    rw [a]; simp
  · refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    let F := (Int.castRingHom ℚ).mapMatrix (m := Fin (finrank ℚ V))
    have p' : ∀ i, F (of fun k j => c (i, k, j)) = Φ (b i) := p
    change F _ = F _
    simp only [map_sub, map_mul, map_sum, map_zsmul, p', of_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [← map_smul]
    rw [← map_sum, ← e]
    refine ext_of_mulVec_single fun l => ?_
    obtain ⟨z, hz⟩ := b.equivFun.surjective (Pi.single l 1)
    rw [← hz, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, ← map_sub, j]
  · rw [← core_arithmetic_eq_lem_15176, ad]
    simp only [p, ← map_smul]
    rw [← map_sum, b.sum_equivFun]

theorem polynomial_rings_ne_zero_of_matrix_abs_lem : IsArtinGaloisExistsPred476 := fun 𝔤 _ _ _ =>
  ⟨_, finrank_exists_lem_70 (LinearMap.mk₂ ℚ (fun x y : 𝔤 => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul) (fun x y => (lie_skew x y).symm)
    fun x y z => (lie_lie x y z).symm⟩

section
variable (R : Type) [Field R] [CharZero R]
def mvpolyPolyMvpolyDef_106 {a b : Type} (α : Matrix a b ℚ) : Matrix a b R := α.map (Rat.cast : ℚ → R)
def polynomialRingsDef_1212 (x : IsPolynomialRingsEqPred490 n ℚ) : IsPolynomialRingsEqPred490 n R := fun i => x i
variable {R}
theorem matrix_eq_lem_2100 (α : Matrix (Fin k) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) : mvpolyPolyMvpolyDef_106 R (α * β) = mvpolyPolyMvpolyDef_106 R α * mvpolyPolyMvpolyDef_106 R β :=
  Matrix.map_mul (f := Rat.castHom R)
theorem matrix_eq_lem_1778 : mvpolyPolyMvpolyDef_106 R (1 : CoreArithmeticNs1920 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_sum_eq_zero_lem_10 : mvpolyPolyMvpolyDef_106 R (0 : Matrix (Fin m) (Fin n) ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem matrix_sum_eq_lem_100 {ι : Type} [Fintype ι] (f : ι → Matrix (Fin m) (Fin n) ℚ) : mvpolyPolyMvpolyDef_106 R (∑ i, f i) = ∑ i, mvpolyPolyMvpolyDef_106 R (f i) :=
  Matrix.ext fun a b => by simp [mvpolyPolyMvpolyDef_106, Matrix.sum_apply]
theorem matrix_linear_eq_of_matrix_lem_294 (α : Matrix (Fin m) (Fin n) ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : mvpolyPolyMvpolyDef_106 R α *ᵥ polynomialRingsDef_1212 R x = polynomialRingsDef_1212 R (α *ᵥ x) :=
  funext fun i => by simp [mvpolyPolyMvpolyDef_106, polynomialRingsDef_1212, mulVec, dotProduct]
theorem matrix_eq_lem_2538 (x : IsPolynomialRingsEqPred490 n ℚ) : ad L R (polynomialRingsDef_1212 R x) = mvpolyPolyMvpolyDef_106 R (ad L ℚ x) := Matrix.ext fun i j => by simp [ad, mvpolyPolyMvpolyDef_106, polynomialRingsDef_1212, Matrix.sum_apply]
theorem gen {a b c : ℕ} {A : Matrix (Fin a) (Fin n) ℚ} {B : Matrix (Fin n) (Fin b) ℚ} {S : Matrix (Fin n) (Fin c) ℚ}
    {A' : Matrix (Fin a) (Fin m) ℚ} {B' : Matrix (Fin m) (Fin b) ℚ} {S' : Matrix (Fin m) (Fin c) ℚ}
    (h : ∀ x, A * ad L ℚ (S *ᵥ x) * B = A' * ad L' ℚ (S' *ᵥ x) * B') (y : IsPolynomialRingsEqPred490 c R) :
    mvpolyPolyMvpolyDef_106 R A * ad L R (mvpolyPolyMvpolyDef_106 R S *ᵥ y) * mvpolyPolyMvpolyDef_106 R B = mvpolyPolyMvpolyDef_106 R A' * ad L' R (mvpolyPolyMvpolyDef_106 R S' *ᵥ y) * mvpolyPolyMvpolyDef_106 R B' := by
  induction ((matrix_linear_mem_of_submodule_lem_112 (U := ⊤)).2 fun _ => trivial : y ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    have := congrArg (mvpolyPolyMvpolyDef_106 R) (h x)
    simp only [matrix_eq_lem_2100, ← matrix_eq_lem_2538, ← matrix_linear_eq_of_matrix_lem_294] at this
    exact this
  | zero => simp [sum_eq_zero_lem_176]
  | add x z _ _ a b => simp only [mulVec_add, matrix_linear_eq_lem_7480, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => simp only [mulVec_smul, matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, a]

variable (L L') in
def MatrixLinearNs2806 {R : Type} [CommRing R] (α : Matrix (Fin m) (Fin n) R) : Prop := ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α
variable (R) in
theorem MatrixLinearNs2806.matrix_det_eq_lem_2 {α : Matrix (Fin m) (Fin n) ℚ} (h : MatrixLinearNs2806 L L' α) : MatrixLinearNs2806 L L' (mvpolyPolyMvpolyDef_106 R α) := fun y => by
  simpa only [matrix_eq_lem_1778, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
    gen (R := R) (L := L) (L' := L') (A := α) (S := 1) (B := 1) (A' := 1) (S' := α) (B' := α) (fun x => by simpa using h x) y
omit [CharZero R] in
theorem MatrixLinearNs2806.matrix_linear_le_of_matrix_lem_2 {α : Matrix (Fin m) (Fin n) R} (h : MatrixLinearNs2806 L L' α) (x y) : α *ᵥ ad L R x *ᵥ y = ad L' R (α *ᵥ x) *ᵥ α *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
omit [CharZero R] in
theorem MatrixLinearNs2806.mul {α : Matrix (Fin m) (Fin n) R} {β : Matrix (Fin k) (Fin m) R} (h : MatrixLinearNs2806 L L' α) (h' : MatrixLinearNs2806 L' L'' β) :
    MatrixLinearNs2806 L L'' (β * α) := fun x => by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc, mulVec_mulVec]

variable (L L') in
structure CoreArithmeticNs3798 {R : Type} [CommRing R] (ι : Matrix (Fin n) (Fin m) R) (π : Matrix (Fin m) (Fin n) R) : Prop where
  one : π * ι = 1
  inc : ∀ a, ad L R (ι *ᵥ a) = ι * ad L' R a * π
  matrix_linear_iff_of_submodule_lem_24 : MatrixLinearNs2806 L L' π
variable (R) in
theorem CoreArithmeticNs3798.matrix_det_eq_lem_2 {ι : Matrix (Fin n) (Fin m) ℚ} {π} (h : CoreArithmeticNs3798 L L' ι π) : CoreArithmeticNs3798 L L' (mvpolyPolyMvpolyDef_106 R ι) (mvpolyPolyMvpolyDef_106 R π) :=
  ⟨by rw [← matrix_eq_lem_2100, h.one, matrix_eq_lem_1778], fun y => by
    simpa only [matrix_eq_lem_1778, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
      gen (R := R) (L := L) (L' := L') (A := 1) (S := ι) (B := 1) (A' := ι) (S' := 1) (B' := π) (fun x => by simpa using h.inc x) y,
    h.matrix_linear_iff_of_submodule_lem_24.matrix_det_eq_lem_2 R⟩
end

namespace CoreArithmeticNs3798
variable {R : Type} [Field R] {ι : Matrix (Fin n) (Fin m) R} {π : Matrix (Fin m) (Fin n) R} (h : CoreArithmeticNs3798 L L' ι π)
include h
theorem coreArithmeticDef_34 (a) : π *ᵥ ι *ᵥ a = a := by rw [mulVec_mulVec, h.one, one_mulVec]
theorem logHeightFinrankDef_2 : MatrixLinearNs2806 L' L ι := fun a => by rw [h.inc, Matrix.mul_assoc, h.one, Matrix.mul_one]
theorem polynomial_rings_eq_lem_3548 (x) : ad L R x * ι = ι * ad L' R (π *ᵥ x) := ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, matrix_eq_lem_1910, h.inc, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910, mulVec_neg, neg_neg, mulVec_mulVec]
theorem coreArithmeticDef_26 : ιᵀ * matrix_linear_mem_lem_2370 L R = matrix_linear_mem_lem_2370 L' R * π := by
  have : ∀ u v, u ⬝ᵥ (ιᵀ * matrix_linear_mem_lem_2370 L R) *ᵥ v = u ⬝ᵥ (matrix_linear_mem_lem_2370 L' R * π) *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_linear_eq_lem_12614, ← mulVec_mulVec, matrix_linear_eq_lem_12614, h.inc, Matrix.mul_assoc,
      h.matrix_linear_iff_of_submodule_lem_24, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.one, Matrix.one_mul]
  exact Matrix.ext fun i j => by simpa using this (Pi.single i 1) (Pi.single j 1)
theorem tensorPower (x) (s : ℕ) : π * ad L R x ^ s = ad L' R (π *ᵥ x) ^ s * π := by
  induction s with
  | zero => simp
  | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h.matrix_linear_iff_of_submodule_lem_24, pow_succ, Matrix.mul_assoc]
theorem matrixMatrixDef_250 (x) : ιᵀ * -(matrix_linear_mem_lem_2370 L R * matrixDef_210 L x) = -(matrix_linear_mem_lem_2370 L' R * matrixDef_210 L' (π *ᵥ x)) * π := by
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h.coreArithmeticDef_26, Matrix.mul_assoc, Matrix.mul_assoc, matrixDef_210, matrixDef_210, Matrix.mul_add π,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h.tensorPower, Matrix.mul_one, Matrix.one_mul]
end CoreArithmeticNs3798

theorem CoreArithmeticNs3798.IsConvexMeasureExistsPred2 {ι : Matrix (Fin n) (Fin m) ℝ} {π} (h : CoreArithmeticNs3798 L L' ι π) {y : IsPolynomialRingsEqPred490 n ℝ} (a : y ∈ matrix_linear_nonempty_lem_12 L) : π *ᵥ y ∈ matrix_linear_nonempty_lem_12 L' := by
  refine ⟨?_, ?_⟩
  · have := congrArg (· * ι) (h.tensorPower y 3)
    simp only [a.1, Matrix.mul_neg, h.matrix_linear_iff_of_submodule_lem_24 y, Matrix.neg_mul, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
    exact this.symm
  · have := a.2.conjTranspose_mul_mul_same (B := ι) (Function.LeftInverse.injective h.coreArithmeticDef_34)
    change (ιᵀ * -(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y) * ι).PosDef at this
    rwa [h.matrixMatrixDef_250, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
theorem matrix_linear_mem_of_matrix_sum_lem {κ : Type} [Fintype κ] {m : κ → ℕ} {L' : ∀ j, MatrixMatrixSumStruct (m j)} {ι : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ}
    {π : ∀ j, Matrix (Fin (m j)) (Fin n) ℝ} (h : ∀ j, CoreArithmeticNs3798 L (L' j) (ι j) (π j)) (e : ∑ j, ι j * π j = 1) {y : IsPolynomialRingsEqPred490 n ℝ}
    (a : ∀ j, π j *ᵥ y ∈ matrix_linear_nonempty_lem_12 (L' j)) : y ∈ matrix_linear_nonempty_lem_12 L := by
  refine ⟨?_, ?_⟩
  · rw [← one_mul (_ ^ 3), ← one_mul (-ad L ℝ y), ← e, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc, (h j).tensorPower, (a j).1, Matrix.mul_assoc, Matrix.mul_neg (π j), (h j).matrix_linear_iff_of_submodule_lem_24, Matrix.neg_mul]
  · have q : -(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y) = ∑ j, (π j)ᴴ * -(matrix_linear_mem_lem_2370 (L' j) ℝ * matrixDef_210 (L' j) (π j *ᵥ y)) * π j := by
      rw [← one_mul (-(matrix_linear_mem_lem_2370 L ℝ * _)), ← transpose_one, ← e, transpose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [transpose_mul, Matrix.mul_assoc, (h j).matrixMatrixDef_250, Matrix.mul_assoc]; rfl
    change (-(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y)).PosDef
    have s := fun j => (a j).2.posSemidef.conjTranspose_mul_mul_same (π j)
    rw [q, posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_sum _ fun j _ => s j).1, fun v v0 => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, π j *ᵥ v ≠ 0 := not_forall.1 fun z => v0 (by
      rw [← one_mulVec v, ← e, sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => by rw [← mulVec_mulVec, z, mulVec_zero])
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s i).dotProduct_mulVec_nonneg v) ⟨j, Finset.mem_univ j, ?_⟩
    have := (a j).2.dotProduct_mulVec_pos hj
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this

theorem artin_galois_mem_of_cont_lem {α : Matrix (Fin m) (Fin n) ℝ} (h : ∀ y ∈ matrix_linear_nonempty_lem_12 L, α *ᵥ y ∈ matrix_linear_nonempty_lem_12 L') {J y : IsPolynomialRingsEqPred490 n ℝ} (b : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J) :
    α *ᵥ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' (α *ᵥ J) :=
  (isPreconnected_connectedComponentIn.image α.mulVec (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
    ⟨J, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩), rfl⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact h u (connectedComponentIn_subset _ _ hu)) ⟨y, b, rfl⟩

open scoped Matrix.Norms.Operator in
theorem artin_galois_eq_of_matrix_lem_90 {φ : Matrix (Fin m) (Fin n) ℝ} {A : CoreArithmeticNs1920 n ℝ} {B : CoreArithmeticNs1920 m ℝ} (h : φ * A = B * φ) : φ * exp A = exp B * φ := by
  have p : ∀ s : ℕ, φ * A ^ s = B ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map (Matrix.addMonoidHomMulLeft φ) (continuous_const.matrix_mul continuous_id)
  have b := (exp_series_hasSum_exp' (𝕂 := ℝ) B).map (Matrix.addMonoidHomMulRight φ) (continuous_id.matrix_mul continuous_const)
  refine a.unique (b.congr_fun ?_)
  intro s
  simp [p]
theorem MatrixLinearNs2806.matrixLinearDef_510 (hc : Lie.IsFinrankClosedConvexExistsPred) {α : Matrix (Fin m) (Fin n) ℝ} (h : MatrixLinearNs2806 L L' α) {J y : IsPolynomialRingsEqPred490 n ℝ} (a : α *ᵥ J ∈ matrix_linear_nonempty_lem_12 L') (b : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J) :
    α *ᵥ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' (α *ᵥ J) := by
  obtain ⟨Y, -, -, rfl⟩ := (hc n L J (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩)).2.2.2.2.2.1 y b
  rw [mulVec_mulVec, artin_galois_eq_of_matrix_lem_90 (h Y), ← mulVec_mulVec]
  exact cont_mem_lem_18 _ (mem_connectedComponentIn a)
end PureShimura.Top.U

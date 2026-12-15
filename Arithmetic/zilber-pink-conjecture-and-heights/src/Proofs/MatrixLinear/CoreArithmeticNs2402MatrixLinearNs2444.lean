import Proofs.MatrixLinear.CoreArithmeticNs2402MatrixEq36
import Proofs.MatrixLinear.MatrixLinearNs1444Rep
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.CoreArithmeticNs2402
open Matrix Set PureShimura.MatrixLinearNs1452.MatrixLinearNs1444
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : CoreArithmeticNs632 n K} {g g' : CoreArithmeticNs1920 n K} {x y : IsPolynomialRingsEqPred490 n K} {d : Fin n → ℤ} {S S' S'' : Set ℤ}
variable (A) in
structure MatrixLinearNs2444 : Prop where
  alt : ∀ x y, A x *ᵥ y = -(A y *ᵥ x)
  matrix_linear_le_of_matrix_lem_2 : ∀ x y, A (A x *ᵥ y) = A x * A y - A y * A x
  nd : ∀ y, (∀ x, (A x * A y).trace = 0) → y = 0
variable (A) in
def MatrixLinearNs2814 (g : CoreArithmeticNs1920 n K) : Prop := ∀ x, g * A x = A (g *ᵥ x) * g
variable (A) in
def MatrixLinearNs556 : CoreArithmeticNs1920 n K := of fun a b => (A (Pi.single a 1) * A (Pi.single b 1)).trace
theorem sum_eq_lem_1748 (y : IsPolynomialRingsEqPred490 n K) : A y = ∑ i, y i • A (Pi.single i 1) := (congrArg A (pi_eq_sum_univ' y)).trans (by simp only [map_sum, map_smul])
theorem matrix_linear_eq_lem_11356 (y : IsPolynomialRingsEqPred490 n K) (a) : (MatrixLinearNs556 A *ᵥ y) a = (A (Pi.single a 1) * A y).trace := by
  rw [sum_eq_lem_1748 y, Finset.mul_sum, trace_sum]
  simp only [mul_smul_comm, trace_smul, smul_eq_mul, mul_comm (y _)]; rfl
theorem matrix_linear_iff_lem_1024 (x y : IsPolynomialRingsEqPred490 n K) : x ⬝ᵥ MatrixLinearNs556 A *ᵥ y = (A x * A y).trace := by
  rw [sum_eq_lem_1748 x, Finset.sum_mul, trace_sum]
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, ← matrix_linear_eq_lem_11356]; rfl
theorem MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (h : MatrixLinearNs2814 A g) (x y) : g *ᵥ A x *ᵥ y = A (g *ᵥ x) *ᵥ g *ᵥ y := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem MatrixLinearNs2814.mul (h : MatrixLinearNs2814 A g) (h' : MatrixLinearNs2814 A g') : MatrixLinearNs2814 A (g * g') := fun x => by rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem MatrixLinearNs2814.core_arithmetic_eq_lem_90 (h : MatrixLinearNs2814 A g) (e : g * g' = 1) : MatrixLinearNs2814 A g' := fun x => by
  have := h (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc (A x), ← this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem MatrixLinearNs2814.mvpoly_poly_eq_lem_4 (h : MatrixLinearNs2814 A g) (e : g * g' = 1) (x y) : (A x * A (g *ᵥ y)).trace = (A y * A (g' *ᵥ x)).trace := by
  rw [← mul_one (A (g *ᵥ y)), ← e, ← mul_assoc _ g, ← h, ← mul_assoc, trace_mul_comm, ← mul_assoc, h.core_arithmetic_eq_lem_90 e, mul_assoc, ← mul_assoc g',
    mul_eq_one_comm.1 e, one_mul, trace_mul_comm]
theorem MatrixLinearNs2814.witt_subspace_exists_lem_2 (h : MatrixLinearNs2814 A g) (e : g * g' = 1) {k : ℕ} (z : A x ^ k = 0) : A (g *ᵥ x) ^ k = 0 := by
  rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (h x) k).eq, z, mul_zero, zero_mul]
theorem MatrixLinearNs2814.cexp (h : MatrixLinearNs2814 A g) (e : g * g' = 1) (z : IsNilpotent (A x)) : g * exp (A x) = exp (A (g *ᵥ x)) * g := by
  obtain ⟨k, z⟩ := z
  rw [IsNilpotent.exp_eq_sum z, IsNilpotent.exp_eq_sum (h.witt_subspace_exists_lem_2 e z), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right (h x) i).eq]
theorem polynomial_rings_prop_lem_102 (h : ∀ i b, g *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (g *ᵥ Pi.single i 1) *ᵥ g *ᵥ Pi.single b 1) : MatrixLinearNs2814 A g := fun y => by
  conv_rhs => rw [pi_eq_sum_univ' y, mulVec_sum, map_sum, Finset.sum_mul]
  rw [sum_eq_lem_1748, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mulVec_smul, map_smul, mul_smul_comm, smul_mul_assoc, Matrix.ext_of_mulVec_single (M := g * A (Pi.single i 1))
      (N := A (g *ᵥ Pi.single i 1) * g) fun b => by rw [← mulVec_mulVec, h, mulVec_mulVec]]
section
variable (l : MatrixLinearNs2444 A)
include l
theorem MatrixLinearNs2444.tensor_liouville_prop_lem_2 : IsUnit (MatrixLinearNs556 A).det := isUnit_iff_ne_zero.2 fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  exact a (l.nd v fun x => by rw [← matrix_linear_iff_lem_1024, b, dotProduct_zero])
theorem MatrixLinearNs2444.rep (φ : IsPolynomialRingsEqPred490 n K →ₗ[K] K) : ∃ y, ∀ x, (A x * A y).trace = φ x := ⟨(MatrixLinearNs556 A)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [← matrix_linear_iff_lem_1024, mulVec_mulVec, mul_nonsing_inv _ l.tensor_liouville_prop_lem_2, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem MatrixLinearNs2444.inj (h : A y = 0) : y = 0 := l.nd y fun x => by rw [h, mul_zero, trace_zero]
theorem MatrixLinearNs2444.core_arithmetic_eq_lem_90 (x y z) : (A (A x *ᵥ y) * A z).trace = -(A y * A (A x *ᵥ z)).trace := by
  rw [l.matrix_linear_le_of_matrix_lem_2, l.matrix_linear_le_of_matrix_lem_2, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (A y) (A z)]
theorem MatrixLinearNs2444.tot_deg_ne_zero_lem_2 {δ : CoreArithmeticNs1920 n K} (h : ∀ x, A (δ *ᵥ x) = δ * A x - A x * δ) : ∃ y, δ = A y := by
  obtain ⟨y, e⟩ := l.rep (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ A)
  refine ⟨y, Matrix.ext_of_mulVec_single fun b => sub_eq_zero.1 (l.nd _ fun a => ?_)⟩
  have : _ = (A (A (Pi.single b 1) *ᵥ a) * δ).trace := e (A (Pi.single b 1) *ᵥ a)
  rw [l.matrix_linear_le_of_matrix_lem_2] at this
  rw [map_sub, h, l.matrix_linear_le_of_matrix_lem_2]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (A a) _ (A (Pi.single b 1))] at this ⊢
  exact sub_eq_zero.2 this.symm
theorem MatrixLinearNs2444.cont_measurable_norm_eq_lem (h : IsNilpotent (A x)) : ∃ z, A x *ᵥ A x *ᵥ z = x := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (A x * A x).mulVecLin) (x := x)
    (fun ⟨z, e⟩ => f ⟨z, (mulVec_mulVec _ _ _).trans e⟩) inferInstance
  obtain ⟨y, hy⟩ := l.rep φ
  have z : A x *ᵥ A x *ᵥ y = 0 := l.nd _ fun v => by
    have : φ ((A x * A x) *ᵥ v) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, l.core_arithmetic_eq_lem_90, l.core_arithmetic_eq_lem_90, neg_neg] at this
  refine p ?_
  rw [← hy, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (matrix_linear_eq_zero_lem_1668 K (Y := A (A x *ᵥ y)) h (by rw [l.matrix_linear_le_of_matrix_lem_2, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← l.matrix_linear_le_of_matrix_lem_2, z, map_zero])))).eq_zero
theorem MatrixLinearNs2444.matrix_linear_eq_lem_5150 (h : IsNilpotent (A x)) : MatrixLinearNs2814 A (exp (A x)) := fun y => by
  have n1 := (det_exists_lem_38 _ _).isNilpotent_add (matrix_linear_eq_lem_5414.witt_subspace_exists_lem_2 h) (matrix_linear_eq_lem_12936.witt_subspace_exists_lem_2 h)
  have c1 := (matrix_linear_eq_lem_11604 (A x) (A x)).add_right (matrix_linear_eq_lem_10508 (A x) (A x))
  have polynomial_rings_not_lem_24 := c1.isNilpotent_sub (combinatoricsGraphDef_230.witt_subspace_exists_lem_2 h) n1
  obtain ⟨c, e, f⟩ := sum_eq_lem_1124 polynomial_rings_not_lem_24
  have z : (matrixLinearDef_444 (A x) - (matrix_linear_mem_lem_2048 (A x) + submodule_iff_lem_122 (A x))) A = 0 := LinearMap.ext fun v => by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584, l.matrix_linear_le_of_matrix_lem_2, sub_add_cancel, sub_self, LinearMap.zero_apply]
  have := IsNilpotent.exp_add_of_commute (c1.sub_left rfl).symm n1 polynomial_rings_not_lem_24
  rw [add_sub_cancel, e, mul_assoc, (f _ rfl).eq, IsNilpotent.exp_add_of_commute (det_exists_lem_38 _ _) (matrix_linear_eq_lem_5414.witt_subspace_exists_lem_2 h) (matrix_linear_eq_lem_12936.witt_subspace_exists_lem_2 h), ← combinatoricsGraphDef_230.exp h, ← matrix_linear_eq_lem_5414.exp h,
    ← matrix_linear_eq_lem_12936.exp h] at this
  have := LinearMap.congr_fun (LinearMap.congr_fun this A) y
  simpa only [Module.End.mul_apply, LinearMap.add_apply, z, map_zero, add_zero, Module.End.one_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584] using this
theorem MatrixLinearNs2444.log_eq_lem_2 (h : MatrixLinearNs2814 A g) (u : IsNilpotent (g - 1)) : ∃ z, IsNilpotent (A z) ∧ g = exp (A z) := by
  obtain ⟨k, u⟩ := u
  obtain ⟨N, n1, polynomial_rings_not_lem_24, -⟩ := abs_exists_lem_232 k (g - 1) (by rw [pow_succ, u, zero_mul])
  rw [add_sub_cancel] at polynomial_rings_not_lem_24
  have := (core_arithmetic_eq_lem_304 (combinatoricsGraphDef_230 (n := n) (K := K)) matrix_linear_eq_lem_5414 matrix_linear_eq_lem_12936 matrix_linear_eq_lem_11604 matrix_linear_eq_lem_10508 det_exists_lem_38 (one_mul 1) (one_mul 1) (.one_left N) n1
    (Polynomial.irreducible_X_sub_C (1 : K)).squarefree (by simp) (β := A) (LinearMap.ext fun x => by
      rw [one_mul, polynomial_rings_not_lem_24, Module.End.mul_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584]; exact h x)).2
  obtain ⟨z, rfl⟩ := l.tot_deg_ne_zero_lem_2 (δ := N) fun x => eq_sub_of_add_eq (by
    have := (LinearMap.congr_fun this x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584] at this)
  exact ⟨z, n1, polynomial_rings_not_lem_24.symm⟩
end
variable (K) in
def mvpoly_poly_tot_deg_le_lem_236 (d : Fin n → ℤ) : CoreArithmeticNs1920 n K := diagonal fun a => (d a : K)
theorem matrix_linear_eq_lem_4718 : mvpoly_poly_tot_deg_le_lem_236 K (-d) = -mvpoly_poly_tot_deg_le_lem_236 K d := by simp [mvpoly_poly_tot_deg_le_lem_236]
variable (A) in
def MatrixLinearRingNs4 (d : Fin n → ℤ) : Prop := ∀ i a b, A (Pi.single i 1) a b ≠ 0 → d a = d i + d b
theorem matrix_linear_eq_lem_9580 (v : Fin n → K) (i) : diagonal v *ᵥ Pi.single i 1 = v i • (Pi.single i 1 : IsPolynomialRingsEqPred490 n K) := by
  ext a; by_cases e : a = i <;> simp [e]
theorem artinGaloisDef_934 (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem MatrixLinearNs2444.IsConvexMeasureLePred102 (l : MatrixLinearNs2444 A) (h : A x = mvpoly_poly_tot_deg_le_lem_236 K d) : MatrixLinearRingNs4 A d := fun i a b z => by
  have := l.matrix_linear_le_of_matrix_lem_2 x (Pi.single i 1)
  rw [h, mvpoly_poly_tot_deg_le_lem_236, matrix_linear_eq_lem_9580, map_smul] at this
  have := artinGaloisDef_934 this a b
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at this
  exact Int.cast_injective (α := K) (mul_right_cancel₀ z (by push_cast; linear_combination -this))
variable (K d S) in
def LinearRecurrenceNs128 : Submodule K (IsPolynomialRingsEqPred490 n K) where
  carrier := {y | ∀ a, d a ∉ S → y a = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (K d S) in
def CoreArithmeticNs3798 : Submodule K (CoreArithmeticNs1920 n K) where
  carrier := {g | ∀ a b, d a - d b ∉ S → g a b = 0}
  add_mem' := fun a b i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ a i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
theorem val_lt_lem_226 (h : g ∈ CoreArithmeticNs3798 K d S) (h' : y ∈ LinearRecurrenceNs128 K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g *ᵥ y ∈ LinearRecurrenceNs128 K d S'' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => by
    by_cases c : d b ∈ S'
    · rw [h a b fun z => f (sub_add_cancel (d a) _ ▸ k _ z _ c), zero_mul]
    · rw [h' b c, mul_zero]
theorem coeff_exists_lem_14 (h : g ∈ CoreArithmeticNs3798 K d S) (h' : g' ∈ CoreArithmeticNs3798 K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g * g' ∈ CoreArithmeticNs3798 K d S'' := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases c : d s - d b ∈ S'
    · rw [h a s fun z => f (sub_add_sub_cancel (d a) _ _ ▸ k _ z _ c), zero_mul]
    · rw [h' s b c, mul_zero])
theorem submodule_mem_lem_392 (r : MatrixLinearRingNs4 A d) (h : y ∈ LinearRecurrenceNs128 K d S) : A y ∈ CoreArithmeticNs3798 K d S := sum_eq_lem_1748 (A := A) y ▸ sum_mem fun i _ => by
  by_cases c : d i ∈ S
  · exact Submodule.smul_mem _ _ fun a b f => by_contra fun z => f (by rwa [r i a b z, add_sub_cancel_right])
  · rw [h i c, zero_smul]; exact zero_mem _
theorem matrix_linear_mem_lem_1318 {b} (h : d b ∈ S) : (Pi.single b 1 : IsPolynomialRingsEqPred490 n K) ∈ LinearRecurrenceNs128 K d S := fun _ f => Pi.single_eq_of_ne (fun z => f (by rwa [z])) _
theorem matrix_linear_mem_lem_2726 (h : g ∈ CoreArithmeticNs3798 K d (Iio 0)) : IsNilpotent g := by
  have : ∀ k : ℕ, g ^ (k + 1) ∈ CoreArithmeticNs3798 K d (Iio (-k)) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ]; exact coeff_exists_lem_14 ih h fun s a t b => by simp only [mem_Iio] at *; omega
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => (d p.2 - d p.1).toNat
  exact ⟨B + 1, Matrix.ext fun a b => this B a b (by have := hB (a, b); simp only [mem_Iio] at *; omega)⟩
theorem matrix_linear_eq_lem_2300 (r : MatrixLinearRingNs4 A d) {j} (h : d j ≠ 0) : IsNilpotent (A (Pi.single j 1)) := h.lt_or_gt.elim (fun c => matrix_linear_mem_lem_2726 (submodule_mem_lem_392 r (matrix_linear_mem_lem_1318 c))) fun c =>
  matrix_linear_mem_lem_2726 (d := -d) (submodule_mem_lem_392 (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) (matrix_linear_mem_lem_1318 (neg_neg_of_pos c)))
theorem matrix_linear_eq_zero_lem_176 (h : g - 1 ∈ CoreArithmeticNs3798 K d (Iio 0)) (a b) (e : d b < d a) : g a b = 0 := by
  have := h a b (by simp only [mem_Iio]; omega)
  rwa [Matrix.sub_apply, one_apply_ne fun z => by simp [z] at e, sub_zero] at this
theorem matrix_linear_prop_lem_2056 (h : ∀ a b, d a < d b → g a b = 0) (e : g * g' = 1) (a b) (f : d a < d b) : g' a b = 0 := by
  haveI := invertibleOfRightInverse _ _ e
  rw [← inv_eq_right_inv e]
  exact blockTriangular_inv_of_blockTriangular (b := -d) (fun a b c => h a b (neg_lt_neg_iff.1 c)) (neg_lt_neg f)
theorem det_eq_lem_278 (r : MatrixLinearRingNs4 A d) (h : MatrixLinearNs2814 A g) (p : ∀ c, matrix_eq_lem_36 (propIndicator K fun a => c ≤ d a) g ≠ 0) :
    ∃ Y u', MatrixLinearNs2814 A (g * Y) ∧ g * Y - 1 ∈ CoreArithmeticNs3798 K d (Iio 0) ∧ g * Y * u' = 1 ∧ ∀ a b, d a < d b → Y a b = 0 := by
  have core_arithmetic_iff_lem_206 : ∀ c (y : IsPolynomialRingsEqPred490 n K) a, ((propIndicator K fun a => c ≤ d a) *ᵥ y) a = if c ≤ d a then y a else 0 := fun c y a => by
    simp [propIndicator, mulVec_diagonal]
  have inj : ∀ c, ∀ y ∈ LinearRecurrenceNs128 K d (Ici c), g *ᵥ y ∈ LinearRecurrenceNs128 K d (Iio c) → y = 0 := fun c y a b => eq_zero_of_mulVec_eq_zero (p c) (by
    have : (propIndicator K fun a => c ≤ d a) *ᵥ y = y := funext fun s => by rw [core_arithmetic_iff_lem_206]; split_ifs with f; exacts [rfl, (a s f).symm]
    rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, one_mulVec, sub_self, add_zero]
    funext s; rw [core_arithmetic_iff_lem_206]; split_ifs with f; exacts [b s f.not_gt, rfl])
  have artin_galois_eq_of_matrix_lem : ∀ b, ∃ y ∈ LinearRecurrenceNs128 K d (Ici (d b)), g *ᵥ y - Pi.single b 1 ∈ LinearRecurrenceNs128 K d (Iio (d b)) := fun b => by
    obtain ⟨y, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (p (d b)).isUnit) (Pi.single b 1)
    refine ⟨(propIndicator K fun a => d b ≤ d a) *ᵥ y, fun a f => (core_arithmetic_iff_lem_206 _ _ _).trans (if_neg f), fun a f => ?_⟩
    rw [← e, add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.sub_apply, core_arithmetic_iff_lem_206, core_arithmetic_iff_lem_206,
      if_pos (not_lt.1 f), if_pos (not_lt.1 f), sub_self, add_zero, sub_self]
  choose y core_arithmetic_le_lem_1694 y2 using artin_galois_eq_of_matrix_lem
  have c : ∀ b, (g * (of y)ᵀ) *ᵥ Pi.single b 1 = g *ᵥ y b := fun b => by rw [← mulVec_mulVec, mulVec_single_one]; rfl
  have s0 : (of y)ᵀ ∈ CoreArithmeticNs3798 K d (Ici 0) := fun a b f => core_arithmetic_le_lem_1694 b a fun z => f (mem_Ici.2 (sub_nonneg.2 (mem_Ici.1 z)))
  have s1 : g * (of y)ᵀ - 1 ∈ CoreArithmeticNs3798 K d (Iio 0) := fun a b f => by
    have := y2 b a fun z => f (mem_Iio.2 (sub_neg.2 (mem_Iio.1 z)))
    rw [← c, ← one_mulVec (Pi.single b (1 : K)), mulVec_mulVec, mul_one, ← sub_mulVec] at this
    simpa using this
  obtain ⟨u', hu⟩ := (matrix_linear_mem_lem_2726 s1).isUnit_add_one.exists_right_inv
  refine ⟨_, u', polynomial_rings_prop_lem_102 fun i b => ?_, s1, by rwa [sub_add_cancel] at hu, fun a b f => s0 a b (sub_neg.2 f).not_ge⟩
  have w : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ LinearRecurrenceNs128 K d {d i + d b} := val_lt_lem_226 (submodule_mem_lem_392 r (matrix_linear_mem_lem_1318 (S := {d i}) rfl)) (matrix_linear_mem_lem_1318 (S := {d b}) rfl)
    (by rintro _ rfl _ rfl; rfl)
  have := inj (d i + d b) _ (sub_mem (val_lt_lem_226 s0 w (by rintro s a _ rfl; simpa using a)) (val_lt_lem_226 (submodule_mem_lem_392 r (core_arithmetic_le_lem_1694 i)) (core_arithmetic_le_lem_1694 b) fun _ a _ b =>
      mem_Ici.2 (add_le_add (mem_Ici.1 a) (mem_Ici.1 b)))) (by
    convert sub_mem (val_lt_lem_226 s1 w (S'' := Iio (d i + d b)) (by rintro s a _ rfl; simpa using a)) (add_mem (add_mem
      (val_lt_lem_226 (submodule_mem_lem_392 r (y2 i)) (y2 b) fun _ a _ b => mem_Iio.2 (add_lt_add (mem_Iio.1 a) (mem_Iio.1 b))) (val_lt_lem_226 (submodule_mem_lem_392 r (y2 i)) (matrix_linear_mem_lem_1318 (S := {d b}) rfl)
        (by rintro s a _ rfl; simpa using a))) (val_lt_lem_226 (submodule_mem_lem_392 r (matrix_linear_mem_lem_1318 (S := {d i}) rfl)) (y2 b) (by rintro _ rfl s a; simpa using a))) using 1
    simp only [mulVec_sub, h.matrix_linear_le_of_matrix_lem_2, sub_mulVec, map_sub, one_mulVec, ← mulVec_mulVec]
    abel)
  rw [c, c, ← h.matrix_linear_le_of_matrix_lem_2, ← mulVec_mulVec, sub_eq_zero.1 this]
variable (A d) in
structure PolynomialRingsNs50 (g u u' m v v' : CoreArithmeticNs1920 n K) : Prop where
  hu : MatrixLinearNs2814 A u ∧ u - 1 ∈ CoreArithmeticNs3798 K d (Iio 0) ∧ u * u' = 1
  core_arithmetic_eq_lem_15176 : MatrixLinearNs2814 A v ∧ v - 1 ∈ CoreArithmeticNs3798 K (-d) (Iio 0) ∧ v * v' = 1
  hm : ∀ a b, d a ≠ d b → m a b = 0
  eq : g = u * m * v'
theorem abelianHeightsDef_4 (r : MatrixLinearRingNs4 A d) (h : MatrixLinearNs2814 A g) (e : g * g' = 1) (p : ∀ c, matrix_eq_lem_36 (propIndicator K fun a => c ≤ d a) g ≠ 0) : ∃ u u' m v v', PolynomialRingsNs50 A d g u u' m v v' := by
  obtain ⟨Y, u', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := det_eq_lem_278 r h p
  have e1 : u' * g * Y = 1 := by rw [mul_assoc, mul_eq_one_comm.1 a3]
  have e2 := mul_eq_one_comm.1 e1
  obtain ⟨m, v', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := det_eq_lem_278 (d := -d) (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add])
    (((a1.core_arithmetic_eq_lem_90 a3).mul h).core_arithmetic_eq_lem_90 e1) fun c => left_ne_zero_of_mul (by
      rw [← deriv_eq_zero_lem_112 matrix_lt_lem_82 (Or.inl (matrix_eq_zero_lem_288 fun a b s t => polynomial_rings_le_lem_1128 a b (by simp only [Pi.neg_apply] at s t; omega))), e2, matrix_det_eq_lem_68 matrix_lt_lem_82]
      exact one_ne_zero)
  refine ⟨_, u', m, _, v', ⟨a1, a2, a3⟩, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩, fun a b f => f.lt_or_gt.elim (fun c => ?_) fun c => polynomial_rings_exists_lem_690 a b (neg_lt_neg c),
    by rw [mul_assoc g, mul_assoc g, polynomial_rings_eq_lem_3516, mul_one]⟩
  rw [← one_mul m, ← e1, mul_assoc]
  exact coeff_exists_lem_14 (d := d) (S := Ici 0) (S' := Ici 0) (S'' := Ici 0) (fun a b f => matrix_linear_prop_lem_2056 polynomial_rings_le_lem_1128 e2 a b (sub_neg.1 (not_le.1 f)))
    (fun a b f => matrix_linear_eq_zero_lem_176 polynomial_rings_eq_lem_4406 a b (neg_lt_neg (sub_neg.1 (not_le.1 f)))) (fun _ a _ b => mem_Ici.2 (add_nonneg (mem_Ici.1 a) (mem_Ici.1 b)))
      a b (sub_neg.2 c).not_ge
end

variable {K : Type} [NormedField K] [CharZero K] {A : CoreArithmeticNs632 n K} {d : Fin n → ℤ} {ι : Type} {u u' : ι → CoreArithmeticNs1920 n K} {h : IsPolynomialRingsEqPred490 n K}
theorem MatrixLinearNs2444.matrix_linear_eq_lem_564 (l : MatrixLinearNs2444 A) (a : ∀ i, MatrixLinearNs2814 A (u i)) (e : ∀ i, u i * u' i = 1) (b : ConvexMeasureNs2218 u) : ConvexMeasureNs2218 u' := by
  convert (ConvexMeasureNs2218.const (MatrixLinearNs556 A)⁻¹).mul ((ConvexMeasureNs2218.const (MatrixLinearNs556 A)).mul b).mvpoly_poly_eq_lem_4 using 2 with i
  rw [← nonsing_inv_mul_cancel_left _ (u' i) l.tensor_liouville_prop_lem_2]
  congr 1
  ext s t
  have := (a i).mvpoly_poly_eq_lem_4 (e i) (Pi.single t 1) (Pi.single s 1)
  rw [← matrix_linear_eq_lem_11356, ← matrix_linear_eq_lem_11356, mulVec_mulVec, mulVec_mulVec] at this
  simpa using this.symm
theorem MatrixLinearNs2444.core_arithmetic_lt_lem_330 (l : MatrixLinearNs2444 A) (hh : A h = mvpoly_poly_tot_deg_le_lem_236 K d) (a : ∀ i, MatrixLinearNs2814 A (u i) ∧ u i - 1 ∈ CoreArithmeticNs3798 K d (Iio 0) ∧ u i * u' i = 1)
    (b : ∀ j, d j ≠ 0 → (fun i => (mvpoly_poly_tot_deg_le_lem_236 K d * A (u' i *ᵥ Pi.single j 1)).trace) ∈ ArtinGaloisNs1484 K ι) : ConvexMeasureNs2218 u := by
  have r := l.IsConvexMeasureLePred102 hh
  have h0 : h ∈ LinearRecurrenceNs128 K d {0} := fun s f => by
    have := congrFun (l.alt h h) s
    rw [hh, Pi.neg_apply, mvpoly_poly_tot_deg_le_lem_236, mulVec_diagonal, self_eq_neg] at this
    exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 f)
  have core_arithmetic_le_lem_1694 : ∀ i, A ((u i - 1) *ᵥ h) ∈ CoreArithmeticNs3798 K d (Iio 0) := fun i => submodule_mem_lem_392 r (val_lt_lem_226 (a i).2.1 h0 (by rintro s p _ rfl; simpa using p))
  have y2 : ∀ j, (fun i => (MatrixLinearNs556 A *ᵥ (u i - 1) *ᵥ h) j) ∈ ArtinGaloisNs1484 K ι := fun j => by
    by_cases c : d j = 0
    · convert zero_mem (ArtinGaloisNs1484 K ι) using 1
      funext i
      exact (matrix_linear_eq_lem_11356 _ _).trans (Finset.sum_eq_zero fun s _ => coeff_exists_lem_14 (S'' := Iio 0) (submodule_mem_lem_392 r (matrix_linear_mem_lem_1318 (S := {0}) c)) (core_arithmetic_le_lem_1694 i)
        (by rintro _ rfl s p; simpa using p) s s (by simp))
    · convert sub_mem (b j c) (norm_mem_lem_2 ((MatrixLinearNs556 A *ᵥ h) j)) using 1
      funext i
      rw [sub_mulVec, one_mulVec, mulVec_sub, Pi.sub_apply, matrix_linear_eq_lem_11356, (a i).1.mvpoly_poly_eq_lem_4 (a i).2.2, hh]; rfl
  have h_val_hyp_172 : ConvexMeasureNs2218 fun i => A ((u i - 1) *ᵥ h) := fun s t => by
    convert matrix_linear_prop_of_sum_lem_74 Finset.univ fun k _ => coeff_mem_lem_128 (matrix_linear_prop_of_sum_lem_74 Finset.univ fun j _ => coeff_mem_lem_128 (norm_mem_lem_2 ((MatrixLinearNs556 A)⁻¹ k j)) (y2 j))
      (norm_mem_lem_2 (A (Pi.single k 1) s t)) using 2 with i
    beta_reduce
    rw [sum_eq_lem_1748, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => congrArg (· * A (Pi.single k 1) s t) ?_
    generalize (u i - 1) *ᵥ h = w
    conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ l.tensor_liouville_prop_lem_2, ← mulVec_mulVec]
    rfl
  intro s t
  by_contra f
  obtain ⟨s, p, q⟩ := exists_max_image {s | (fun i => u i s t) ∉ ArtinGaloisNs1484 K ι} d (toFinite _) ⟨s, f⟩
  refine p ?_
  by_cases c : d s < d t
  · have z : (d t - d s : K) ≠ 0 := by exact_mod_cast sub_ne_zero.2 c.ne'
    convert coeff_mem_lem_128 (matrix_linear_prop_of_sum_lem_74 Finset.univ (f := fun k i => A ((u i - 1) *ᵥ h) s k * u i k t) fun k _ => ?_) (norm_mem_lem_2 (d t - d s : K)⁻¹)
      using 2 with i
    · rw [← Matrix.mul_apply, sub_mulVec, one_mulVec, map_sub, sub_mul, ← (a i).1, hh, mvpoly_poly_tot_deg_le_lem_236, Matrix.sub_apply, mul_diagonal, diagonal_mul]
      field_simp
    by_cases e : d s < d k
    · exact coeff_mem_lem_128 (h_val_hyp_172 s k) (by_contra fun z => e.not_ge (q k z))
    · convert zero_mem (ArtinGaloisNs1484 K ι) using 1
      funext i
      exact mul_eq_zero_of_left (core_arithmetic_le_lem_1694 i s k fun z => e (sub_neg.1 (mem_Iio.1 z))) _
  · convert norm_mem_lem_2 ((1 : CoreArithmeticNs1920 n K) s t) using 2 with i
    exact sub_eq_zero.1 ((a i).2.1 s t fun z => c (sub_neg.1 (mem_Iio.1 z)))
theorem MatrixLinearNs2444.matrix_linear_mem_of_mvpoly_poly_lem_134 (l : MatrixLinearNs2444 A) (hh : A h = mvpoly_poly_tot_deg_le_lem_236 K d) (G : Subgroup (CoreArithmeticNs1920 n K)ˣ) (g1 : ∀ g ∈ G, MatrixLinearNs2814 A g.1)
    (g2 : ∀ j, d j ≠ 0 → ∀ s : K, ∃ g ∈ G, g.1 = exp (A (s • Pi.single j 1))) : ∃ (p : G → G × G) (u u' m v v' : G → CoreArithmeticNs1920 n K),
      (range p).Finite ∧ ConvexMeasureNs2218 u ∧ ConvexMeasureNs2218 v ∧ ∀ g, PolynomialRingsNs50 A d ((p g).1 * g * (p g).2).1.1 (u g) (u' g) (m g) (v g) (v' g) := by
  have r := l.IsConvexMeasureLePred102 hh
  obtain ⟨B, hB⟩ := Finite.exists_le fun a => |d a|
  obtain ⟨s, p, s1, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_prop_of_mvpoly_poly_lem_2 (matrix_linear_mem_lem_1202 (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) (fun q : G × G => q.1.1.1) (fun q => q.2.1.1)
    fun g : G => g.1.1) fun y => ⟨(1, y⁻¹), by simp [matrix_eq_lem_1536]⟩
  choose u u' m v v' c using fun g : G => abelianHeightsDef_4 r (g1 _ ((p g).1 * g * (p g).2).2) (Units.mul_inv _) fun c => by
    convert Finset.prod_ne_zero_iff.1 (p2 g) (max (-|B|) (min c (|B| + 1))) (Finset.mem_Icc.2 (by have := abs_nonneg B; omega)) using 4 with a
    have := abs_le.1 ((hB a).trans (le_abs_self B))
    omega
  have key : ∀ {w w' : G → CoreArithmeticNs1920 n K} j, d j ≠ 0 → (∀ g, MatrixLinearNs2814 A (w g) ∧ w g * w' g = 1) → (∀ t : K, ∃ F : G × G → G × G, ∀ g,
      ArtinGaloisNs1516 d (Finset.Icc (-|B|) (|B| + 1)) ((F (p g)).1.1.1 * g.1.1 * (F (p g)).2.1.1) = ArtinGaloisNs1516 d (Finset.Icc (-|B|) (|B| + 1))
        (exp (A (w' g *ᵥ t • Pi.single j 1))) * ArtinGaloisNs1516 d (Finset.Icc (-|B|) (|B| + 1)) ((p g).1 * g * (p g).2).1.1) →
      (fun g => (mvpoly_poly_tot_deg_le_lem_236 K d * A (w' g *ᵥ Pi.single j 1)).trace) ∈ ArtinGaloisNs1484 K G := fun {w w'} j e a b => by
    obtain ⟨N, z⟩ := matrix_linear_eq_lem_2300 r e
    have z' := fun g => ((a g).1.core_arithmetic_eq_lem_90 (a g).2).witt_subspace_exists_lem_2 (mul_eq_one_comm.1 (a g).2) z
    convert MatrixLinearNs108 (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) z' fun t => ?_ using 2 with g
    · refine (add_eq_left.2 (mul_eq_zero_of_right ((|B| + 1 : ℤ) : K) (isNilpotent_trace_of_isNilpotent ⟨N, z' g⟩).eq_zero)).symm.trans ?_
      rw [Finset.sum_comm, trace, trace, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := abs_le.1 ((hB a).trans (le_abs_self B))
      rw [← Finset.sum_filter, Finset.sum_const, show (Finset.Icc (-|B|) (|B| + 1)).filter (· ≤ d a) = Finset.Icc (-|B|) (d a) from
        Finset.ext fun c => by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Int.card_Icc, nsmul_eq_mul, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega), diag_apply, diag_apply, mvpoly_poly_tot_deg_le_lem_236, diagonal_mul]
      push_cast; ring
    obtain ⟨F, f⟩ := b t
    convert matrix_linear_mem_lem_184 s1 p1 fun q _ => core_arithmetic_ne_zero_lem_70 (F q) using 2 with g
    rw [← map_smul, ← mulVec_smul]
    exact eq_div_of_mul_eq (p2 g) (f g).symm
  have matrixLinearDef_216 : ∀ {j}, d j ≠ 0 → ∀ t : K, IsNilpotent (A (t • Pi.single j 1)) := fun e t => by rw [map_smul]; exact (matrix_linear_eq_lem_2300 r e).smul t
  have val_iff_lem_340 : ∀ g a b, d a < d b → v' g a b = 0 := fun g => matrix_linear_prop_lem_2056 (fun a b f => matrix_linear_eq_zero_lem_176 (c g).core_arithmetic_eq_lem_15176.2.1 a b (neg_lt_neg f)) (c g).core_arithmetic_eq_lem_15176.2.2
  have ul := fun g => matrix_linear_eq_zero_lem_176 (c g).hu.2.1
  have artin_galois_le_lem_818 : ∀ g a b, d b < d a → m g a b = 0 := fun g a b f => (c g).hm a b f.ne'
  have mu : ∀ g a b, d a < d b → m g a b = 0 := fun g a b f => (c g).hm a b f.ne
  refine ⟨p, u, u', m, v, v', s1.subset (range_subset_iff.2 p1), l.core_arithmetic_lt_lem_330 hh (fun g => (c g).hu) fun j e => key j e
    (fun g => ⟨(c g).hu.1, (c g).hu.2.2⟩) fun t => ?_, l.core_arithmetic_lt_lem_330 (h := -h) (by rw [map_neg, hh, matrix_linear_eq_lem_4718]) (fun g => (c g).core_arithmetic_eq_lem_15176) fun j e => ?_, c⟩
  · obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := g2 j e t
    refine ⟨fun q => (⟨x, x1⟩ * q.1, q.2), fun g => ?_⟩
    have := ((c g).hu.1.core_arithmetic_eq_lem_90 (c g).hu.2.2).cexp (mul_eq_one_comm.1 (c g).hu.2.2) (matrixLinearDef_216 e t)
    rw [show ((⟨x, x1⟩ * (p g).1 : G).1.1 * g.1.1 * (p g).2.1.1) = x.1 * ((p g).1 * g * (p g).2).1.1 by simp [mul_assoc], (c g).eq, core_arithmetic_le_lem_5742,
      ← one_mul (exp _), ← (c g).hu.2.2, mul_assoc (u g) (u' g), this, ← mul_assoc, ← mul_assoc, mul_assoc (u g), mul_assoc _ (u' g),
      mul_eq_one_comm.1 (c g).hu.2.2, mul_one, matrix_linear_eq_lem_3088 (Or.inr (val_iff_lem_340 g)), matrix_linear_eq_lem_3088 (Or.inr (mu g)), matrix_linear_eq_lem_3088 (Or.inl (ul g)),
      matrix_linear_eq_lem_3088 (Or.inr (val_iff_lem_340 g)), matrix_linear_eq_lem_3088 (Or.inr (mu g))]
    ring
  have e : d j ≠ 0 := neg_ne_zero.1 e
  convert neg_mem (key j e (fun g => ⟨(c g).core_arithmetic_eq_lem_15176.1, (c g).core_arithmetic_eq_lem_15176.2.2⟩) fun t => ?_) using 2 with g
  · rw [matrix_linear_eq_lem_4718, neg_mul, trace_neg]; rfl
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := g2 j e t
  refine ⟨fun q => (q.1, q.2 * ⟨x, x1⟩), fun g => ?_⟩
  have := ((c g).core_arithmetic_eq_lem_15176.1.core_arithmetic_eq_lem_90 (c g).core_arithmetic_eq_lem_15176.2.2).cexp (mul_eq_one_comm.1 (c g).core_arithmetic_eq_lem_15176.2.2) (matrixLinearDef_216 e t)
  rw [show ((p g).1.1.1 * g.1.1 * ((p g).2 * ⟨x, x1⟩ : G).1.1) = ((p g).1 * g * (p g).2).1.1 * x.1 by simp [mul_assoc], (c g).eq, core_arithmetic_le_lem_5742,
    mul_assoc _ (v' g), this, mul_assoc, mul_assoc, matrix_linear_eq_lem_3088 (Or.inl (ul g)), matrix_linear_eq_lem_3088 (Or.inl (artin_galois_le_lem_818 g)), matrix_linear_eq_lem_3088 (Or.inr (val_iff_lem_340 g)),
    matrix_linear_eq_lem_3088 (Or.inl (ul g)), matrix_linear_eq_lem_3088 (Or.inl (artin_galois_le_lem_818 g))]
  ring

end PureShimura.PolynomialRingsNs606.CoreArithmeticNs2402

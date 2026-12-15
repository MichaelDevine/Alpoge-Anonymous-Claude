import Mathlib
import Proofs.ArtinGalois.E7PrimeCoprimeLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex NumberField PureShimura.PolynomialRingsNs606
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106)
open E (AlgClosureLoc10 CoreArithmeticNs1252 core_arithmetic_eq_lem_218)
open PureShimura.Lie (MatrixLinearNs34 matrix_linear_le_of_matrix_lem_2)
open Polynomial

section h_step_hyp_45560
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K]

theorem matrix_linear_eq_lem_368 (x y : IsPolynomialRingsEqPred490 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem matrix_linear_eq_zero_lem_652 (c : K) (x : IsPolynomialRingsEqPred490 n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem sum_eq_zero_lem_118 : ad L K (0 : IsPolynomialRingsEqPred490 n K) = 0 := by simp [ad]

theorem sum_eq_lem_1828 (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem sum_eq_lem_1300 (x y : IsPolynomialRingsEqPred490 n K) (k : Fin n) :
    matrix_linear_le_of_matrix_lem_2 L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [matrix_linear_le_of_matrix_lem_2, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sum_eq_lem_122 (x y : IsPolynomialRingsEqPred490 n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem matrix_eq_lem_2420 (c : K) (M : CoreArithmeticNs1920 n K) (v : IsPolynomialRingsEqPred490 n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem matrix_linear_eq_lem_2292 (x y : IsPolynomialRingsEqPred490 n K) :
    ad L K (matrix_linear_le_of_matrix_lem_2 L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (matrix_linear_le_of_matrix_lem_2 L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, sum_eq_lem_1300, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := sum_eq_lem_122 L x y
  have matrix_linear_eq_lem_9940 : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [sum_eq_lem_122, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, matrix_linear_eq_lem_9940, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, sum_eq_lem_1828]

theorem matrix_linear_eq_lem_1550 (x y v : IsPolynomialRingsEqPred490 n K) :
    ad L K x *ᵥ matrix_linear_le_of_matrix_lem_2 L K y v = matrix_linear_le_of_matrix_lem_2 L K (ad L K x *ᵥ y) v + matrix_linear_le_of_matrix_lem_2 L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (matrix_linear_eq_lem_2292 L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [matrix_linear_le_of_matrix_lem_2] at h ⊢
  rw [h]; abel

theorem matrix_linear_eq_lem_1144 (x y v : IsPolynomialRingsEqPred490 n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (core_arithmetic_eq_lem_15176 : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ matrix_linear_le_of_matrix_lem_2 L K y v = (a + b) • matrix_linear_le_of_matrix_lem_2 L K y v := by
  rw [matrix_linear_eq_lem_1550, hy, core_arithmetic_eq_lem_15176]
  simp only [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_zero_lem_652, matrix_eq_lem_2420, Matrix.mulVec_smul, add_smul]

theorem matrix_eq_lem_2198 (y y' v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K (y + y') v = matrix_linear_le_of_matrix_lem_2 L K y v + matrix_linear_le_of_matrix_lem_2 L K y' v := by
  simp [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_368, Matrix.add_mulVec]

theorem matrix_eq_lem_736 (y v v' : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K y (v + v') = matrix_linear_le_of_matrix_lem_2 L K y v + matrix_linear_le_of_matrix_lem_2 L K y v' := by
  simp [matrix_linear_le_of_matrix_lem_2, Matrix.mulVec_add]

theorem matrix_linear_eq_lem_13102 (c : K) (y v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K (c • y) v = c • matrix_linear_le_of_matrix_lem_2 L K y v := by
  simp [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_zero_lem_652, matrix_eq_lem_2420]

theorem matrix_eq_zero_lem_256 (c : K) (y v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K y (c • v) = c • matrix_linear_le_of_matrix_lem_2 L K y v := by
  simp [matrix_linear_le_of_matrix_lem_2, Matrix.mulVec_smul]

theorem matrix_linear_eq_zero_lem_1292 (v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K 0 v = 0 := by simp [matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_118]
theorem matrix_linear_eq_zero_lem_838 (v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K v 0 = 0 := by simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_eq_lem_1036 (y y' v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K (y - y') v = matrix_linear_le_of_matrix_lem_2 L K y v - matrix_linear_le_of_matrix_lem_2 L K y' v := by
  have := matrix_eq_lem_2198 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem matrix_eq_lem_2908 (y v v' : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K y (v - v') = matrix_linear_le_of_matrix_lem_2 L K y v - matrix_linear_le_of_matrix_lem_2 L K y v' := by
  simp [matrix_linear_le_of_matrix_lem_2, Matrix.mulVec_sub]

theorem matrix_linear_eq_lem_6576 (c c' b : IsPolynomialRingsEqPred490 n K) :
    matrix_linear_le_of_matrix_lem_2 L K (matrix_linear_le_of_matrix_lem_2 L K c c') b = matrix_linear_le_of_matrix_lem_2 L K c (matrix_linear_le_of_matrix_lem_2 L K c' b) - matrix_linear_le_of_matrix_lem_2 L K c' (matrix_linear_le_of_matrix_lem_2 L K c b) := by
  have h := matrix_linear_eq_lem_2292 L c c'
  simp only [matrix_linear_le_of_matrix_lem_2] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end h_step_hyp_45560


theorem sum_eq_zero_lem_256 {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (x : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K x x = 0 := by
  ext k
  rw [sum_eq_lem_1300, Pi.zero_apply]
  have h : ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt i j k]; push_cast; ring
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

def MatrixLinearStruct372 {n : ℕ} (_L : MatrixMatrixSumStruct n) (K : Type) : Type := Fin n → K

section MatrixLinearStruct372
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K]

instance MatrixLinearStruct372.val_fld_1372 : LieRing (MatrixLinearStruct372 L K) :=
  { (inferInstance : AddCommGroup (Fin n → K)) with
    bracket := fun x y => matrix_linear_le_of_matrix_lem_2 L K x y
    add_lie := fun x y z => matrix_eq_lem_2198 L x y z
    lie_add := fun x y z => matrix_eq_lem_736 L x y z
    lie_self := fun x => sum_eq_zero_lem_256 L x
    leibniz_lie := fun x y z => matrix_linear_eq_lem_1550 L x y z }

instance MatrixLinearStruct372.val_fld_2334 : LieAlgebra K (MatrixLinearStruct372 L K) :=
  { (inferInstance : Module K (Fin n → K)) with
    lie_smul := fun c x y => matrix_eq_zero_lem_256 L c x y }

instance MatrixLinearStruct372.val_fld_4156 : FiniteDimensional K (MatrixLinearStruct372 L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

theorem matrix_linear_eq_lem_5676 (x y : MatrixLinearStruct372 L K) : ⁅x, y⁆ = (matrix_linear_le_of_matrix_lem_2 L K x y : MatrixLinearStruct372 L K) := rfl

theorem matrix_eq_lem_1044 (M : CoreArithmeticNs1920 n K) : LinearMap.trace K (Fin n → K) M.mulVecLin = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

theorem matrix_linear_eq_lem_4744 (x y : MatrixLinearStruct372 L K) :
    killingForm K (MatrixLinearStruct372 L K) x y = (ad L K x * ad L K y).trace := by
  rw [killingForm_apply_apply, ← matrix_eq_lem_1044, Matrix.mulVecLin_mul]
  rfl

theorem matrix_linear_eq_lem_5750 (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast).trace = (((L.c i * L.c j).trace : ℤ) : K) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem det_ne_zero_lem_34 (hp : (matrix_linear_nonempty_lem_12 L).Nonempty) : (matrix_linear_mem_lem_2370 L K).det ≠ 0 := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hp
  let h_step_hyp_4956 : CoreArithmeticNs1920 n ℤ := Matrix.of fun i j => (L.c i * L.c j).trace
  have hk : ∀ (R : Type) [CommRing R], matrix_linear_mem_lem_2370 L R = (Int.castRingHom R).mapMatrix h_step_hyp_4956 := by
    intro R _; ext i j; simp [matrix_linear_mem_lem_2370, h_step_hyp_4956]
  have h1 := matrix_eq_zero_lem_168.2.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul, hk ℝ, ← RingHom.map_det] at h1
  have IsConvexMeasureExistsPred82 : h_step_hyp_4956.det ≠ 0 := by
    intro h0; apply h1; simp [h0]
  rw [hk K, ← RingHom.map_det, eq_intCast]
  exact_mod_cast IsConvexMeasureExistsPred82

theorem ideal_submodule_eq_zero_lem_6 (hp : (matrix_linear_nonempty_lem_12 L).Nonempty) : LieAlgebra.IsKilling K (MatrixLinearStruct372 L K) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_⟩
  rw [LieIdeal.mem_killingCompl] at hx
  have core_arithmetic_eq_lem_15176 : matrix_linear_mem_lem_2370 L K *ᵥ x = 0 := by
    ext i
    have := hx (show MatrixLinearStruct372 L K from Pi.single i 1) (LieSubmodule.mem_top _)
    erw [matrix_linear_eq_lem_4744, sum_eq_lem_122, Matrix.trace_sum] at this
    simp only [Matrix.trace_sum, Matrix.trace_smul, matrix_linear_eq_lem_5750, Pi.single_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, matrix_linear_mem_lem_2370, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    simp [ite_mul, Finset.sum_ite_eq', mul_comm]
  exact Matrix.eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_34 L K hp) core_arithmetic_eq_lem_15176
end MatrixLinearStruct372

def matrixLinearDef_556 {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} (y : MatrixLinearStruct372 L K) : IsPolynomialRingsEqPred490 n K := y

def matrixLinearDef_92 {n : ℕ} (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K] : MatrixLinearStruct372 L K →ₗ[K] IsPolynomialRingsEqPred490 n K where
  toFun := matrixLinearDef_556
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrix_linear_eq_zero_lem_1212 {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] : matrixLinearDef_556 (0 : MatrixLinearStruct372 L K) = 0 := rfl
section h_step_hyp_29588
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem matrix_linear_eq_lem_9816 {f : Module.End K V} {μ : K} {v : V} (core_arithmetic_eq_lem_15176 : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨core_arithmetic_eq_lem_15176, h0⟩)

theorem matrix_linear_mem_lem_1056 [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (core_arithmetic_eq_lem_15176 : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨core_arithmetic_eq_lem_15176, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem matrix_linear_prop_lem_2370 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (matrix_linear_le_lem_250 : ∀ a b, P a → P b → P (a + b)) (h_le_hyp_352 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) h_le_hyp_352 h0 matrix_linear_le_lem_250
end h_step_hyp_29588


section h_step_hyp_53486
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def matrixLinearDef_1518 (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def matrixLinearDef_932 (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (matrixLinearDef_1518 f) id μ

theorem matrix_linear_eq_lem_9028 (f : Module.End K V) {μ : K} (hμ : μ ∈ matrixLinearDef_1518 f) : (matrixLinearDef_932 f μ).eval μ = 1 := by
  show (Lagrange.basis (matrixLinearDef_1518 f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := matrixLinearDef_1518 f) (Set.injOn_id _) hμ

theorem matrix_linear_eq_zero_lem_1456 (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ matrixLinearDef_1518 f) :
    (matrixLinearDef_932 f μ).eval ν = 0 := by
  show (Lagrange.basis (matrixLinearDef_1518 f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := matrixLinearDef_1518 f) h hν

theorem sum_mem_lem_814 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ matrixLinearDef_1518 f, aeval f (matrixLinearDef_932 f μ) v := by
  refine matrix_linear_prop_lem_2370 hD (P := fun v => v = ∑ μ ∈ matrixLinearDef_1518 f, aeval f (matrixLinearDef_932 f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [matrix_linear_eq_lem_9816 hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ matrixLinearDef_1518 f := matrix_linear_mem_lem_1056 hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [matrix_linear_eq_zero_lem_1456 f hμ hν, zero_smul])
      (fun h => absurd hν h), matrix_linear_eq_lem_9028 f hν, one_smul]

theorem matrix_linear_mem_lem_818 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (matrixLinearDef_932 f μ) v ∈ f.eigenspace μ := by
  refine matrix_linear_prop_lem_2370 hD (P := fun v => aeval f (matrixLinearDef_932 f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [matrix_linear_eq_lem_9816 hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [matrix_linear_eq_zero_lem_1456 f hμν (matrix_linear_mem_lem_1056 hw h0), zero_smul]; exact zero_mem _

theorem matrix_linear_mem_of_submodule_lem_242 {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem matrix_linear_exists_lem_744 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ matrixLinearDef_1518 f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (matrixLinearDef_932 f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [sum_mem_lem_814 hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (matrix_linear_mem_lem_818 hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end h_step_hyp_53486


section h_step_hyp_40548
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (MatrixLinearStruct372 L K)] (H : LieSubalgebra K (MatrixLinearStruct372 L K)) [H.IsCartanSubalgebra]

theorem matrix_linear_eq_lem_10360 (z : H) {χ : H → K} {y : MatrixLinearStruct372 L K} (hy : y ∈ rootSpace H χ) :
    ad L K (matrixLinearDef_556 (z : MatrixLinearStruct372 L K)) *ᵥ matrixLinearDef_556 y = χ z • matrixLinearDef_556 y := by
  have := lie_eq_smul_of_mem_rootSpace hy z
  rw [LieSubalgebra.coe_bracket_of_module] at this
  exact congrArg matrixLinearDef_556 this

theorem submodule_mem_lem_192 : ⨆ χ : Weight K H (MatrixLinearStruct372 L K), (rootSpace H χ).toSubmodule = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]

theorem matrix_linear_prop_lem_344 {P : MatrixLinearStruct372 L K → Prop} (h0 : P 0) (matrix_linear_le_lem_250 : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (MatrixLinearStruct372 L K)), ∀ y ∈ rootSpace H χ, P y) (v : MatrixLinearStruct372 L K) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [submodule_mem_lem_192 H]; exact Submodule.mem_top)
    (fun χ y hy => hm χ y hy) h0 matrix_linear_le_lem_250

theorem matrix_linear_prop_lem_2046 {P : IsPolynomialRingsEqPred490 n K → Prop} (h0 : P 0) (matrix_linear_le_lem_250 : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (MatrixLinearStruct372 L K)), ∀ y ∈ rootSpace H χ, P (matrixLinearDef_556 y)) (v : IsPolynomialRingsEqPred490 n K) : P v :=
  matrix_linear_prop_lem_344 H (P := fun y => P (matrixLinearDef_556 y)) h0 matrix_linear_le_lem_250 hm v

theorem matrix_linear_eq_lem_10282 (z : H) (hz : ∀ χ : Weight K H (MatrixLinearStruct372 L K), ∃ k : ℤ, χ z = k) :
    abs_exists_lem L (matrixLinearDef_556 (z : MatrixLinearStruct372 L K)) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  refine matrix_linear_prop_lem_2046 H (P := fun v => v ∈ abs_exists_lem L (matrixLinearDef_556 (z : MatrixLinearStruct372 L K))) (zero_mem _)
    (fun a b ha hb => add_mem ha hb) ?_ v
  intro χ y hy
  obtain ⟨k, hk⟩ := hz χ
  have : matrixLinearDef_556 y ∈ wt L (matrixLinearDef_556 (z : MatrixLinearStruct372 L K)) k := by
    show matrixLinearDef_556 y ∈ Module.End.eigenspace (ad L K (matrixLinearDef_556 (z : MatrixLinearStruct372 L K))).mulVecLin (k : K)
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, matrix_linear_eq_lem_10360 H z hy, hk]
  exact (le_iSup (fun i : ℤ => wt L (matrixLinearDef_556 (z : MatrixLinearStruct372 L K)) i) k) this

variable {H} in
theorem matrix_linear_mem_lem_2828 {I : CoreArithmeticNs2466 n K} (hI : matrix_linear_prop_lem_2132 L I = ⊤) {χ : Weight K H (MatrixLinearStruct372 L K)} {a : H}
    (ha : matrixLinearDef_556 (a : MatrixLinearStruct372 L K) ∈ I) (hχ : χ a ≠ 0) : ∀ y ∈ rootSpace H χ, matrixLinearDef_556 y ∈ I := by
  intro y hy
  have hy' : ad L K (matrixLinearDef_556 (a : MatrixLinearStruct372 L K)) *ᵥ matrixLinearDef_556 y ∈ I := by
    have h_step_hyp_18182 : matrixLinearDef_556 y ∈ matrix_linear_prop_lem_2132 L I := by rw [hI]; exact Submodule.mem_top
    simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at h_step_hyp_18182
    exact h_step_hyp_18182 _ ha
  rw [matrix_linear_eq_lem_10360 H a hy] at hy'
  have := I.smul_mem (χ a)⁻¹ hy'
  rwa [smul_smul, inv_mul_cancel₀ hχ, one_smul] at this

def IsMatrixLinearMemPred66 (I : CoreArithmeticNs2466 n K) : Finset (Weight K H (MatrixLinearStruct372 L K)) :=
  Finset.univ.filter fun α => α.IsNonZero ∧ ∀ y ∈ rootSpace H α, matrixLinearDef_556 y ∈ I

variable {H} in
theorem matrix_linear_mem_lem_2408 {I : CoreArithmeticNs2466 n K} (hI : matrix_linear_prop_lem_2132 L I = ⊤) {α : Weight K H (MatrixLinearStruct372 L K)} (hα : α ∈ IsMatrixLinearMemPred66 H I) :
    matrixLinearDef_556 ((coroot α : H) : MatrixLinearStruct372 L K) ∈ I := by
  have hm := (mem_corootSpace (α : H → K) (x := coroot α)).mp (coroot_mem_corootSpace α)
  have := (Submodule.span_le (p := I.comap (matrixLinearDef_92 L K))).mpr ?_ hm
  · exact this
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hyI := (Finset.mem_filter.mp hα).2.2 y hy
  have h_mem_hyp_3560 : matrixLinearDef_556 z ∈ matrix_linear_prop_lem_2132 L I := by rw [hI]; exact Submodule.mem_top
  simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at h_mem_hyp_3560
  exact h_mem_hyp_3560 _ hyI

def injDef_60 (α : Weight K H (MatrixLinearStruct372 L K)) : ℕ := (Fintype.equivFin (Weight K H (MatrixLinearStruct372 L K)) α : ℕ)

theorem inj_eq_lem_478 : Function.Injective (injDef_60 H) := fun a b h =>
  (Fintype.equivFin _).injective (Fin.ext h)

def matrixLinearDef_1626 (α χ : Weight K H (MatrixLinearStruct372 L K)) : ℤ := chainBotCoeff α χ - chainTopCoeff α χ

theorem matrix_linear_eq_lem_12150 (α χ : Weight K H (MatrixLinearStruct372 L K)) : χ (coroot α) = (matrixLinearDef_1626 H α χ : K) := by
  rw [apply_coroot_eq_cast, matrixLinearDef_1626]

def polySumDef_10 (I : CoreArithmeticNs2466 n K) (χ : Weight K H (MatrixLinearStruct372 L K)) : ℤ[X] :=
  ∑ α ∈ IsMatrixLinearMemPred66 H I, Polynomial.C (matrixLinearDef_1626 H α χ) * Polynomial.X ^ injDef_60 H α

variable {H} in
theorem matrix_linear_ne_zero_lem_492 {I : CoreArithmeticNs2466 n K} {χ : Weight K H (MatrixLinearStruct372 L K)} (hχ : χ ∈ IsMatrixLinearMemPred66 H I) : polySumDef_10 H I χ ≠ 0 := by
  intro h0
  have hc := congrArg (fun p => p.coeff (injDef_60 H χ)) h0
  simp only [polySumDef_10, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single χ (fun α _ hα => if_neg (fun h => hα (inj_eq_lem_478 H h).symm))
    (fun h => absurd hχ h), if_pos rfl] at hc
  have h2 : χ (coroot χ) = 2 := root_apply_coroot (Finset.mem_filter.mp hχ).2.1
  rw [matrix_linear_eq_lem_12150, hc] at h2
  norm_num at h2

theorem prod_ne_zero_lem_40 (I : CoreArithmeticNs2466 n K) : ∃ t : ℕ, ∀ χ ∈ IsMatrixLinearMemPred66 H I, (polySumDef_10 H I χ).eval (t : ℤ) ≠ 0 := by
  have hQ : (∏ χ ∈ IsMatrixLinearMemPred66 H I, polySumDef_10 H I χ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun χ hχ => matrix_linear_ne_zero_lem_492 hχ
  by_contra h
  push Not at h
  apply hQ
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (t : ℤ)) Nat.cast_injective fun t => ?_
  obtain ⟨χ, hχ, h0⟩ := h t
  show Polynomial.IsRoot _ _
  rw [Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hχ h0

def sumDef_522 (I : CoreArithmeticNs2466 n K) (t : ℕ) : H := ∑ α ∈ IsMatrixLinearMemPred66 H I, ((t : K) ^ injDef_60 H α) • coroot α

theorem matrix_linear_eq_lem_5832 (I : CoreArithmeticNs2466 n K) (t : ℕ) (χ : Weight K H (MatrixLinearStruct372 L K)) :
    χ (sumDef_522 H I t) = (((polySumDef_10 H I χ).eval (t : ℤ) : ℤ) : K) := by
  rw [← Weight.toLinear_apply, sumDef_522, map_sum]
  simp only [map_smul, Weight.toLinear_apply, matrix_linear_eq_lem_12150, smul_eq_mul, polySumDef_10, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  push_cast
  exact Finset.sum_congr rfl fun α _ => by ring

variable {H} in
theorem sum_mem_lem_886 {I : CoreArithmeticNs2466 n K} (hI : matrix_linear_prop_lem_2132 L I = ⊤) (t : ℕ) : matrixLinearDef_556 ((sumDef_522 H I t : H) : MatrixLinearStruct372 L K) ∈ I := by
  have : ((sumDef_522 H I t : H) : MatrixLinearStruct372 L K) =
      ∑ α ∈ IsMatrixLinearMemPred66 H I, ((t : K) ^ injDef_60 H α) • ((coroot α : H) : MatrixLinearStruct372 L K) := by
    simp [sumDef_522]
  show ((sumDef_522 H I t : H) : MatrixLinearStruct372 L K) ∈ I.comap (matrixLinearDef_92 L K)
  rw [this]
  exact Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (matrix_linear_mem_lem_2408 hI hα)
end h_step_hyp_40548

section h_step_hyp_35870
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (MatrixLinearStruct372 L K)] {H : LieSubalgebra K (MatrixLinearStruct372 L K)} [H.IsCartanSubalgebra]

def matrixLinearDef_474 (H : LieSubalgebra K (MatrixLinearStruct372 L K)) [H.IsCartanSubalgebra] (I : CoreArithmeticNs2466 n K) (t : ℕ) : Module.End K (IsPolynomialRingsEqPred490 n K) :=
  (ad L K (matrixLinearDef_556 ((sumDef_522 H I t : H) : MatrixLinearStruct372 L K))).mulVecLin

theorem matrix_linear_eq_zero_lem_788 {I : CoreArithmeticNs2466 n K} (hI : matrix_linear_prop_lem_2132 L I = ⊤) {χ β : Weight K H (MatrixLinearStruct372 L K)} (hχ : χ ∈ IsMatrixLinearMemPred66 H I)
    (hβ : β.IsNonZero) (h_ideal_mem_hyp_56 : β ∉ IsMatrixLinearMemPred66 H I) : χ (coroot β) = 0 := by
  have h1 : β (coroot χ) = 0 := by
    by_contra h
    exact h_ideal_mem_hyp_56 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ, matrix_linear_mem_lem_2828 hI (matrix_linear_mem_lem_2408 hI hχ) h⟩)
  have h2 := LieModule.traceForm_comm K H (MatrixLinearStruct372 L K) (coroot χ) (coroot β)
  rw [traceForm_coroot, traceForm_coroot, h1] at h2
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero] at h2
  have coeff_ne_zero_of_val_lem := inv_ne_zero (root_apply_cartanEquivDual_symm_ne_zero (Finset.mem_filter.mp hχ).2.1)
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact (mul_eq_zero.mp h).resolve_left coeff_ne_zero_of_val_lem

theorem matrix_linear_eq_zero_lem_1608 {χ : Weight K H (MatrixLinearStruct372 L K)} (h : ¬ χ.IsNonZero) (a : H) : χ a = 0 := by
  have h' : χ.IsZero := by simpa [Weight.IsNonZero] using h
  exact congrFun h' a

theorem submodule_mem_lem_150 {I : CoreArithmeticNs2466 n K} (hI : matrix_linear_prop_lem_2132 L I = ⊤) (y : H) (hy : matrixLinearDef_556 (y : MatrixLinearStruct372 L K) ∈ I) :
    matrixLinearDef_556 (y : MatrixLinearStruct372 L K) ∈ Submodule.span K
      (((IsMatrixLinearMemPred66 H I).image fun α => matrixLinearDef_556 ((coroot α : H) : MatrixLinearStruct372 L K)) : Set (IsPolynomialRingsEqPred490 n K)) := by
  let ι : H →ₗ[K] IsPolynomialRingsEqPred490 n K := (matrixLinearDef_92 L K).comp (H.incl : H →ₗ[K] MatrixLinearStruct372 L K)
  have hι : ∀ z : H, ι z = matrixLinearDef_556 (z : MatrixLinearStruct372 L K) := fun _ => rfl
  have htop : ⨆ α : Weight K H (MatrixLinearStruct372 L K), ⨆ (_ : α.IsNonZero), (K ∙ coroot α) = (⊤ : Submodule K H) := by
    have := congrArg LieSubmodule.toSubmodule (biSup_corootSpace_eq_top (K := K) (H := H) (L := MatrixLinearStruct372 L K))
    simpa only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule,
      coe_corootSpace_eq_span_singleton] using this
  let PolynomialRingsNs994 : Submodule K H := Submodule.span K ((fun α => coroot α) '' ((IsMatrixLinearMemPred66 H I : Finset _) : Set (Weight K H (MatrixLinearStruct372 L K))))
  let PolynomialRingsNs2000 : Submodule K H := Submodule.span K ((fun α => coroot α) '' {β : Weight K H (MatrixLinearStruct372 L K) | β.IsNonZero ∧ β ∉ IsMatrixLinearMemPred66 H I})
  have hle : (⊤ : Submodule K H) ≤ PolynomialRingsNs994 ⊔ PolynomialRingsNs2000 := by
    rw [← htop]
    refine iSup_le fun α => iSup_le fun hα => ?_
    rw [Submodule.span_singleton_le_iff_mem]
    by_cases h_step_hyp_47452 : α ∈ IsMatrixLinearMemPred66 H I
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨α, h_step_hyp_47452, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨α, ⟨hα, h_step_hyp_47452⟩, rfl⟩)
  obtain ⟨core_arithmetic_le_lem_1694, hy1, y2, hy2, hsum⟩ := Submodule.mem_sup.mp (hle (Submodule.mem_top : y ∈ ⊤))
  have val_fld_4958 : PolynomialRingsNs994 ≤ I.comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact matrix_linear_mem_lem_2408 hI (Finset.mem_coe.mp hα)
  have h_mem_hyp_2662 : ι y2 ∈ I := by
    have : y2 = y - core_arithmetic_le_lem_1694 := by rw [← hsum]; abel
    rw [this, map_sub]
    exact sub_mem hy (val_fld_4958 hy1)
  have hz : ∀ χ : Weight K H (MatrixLinearStruct372 L K), χ y2 = 0 := by
    intro χ
    by_cases h_le_hyp_8654 : χ.IsNonZero
    · by_cases h_mem_hyp_1272 : χ ∈ IsMatrixLinearMemPred66 H I
      · have polynomial_rings_le_lem_644 : PolynomialRingsNs2000 ≤ LinearMap.ker (Weight.toLinear K H (MatrixLinearStruct372 L K) χ) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨β, ⟨hβ, h_ideal_mem_hyp_56⟩, rfl⟩
          show Weight.toLinear K H (MatrixLinearStruct372 L K) χ (coroot β) = 0
          rw [Weight.toLinear_apply]
          exact matrix_linear_eq_zero_lem_788 hI h_mem_hyp_1272 hβ h_ideal_mem_hyp_56
        have := polynomial_rings_le_lem_644 hy2
        rwa [LinearMap.mem_ker, Weight.toLinear_apply] at this
      · by_contra h
        exact h_mem_hyp_1272 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_le_hyp_8654, matrix_linear_mem_lem_2828 hI h_mem_hyp_2662 h⟩)
    · exact matrix_linear_eq_zero_lem_1608 h_le_hyp_8654 y2
  have h_le_hyp_5294 : y2 = 0 := by
    have hm : y2 ∈ ⨅ χ : Weight K H (MatrixLinearStruct372 L K), χ.ker := by
      refine Submodule.mem_iInf _ |>.mpr fun χ => ?_
      simp only [Weight.ker, LinearMap.mem_ker, Weight.toLinear_apply]
      exact hz χ
    rw [iInf_ker_weight_eq_bot] at hm
    exact (Submodule.mem_bot K).mp hm
  have h_step_hyp_19990 : y = core_arithmetic_le_lem_1694 := by rw [← hsum, h_le_hyp_5294, add_zero]
  have h_eq_hyp_5116 : PolynomialRingsNs994 ≤ (Submodule.span K
      (((IsMatrixLinearMemPred66 H I).image fun α => matrixLinearDef_556 ((coroot α : H) : MatrixLinearStruct372 L K)) : Set (IsPolynomialRingsEqPred490 n K))).comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hα)))
  rw [← hι, h_step_hyp_19990]
  exact h_eq_hyp_5116 hy1

theorem matrix_linear_eq_zero_lem_1596 {I : CoreArithmeticNs2466 n K} (hI : matrix_linear_prop_lem_2132 L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ IsMatrixLinearMemPred66 H I, χ (sumDef_522 H I t) ≠ 0)
    {α : Weight K H (MatrixLinearStruct372 L K)} (hα : α ∈ IsMatrixLinearMemPred66 H I) (v : IsPolynomialRingsEqPred490 n K) :
    ad L K (matrixLinearDef_556 ((coroot α : H) : MatrixLinearStruct372 L K)) *ᵥ aeval (matrixLinearDef_474 H I t) (matrixLinearDef_932 (matrixLinearDef_474 H I t) 0) v = 0 := by
  refine matrix_linear_prop_lem_2046 H (P := fun v => ad L K (matrixLinearDef_556 ((coroot α : H) : MatrixLinearStruct372 L K)) *ᵥ
      aeval (matrixLinearDef_474 H I t) (matrixLinearDef_932 (matrixLinearDef_474 H I t) 0) v = 0) (by simp)
    (fun a b ha hb => by rw [map_add, Matrix.mulVec_add, ha, hb, add_zero]) ?_ v
  intro χ y hy
  have h_step_hyp_28484 : matrixLinearDef_556 y ∈ (matrixLinearDef_474 H I t).eigenspace (χ (sumDef_522 H I t)) := by
    rw [Module.End.mem_eigenspace_iff, matrixLinearDef_474, Matrix.mulVecLin_apply, matrix_linear_eq_lem_10360 H _ hy]
  show ad L K (matrixLinearDef_556 ((coroot α : H) : MatrixLinearStruct372 L K)) *ᵥ aeval (matrixLinearDef_474 H I t) (matrixLinearDef_932 (matrixLinearDef_474 H I t) 0) (matrixLinearDef_556 y) = 0
  rw [matrix_linear_eq_lem_9816 h_step_hyp_28484]
  by_cases hy0 : matrixLinearDef_556 y = 0
  · rw [hy0, smul_zero, Matrix.mulVec_zero]
  have hS := matrix_linear_mem_lem_1056 h_step_hyp_28484 hy0
  by_cases h_step_hyp_1926 : χ (sumDef_522 H I t) = 0
  · have h_step_hyp_54714 : χ (coroot α) = 0 := by
      by_cases h_le_hyp_8654 : χ.IsNonZero
      · by_contra h
        exact hreg χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_le_hyp_8654, matrix_linear_mem_lem_2828 hI (matrix_linear_mem_lem_2408 hI hα) h⟩) h_step_hyp_1926
      · exact matrix_linear_eq_zero_lem_1608 h_le_hyp_8654 _
    rw [Matrix.mulVec_smul, matrix_linear_eq_lem_10360 H _ hy, h_step_hyp_54714, zero_smul, smul_zero]
  · rw [matrix_linear_eq_zero_lem_1456 _ (Ne.symm h_step_hyp_1926) hS, zero_smul, Matrix.mulVec_zero]

theorem submodule_mem_lem_274 {I : CoreArithmeticNs2466 n K} (hI : matrix_linear_prop_lem_2132 L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ IsMatrixLinearMemPred66 H I, χ (sumDef_522 H I t) ≠ 0)
    (v : IsPolynomialRingsEqPred490 n K) (core_arithmetic_eq_lem_15176 : v ∈ I) :
    aeval (matrixLinearDef_474 H I t) (matrixLinearDef_932 (matrixLinearDef_474 H I t) 0) v ∈ Submodule.span K
      (((IsMatrixLinearMemPred66 H I).image fun α => matrixLinearDef_556 ((coroot α : H) : MatrixLinearStruct372 L K)) : Set (IsPolynomialRingsEqPred490 n K)) := by
  set S := Submodule.span K
      (((IsMatrixLinearMemPred66 H I).image fun α => matrixLinearDef_556 ((coroot α : H) : MatrixLinearStruct372 L K)) : Set (IsPolynomialRingsEqPred490 n K)) with h_step_hyp_43226
  have hnorm : ∀ m x : MatrixLinearStruct372 L K, matrixLinearDef_556 m ∈ I → matrixLinearDef_556 ⁅m, x⁆ ∈ I := by
    intro m x hm
    have hxn : matrixLinearDef_556 x ∈ matrix_linear_prop_lem_2132 L I := by rw [hI]; exact Submodule.mem_top
    simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hxn
    exact hxn _ hm
  let I' : LieIdeal K (MatrixLinearStruct372 L K) :=
    { toSubmodule := I.comap (matrixLinearDef_92 L K)
      lie_mem := fun {x m} hm => by
        show matrixLinearDef_556 ⁅x, m⁆ ∈ I
        rw [← lie_skew]
        exact I.neg_mem (hnorm m x hm) }
  have h_ideal_eq_hyp_2 := lieIdeal_eq_inf_cartan_sup_biSup_rootSpace (H := H) I'
  have hv' : (show MatrixLinearStruct372 L K from v) ∈ (I'.restr H).toSubmodule := core_arithmetic_eq_lem_15176
  rw [h_ideal_eq_hyp_2, LieSubmodule.sup_toSubmodule] at hv'
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
  rw [LieSubmodule.inf_toSubmodule] at hy
  have h_step_hyp_1522 : v = matrixLinearDef_556 (y + z) := hyz.symm
  change v = matrixLinearDef_556 y + matrixLinearDef_556 z at h_step_hyp_1522
  rw [h_step_hyp_1522, map_add]
  refine add_mem ?_ ?_
  ·
    have hyI : matrixLinearDef_556 y ∈ I := (Submodule.mem_inf.mp hy).1
    have h_eq_hyp_1518 : y ∈ H := (Submodule.mem_inf.mp hy).2
    have h_step_hyp_47926 : matrixLinearDef_474 H I t (matrixLinearDef_556 y) = 0 := by
      have h0 : ⁅(sumDef_522 H I t : H), (⟨y, h_eq_hyp_1518⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have := congrArg (fun w : H => matrixLinearDef_556 (w : MatrixLinearStruct372 L K)) h0
      simp only [LieSubalgebra.coe_bracket] at this
      exact this
    have h_step_hyp_28484 : matrixLinearDef_556 y ∈ (matrixLinearDef_474 H I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact h_step_hyp_47926
    rw [matrix_linear_eq_lem_9816 h_step_hyp_28484]
    by_cases hy0 : matrixLinearDef_556 y = 0
    · rw [hy0, smul_zero]; exact zero_mem _
    rw [matrix_linear_eq_lem_9028 _ (matrix_linear_mem_lem_1056 h_step_hyp_28484 hy0), one_smul]
    exact submodule_mem_lem_150 hI ⟨y, h_eq_hyp_1518⟩ hyI
  ·
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (matrixLinearDef_474 H I t) (matrixLinearDef_932 (matrixLinearDef_474 H I t) 0) (matrixLinearDef_556 z) ∈ S)
      hz (fun α z hz => ?_) (by rw [matrix_linear_eq_zero_lem_1212, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (matrixLinearDef_474 H I t) (matrixLinearDef_932 (matrixLinearDef_474 H I t) 0) (matrixLinearDef_556 a + matrixLinearDef_556 b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (matrixLinearDef_474 H I t) (matrixLinearDef_932 (matrixLinearDef_474 H I t) 0) (matrixLinearDef_556 z) ∈ S)
      hz (fun hle z hz => ?_) (by rw [matrix_linear_eq_zero_lem_1212, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (matrixLinearDef_474 H I t) (matrixLinearDef_932 (matrixLinearDef_474 H I t) 0) (matrixLinearDef_556 a + matrixLinearDef_556 b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    have h_mem_hyp_4336 : α.val ∈ IsMatrixLinearMemPred66 H I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, LieSubalgebra.isNonZero_coe_root α, fun y hy => hle hy⟩
    have h_step_hyp_28484 : matrixLinearDef_556 z ∈ (matrixLinearDef_474 H I t).eigenspace (α.val (sumDef_522 H I t)) := by
      rw [Module.End.mem_eigenspace_iff, matrixLinearDef_474, Matrix.mulVecLin_apply, matrix_linear_eq_lem_10360 H _ hz]
    rw [matrix_linear_eq_lem_9816 h_step_hyp_28484]
    by_cases h_step_hyp_21172 : matrixLinearDef_556 z = 0
    · rw [h_step_hyp_21172, smul_zero]; exact zero_mem _
    rw [matrix_linear_eq_zero_lem_1456 _ (Ne.symm (hreg _ h_mem_hyp_4336)) (matrix_linear_mem_lem_1056 h_step_hyp_28484 h_step_hyp_21172), zero_smul]
    exact zero_mem _
theorem matrix_linear_eq_lem_638 : IsSubmoduleExistsPred16 := by
  intro n L K _ _ _ I h_mem_hyp_2430 hI
  haveI := ideal_submodule_eq_zero_lem_6 L K h_mem_hyp_2430
  obtain ⟨x0, hx0⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := K) (L := MatrixLinearStruct372 L K)
  haveI : (LieSubalgebra.engel K x0).IsCartanSubalgebra := hx0
  have h_step_hyp_32212 : matrix_linear_prop_lem_2132 L I = ⊤ := hI.1.2
  obtain ⟨t, ht⟩ := prod_ne_zero_lem_40 (LieSubalgebra.engel K x0) I
  have hreg : ∀ χ ∈ IsMatrixLinearMemPred66 (LieSubalgebra.engel K x0) I, χ (sumDef_522 (LieSubalgebra.engel K x0) I t) ≠ 0 :=
    fun χ hχ => by rw [matrix_linear_eq_lem_5832]; exact_mod_cast ht χ hχ
  have h_eq_hyp_3448 := matrix_linear_eq_lem_10282 (LieSubalgebra.engel K x0) _ fun χ => ⟨_, matrix_linear_eq_lem_5832 (LieSubalgebra.engel K x0) I t χ⟩
  have hP0 : ∀ b, matrix_linear_le_of_matrix_lem_2 L K (matrixLinearDef_556 ((sumDef_522 (LieSubalgebra.engel K x0) I t : LieSubalgebra.engel K x0) : MatrixLinearStruct372 L K)) b = 0 →
      aeval (matrixLinearDef_474 (LieSubalgebra.engel K x0) I t) (matrixLinearDef_932 (matrixLinearDef_474 (LieSubalgebra.engel K x0) I t) 0) b = b := by
    intro b hb
    have hbe : b ∈ (matrixLinearDef_474 (LieSubalgebra.engel K x0) I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hb
    rw [matrix_linear_eq_lem_9816 hbe]
    by_cases h0 : b = 0
    · simp [h0]
    rw [matrix_linear_eq_lem_9028 _ (matrix_linear_mem_lem_1056 hbe h0), one_smul]
  refine ⟨_, sum_mem_lem_886 h_step_hyp_32212 t, h_eq_hyp_3448, (IsMatrixLinearMemPred66 (LieSubalgebra.engel K x0) I).image fun α =>
    matrixLinearDef_556 ((LieAlgebra.IsKilling.coroot α : LieSubalgebra.engel K x0) : MatrixLinearStruct372 L K), ?_, ?_⟩
  · intro a ha
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨matrix_linear_mem_lem_2408 h_step_hyp_32212 hα, matrix_linear_eq_lem_10282 _ _ fun χ => ⟨_, matrix_linear_eq_lem_12150 _ α χ⟩, fun b hb => ?_⟩
    rw [← hP0 b hb]
    exact matrix_linear_eq_zero_lem_1596 h_step_hyp_32212 t hreg hα b
  · intro b hb h_step_hyp_47926
    rw [← hP0 b h_step_hyp_47926]
    exact submodule_mem_lem_274 h_step_hyp_32212 t hreg b hb
end h_step_hyp_35870

end PureShimura.E7

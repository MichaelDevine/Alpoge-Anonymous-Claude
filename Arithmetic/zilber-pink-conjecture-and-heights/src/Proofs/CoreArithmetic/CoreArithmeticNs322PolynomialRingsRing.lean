import Proofs.TensorLiouville.NMatrixLinearLe
import Proofs.MatrixLinear.BMvpolyPolyCoeff
import Proofs.MatrixLinear.MatrixLinearNs844Lam

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.CoreArithmeticNs322
open Matrix Complex Filter Topology PureShimura.PolynomialRingsNs280 MatrixLinearNs642.B

section
variable {X κ ι : Type} (𝓡 : Subalgebra ℂ (X → ℂ))
def PolynomialRingsRingNs (A : X → Matrix κ κ ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡
def MatrixLinearNs2564 (v : X → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
variable {𝓡} {A B : X → Matrix κ κ ℂ} {v w : X → κ → ℂ}
theorem PolynomialRingsRingNs.const (C : Matrix κ κ ℂ) : PolynomialRingsRingNs 𝓡 fun _ => C := fun i j => 𝓡.algebraMap_mem (C i j)
theorem MatrixLinearNs2564.const (C : κ → ℂ) : MatrixLinearNs2564 𝓡 fun _ => C := fun i => 𝓡.algebraMap_mem (C i)
theorem PolynomialRingsRingNs.add (h : PolynomialRingsRingNs 𝓡 A) (k : PolynomialRingsRingNs 𝓡 B) : PolynomialRingsRingNs 𝓡 fun x => A x + B x := fun i j => add_mem (h i j) (k i j)
theorem PolynomialRingsRingNs.smul {c : X → ℂ} (k : c ∈ 𝓡) (h : PolynomialRingsRingNs 𝓡 A) : PolynomialRingsRingNs 𝓡 fun x => c x • A x := fun i j => mul_mem k (h i j)
theorem MatrixLinearNs2564.smul (c : ℂ) (h : MatrixLinearNs2564 𝓡 v) : MatrixLinearNs2564 𝓡 fun x => c • v x := fun i => 𝓡.smul_mem (h i) c
theorem MatrixLinearNs2564.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs2564 𝓡 v) : MatrixLinearNs2564 𝓡 fun x => -v x := fun i => neg_mem (h i)
theorem PolynomialRingsRingNs.mvpoly_poly_eq_lem_4 (h : PolynomialRingsRingNs 𝓡 A) : PolynomialRingsRingNs 𝓡 fun x => (A x)ᵀ := fun i j => h j i
theorem matrixLinearDef_806 [Fintype ι] {f g : ι → X → ℂ} (h : ∀ i, f i ∈ 𝓡) (k : ∀ i, g i ∈ 𝓡) : (fun x => ∑ i, f i x * g i x) ∈ 𝓡 := by
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun i _ => mul_mem (h i) (k i)
  convert this using 1
  ext
  simp
theorem PolynomialRingsRingNs.mul [Fintype κ] (h : PolynomialRingsRingNs 𝓡 A) (k : PolynomialRingsRingNs 𝓡 B) : PolynomialRingsRingNs 𝓡 fun x => A x * B x := fun i j => matrixLinearDef_806 (h i) fun l => k l j
theorem PolynomialRingsRingNs.matrix_linear_eq_lem_120 [Fintype κ] (h : PolynomialRingsRingNs 𝓡 A) (k : MatrixLinearNs2564 𝓡 v) : MatrixLinearNs2564 𝓡 fun x => A x *ᵥ v x := fun i => matrixLinearDef_806 (h i) k
theorem MatrixLinearNs2564.artin_galois_eq_lem_88 [Fintype ι] {c : X → ι → ℂ} (h : MatrixLinearNs2564 𝓡 c) (ξ : ι → κ → ℂ) : MatrixLinearNs2564 𝓡 fun x => ∑ j, c x j • ξ j := fun i => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact matrixLinearDef_806 h fun j => 𝓡.algebraMap_mem (ξ j i)
theorem MatrixLinearNs2564.ad {D : PolynomialRingsNs280} {v : X → IsPolynomialRingsEqPred490 D.n ℂ} (h : MatrixLinearNs2564 𝓡 v) : PolynomialRingsRingNs 𝓡 fun x => ad D.L ℂ (v x) := fun i j => by
  simp only [PureShimura.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact matrixLinearDef_806 h fun k => 𝓡.algebraMap_mem ((D.L.c k).map (Int.cast : ℤ → ℂ) i j)
theorem MatrixLinearNs2564.e2 {D : PolynomialRingsNs280} {v : X → IsPolynomialRingsEqPred490 D.n ℂ} (h : MatrixLinearNs2564 𝓡 v) : PolynomialRingsRingNs 𝓡 fun x => D.e2 (v x) := by
  simp only [PolynomialRingsNs280.e2, pow_two]
  exact ((PolynomialRingsRingNs.const 1).add h.ad).add (PolynomialRingsRingNs.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) (h.ad.mul h.ad))
end

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype κ]
def coreArithmeticDef_1116 (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' a b := AnalyticAt.mul a b
  add_mem' a b := AnalyticAt.add a b
  algebraMap_mem' _ := analyticAt_const
theorem core_arithmetic_iff_lem_476 {x : E} {v : E → κ → ℂ} : MatrixLinearNs2564 (coreArithmeticDef_1116 x) v ↔ AnalyticAt ℂ v x := (analyticAt_pi_iff (f := fun i w => v w i)).symm
theorem PolynomialRingsRingNs.matrix_linear_eq_lem_6810 {x : E} {A : E → κ → κ → ℂ} (h : PolynomialRingsRingNs (coreArithmeticDef_1116 x) A) : AnalyticAt ℂ A x :=
  (analyticAt_pi_iff (f := fun i w => A w i)).2 fun i => core_arithmetic_iff_lem_476.1 (h i)
theorem deriv_eq_lem_6 {Φ : E → F} {ψ : ℂ → F} {x V : E} {c : F} (a : DifferentiableAt ℂ Φ x) (b : DifferentiableAt ℂ ψ 0)
    (e : ∀ t : ℂ, Φ (x + t • V) = c + t • ψ t) : fderiv ℂ Φ x V = ψ 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • V) V 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add x
  have h2 : HasDerivAt (fun t : ℂ => c + t • ψ t) (ψ 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_smul b.hasDerivAt).const_add c
  rw [← funext e] at h2
  exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h2
end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {A E X : Matrix κ κ ℂ} {c : ℂ} {v : κ → ℂ}
def injDef_100 (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (I • A - A ^ 2)
def matrix_linear_prop_lem_28 (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := -((2 : ℂ)⁻¹ • (I • A + A ^ 2))
theorem core_arithmetic_eq_zero_lem_236 (h : X * A = -I • X) : X * injDef_100 A = X ∧ X * matrix_linear_prop_lem_28 A = 0 := by
  have := I_mul_I
  simp only [injDef_100, matrix_linear_prop_lem_28, mul_neg, mul_smul_comm, mul_sub, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  constructor <;> match_scalars <;> grind
theorem core_arithmetic_eq_lem_3660 (h : X * A = I • X) : X * matrix_linear_prop_lem_28 A = X := by
  have := I_mul_I
  simp only [matrix_linear_prop_lem_28, mul_neg, mul_smul_comm, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  match_scalars
  grind
theorem core_arithmetic_eq_lem_25422 (h : A *ᵥ v = I • v) : matrix_linear_prop_lem_28 A *ᵥ v = v := by
  have := I_mul_I
  simp only [matrix_linear_prop_lem_28, neg_mulVec, smul_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul]
  match_scalars
  grind
theorem core_arithmetic_eq_zero_lem_154 (h : A *ᵥ v = 0) : injDef_100 A *ᵥ v = 0 := by
  simp only [injDef_100, smul_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_self]
theorem matrix_eq_lem_2502 (h : A * X = X * E) : injDef_100 A * X = X * injDef_100 E := by
  simp only [injDef_100, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, pow_two, mul_assoc, h]
  rw [← mul_assoc A, h, mul_assoc]
theorem tensor_liouville_eq_lem_36 (A : Matrix κ κ ℂ) : I • (matrix_linear_prop_lem_28 A - injDef_100 A) = A := by
  have := I_mul_I
  rw [matrix_linear_prop_lem_28, injDef_100]
  match_scalars <;> grind
variable (h : A ^ 3 = -A)
include h
theorem matrix_linear_eq_of_matrix_lem_1010 : injDef_100 A * A = -I • injDef_100 A := by
  have := I_mul_I
  rw [injDef_100, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem matrix_eq_lem_502 : matrix_linear_prop_lem_28 A * A = I • matrix_linear_prop_lem_28 A := by
  have := I_mul_I
  rw [matrix_linear_prop_lem_28, neg_mul, smul_mul_assoc, add_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem core_arithmetic_eq_zero_lem_696 : injDef_100 A * injDef_100 A = injDef_100 A := (core_arithmetic_eq_zero_lem_236 (matrix_linear_eq_of_matrix_lem_1010 h)).1
theorem matrix_linear_eq_zero_of_det_lem (e : X * A = c • X) (hc : c * c = -4) : X = 0 := by
  have := congrArg (X * ·) h
  simp only [pow_three', ← mul_assoc, e, smul_mul_assoc, smul_smul, mul_neg] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem core_arithmetic_eq_zero_lem_1024 (e : A *ᵥ v = c • v) (hc : c * c = -4) : v = 0 := by
  have := congrArg (· *ᵥ v) h
  simp only [pow_three', ← mulVec_mulVec, e, mulVec_smul, smul_smul, neg_mulVec] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem matrix_eq_zero_lem_152 (e : injDef_100 A *ᵥ v = v) : A *ᵥ v = -I • v := by
  rw [← e, mulVec_mulVec, ← matrix_eq_lem_2502 rfl, matrix_linear_eq_of_matrix_lem_1010 h, smul_mulVec]
omit h
theorem mvpoly_poly_deg_eq_lem_6 {MatrixLinearNs1438 h_eq_hyp_4344 CoreArithmeticNs3162 CombinatoricsGraphNs470 C : Matrix κ κ ℂ} (h1 : h_eq_hyp_4344 * CombinatoricsGraphNs470 = h_eq_hyp_4344) (h2 : CombinatoricsGraphNs470 * h_eq_hyp_4344 = CombinatoricsGraphNs470) (h3 : CoreArithmeticNs3162 * MatrixLinearNs1438 = MatrixLinearNs1438) (h4 : MatrixLinearNs1438 * CoreArithmeticNs3162 = CoreArithmeticNs3162)
    (a : CombinatoricsGraphNs470 * CoreArithmeticNs3162 = 0) (b : CoreArithmeticNs3162 * CoreArithmeticNs3162 = CoreArithmeticNs3162) (c : CombinatoricsGraphNs470 * CombinatoricsGraphNs470 = CombinatoricsGraphNs470)
    (e : C = (CoreArithmeticNs3162 - CombinatoricsGraphNs470) * (MatrixLinearNs1438 - h_eq_hyp_4344) - (MatrixLinearNs1438 - h_eq_hyp_4344) * (CoreArithmeticNs3162 - CombinatoricsGraphNs470) - (MatrixLinearNs1438 - h_eq_hyp_4344) + (CoreArithmeticNs3162 - CombinatoricsGraphNs470)) :
    (CoreArithmeticNs3162 - CombinatoricsGraphNs470) * C - C * (CoreArithmeticNs3162 - CombinatoricsGraphNs470) = C + C := by
  have e1 : CombinatoricsGraphNs470 * MatrixLinearNs1438 = 0 := by rw [← h3, ← mul_assoc, a, zero_mul]
  have e2 : h_eq_hyp_4344 * CoreArithmeticNs3162 = 0 := by rw [← h1, mul_assoc, a, mul_zero]
  obtain rfl : C = MatrixLinearNs1438 * CombinatoricsGraphNs470 - CoreArithmeticNs3162 * h_eq_hyp_4344 := by
    simp only [e, mul_sub, sub_mul, h1, h2, h3, h4, e1, e2]
    abel
  linear_combination (norm := noncomm_ring) h3 * CombinatoricsGraphNs470 - b * h_eq_hyp_4344 - e1 * CombinatoricsGraphNs470 + a * h_eq_hyp_4344 - MatrixLinearNs1438 * a + CoreArithmeticNs3162 * e2 + MatrixLinearNs1438 * c - CoreArithmeticNs3162 * h1
theorem det_ne_zero_lem_136 (u : A.det ≠ 0) (e : A * X = A * E) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_left_cancel e
theorem det_eq_lem_66 (u : A.det ≠ 0) (e : X * A = E * A) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_right_cancel e
end

variable {D : PolynomialRingsNs280} {a b : IsPolynomialRingsEqPred490 D.n ℂ}
theorem core_arithmetic_iff_lem_534 : 2 * I * (2 * I) = -4 ∧ -2 * I * (-2 * I) = -4 := by have := I_mul_I; grind
theorem matrix_inj_exists_lem {R : Type} [Field R] [CharZero R] : Function.Injective (ad D.L R) :=
  (injective_iff_map_eq_zero (matrixDef_478 D.L R)).2 fun _ => matrix_linear_eq_zero_lem_210 D.mem
theorem matrix_linear_eq_zero_lem_986 {R : Type} [Field R] [CharZero R] (x : IsPolynomialRingsEqPred490 D.n R) : ad D.L R x *ᵥ x = 0 :=
  matrix_linear_eq_zero_lem_210 D.mem (by rw [matrix_linear_eq_lem_4996, sub_self])
theorem core_arithmetic_eq_lem_13730 (a : IsPolynomialRingsEqPred490 D.n ℂ) : (injDef_100 (ad D.L ℂ a))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * matrix_linear_prop_lem_28 (ad D.L ℂ a) := by
  have t : (ad D.L ℂ a)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * -ad D.L ℂ a := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left (matrix_eq_zero_lem_202 a)
  rw [show (injDef_100 (ad D.L ℂ a))ᵀ = injDef_100 (ad D.L ℂ a)ᵀ by simp only [injDef_100, transpose_smul, transpose_sub, transpose_pow], matrix_eq_lem_2502 t,
    injDef_100, matrix_linear_prop_lem_28, neg_sq]
  congr 1
  module

theorem convexMeasureDef_370 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h1 : injDef_100 (ad D.L ℂ a) * injDef_100 (ad D.L ℂ b) = injDef_100 (ad D.L ℂ a))
    (h2 : injDef_100 (ad D.L ℂ b) * injDef_100 (ad D.L ℂ a) = injDef_100 (ad D.L ℂ b)) : ad D.L ℂ b *ᵥ (b - a) = I • (b - a) := by
  have t : ∀ {a b}, injDef_100 (ad D.L ℂ a) * injDef_100 (ad D.L ℂ b) = injDef_100 (ad D.L ℂ a) → matrix_linear_prop_lem_28 (ad D.L ℂ b) * matrix_linear_prop_lem_28 (ad D.L ℂ a) = matrix_linear_prop_lem_28 (ad D.L ℂ a) :=
    fun h => det_ne_zero_lem_136 (det_ne_zero_lem_14 D.mem) (by rw [← mul_assoc, ← core_arithmetic_eq_lem_13730, mul_assoc, ← core_arithmetic_eq_lem_13730, ← mul_assoc, ← transpose_mul, h])
  have := I_mul_I
  refine sub_eq_zero.1 (core_arithmetic_eq_zero_lem_1024 hb (matrix_inj_exists_lem ?_) core_arithmetic_iff_lem_534.1)
  have e := mvpoly_poly_deg_eq_lem_6 h1 h2 (t h1) (t h2) (core_arithmetic_eq_zero_lem_236 (matrix_linear_eq_of_matrix_lem_1010 hb)).2 (core_arithmetic_eq_lem_3660 (matrix_eq_lem_502 hb)) (core_arithmetic_eq_zero_lem_696 hb)
    (C := ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a))) (by
      rw [matrix_linear_eq_lem_13338 (_ - _), map_sub, map_smul, ← matrix_linear_eq_lem_13338 (_ *ᵥ _), matrix_linear_eq_lem_4996, matrix_linear_eq_lem_13338 (_ - _), map_sub, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338]
      have matrix_linear_eq_lem_13958 := tensor_liouville_eq_lem_36 (ad D.L ℂ a)
      have artin_galois_le_lem_2990 := tensor_liouville_eq_lem_36 (ad D.L ℂ b)
      generalize matrix_linear_prop_lem_28 (ad D.L ℂ a) - injDef_100 (ad D.L ℂ a) = S at *
      generalize matrix_linear_prop_lem_28 (ad D.L ℂ b) - injDef_100 (ad D.L ℂ b) = T at *
      rw [← matrix_linear_eq_lem_13958, ← artin_galois_le_lem_2990]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul]
      match_scalars <;> grind)
  rw [matrix_linear_eq_lem_4996, matrix_linear_eq_lem_13338 (_ • _), map_smul, ← matrix_linear_eq_lem_13338]
  generalize ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a)) = C at *
  rw [← tensor_liouville_eq_lem_36 (ad D.L ℂ b), smul_mul_assoc, mul_smul_comm, ← smul_sub, e]
  module

theorem core_arithmetic_eq_lem_21722 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : injDef_100 (ad D.L ℂ b) *ᵥ a = 0) :
    injDef_100 (ad D.L ℂ b) * ad D.L ℂ a * injDef_100 (ad D.L ℂ b) = injDef_100 (ad D.L ℂ b) * ad D.L ℂ a := by
  rw [injDef_100, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec] at h
  have e := congrArg (matrixDef_478 D.L ℂ) h
  rw [map_smul, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338, matrix_linear_eq_lem_4996 b (_ *ᵥ _)] at e
  have k := matrix_linear_eq_zero_of_det_lem hb (X := injDef_100 (ad D.L ℂ b) * ad D.L ℂ (ad D.L ℂ b *ᵥ a)) (by
    rw [mul_assoc, eq_sub_of_add_eq' (add_eq_of_eq_sub e), mul_sub, ← mul_assoc, matrix_linear_eq_of_matrix_lem_1010 hb, smul_mul_assoc, mul_smul_comm]
    module) core_arithmetic_iff_lem_534.2
  rw [matrix_linear_eq_lem_4996, mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, matrix_linear_eq_of_matrix_lem_1010 hb, smul_mul_assoc] at k
  exact (core_arithmetic_eq_zero_lem_236 k.symm).1

theorem core_arithmetic_eq_zero_lem_684 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : injDef_100 (ad D.L ℂ b) *ᵥ a = a) : ad D.L ℂ a * injDef_100 (ad D.L ℂ b) = 0 := by
  have e := congrArg (matrixDef_478 D.L ℂ) (matrix_eq_zero_lem_152 hb h)
  rw [map_smul, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338, matrix_linear_eq_lem_4996] at e
  refine mvpoly_poly_coeff_eq_lem_76 fun _ v => congrArg _ ((core_arithmetic_eq_zero_lem_1024 hb ?_ core_arithmetic_iff_lem_534.2).trans (zero_mulVec v).symm)
  rw [mulVec_mulVec, ← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, ← matrix_eq_lem_2502 rfl, matrix_linear_eq_of_matrix_lem_1010 hb, smul_mul_assoc,
    mul_smul_comm, add_mulVec, smul_mulVec]
  module

theorem matrix_eq_lem_994 (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.artinGaloisDef_152 y = (ad D.L ℝ y).map ofReal := by
  ext p q
  simp only [artinGaloisDef_152, mvpoly_poly_eq_lem_10, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast]
theorem convex_measure_iff_lem_96 {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h
theorem convexMeasureDef_696 {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) : ad D.L ℂ (mvpoly_poly_eq_lem_10 y) ^ 3 = -ad D.L ℂ (mvpoly_poly_eq_lem_10 y) := by
  have := congrArg ofRealHom.mapMatrix (convex_measure_iff_lem_96 h).1
  rw [map_pow, map_neg] at this
  exact (congrArg (fun A => A ^ 3 = -A) (matrix_eq_lem_994 y)).mpr this

section
variable {R : Type} [CommRing R] {g g' : CoreArithmeticNs1920 D.n R}
theorem matrix_linear_eq_zero_lem_90 : MatrixLinearNs34 D (1 : CoreArithmeticNs1920 D.n R) := ⟨by simp, fun x => by simp⟩
theorem matrix_linear_eq_lem_2506 (h : MatrixLinearNs34 D g) (k : MatrixLinearNs34 D g') : MatrixLinearNs34 D (g * g') := ⟨by rw [det_mul]; exact h.1.mul k.1, fun x => by
  rw [mul_assoc, k.2, ← mul_assoc, h.2, mulVec_mulVec, mul_assoc]⟩
theorem matrix_linear_eq_lem_110 (h : MatrixLinearNs34 D g) (i : g * g' = 1) : MatrixLinearNs34 D g' := ⟨isUnit_det_of_left_inverse i, fun x => by
  have := h.2 (g' *ᵥ x)
  rw [mulVec_mulVec, i, one_mulVec] at this
  rw [← mul_one (g' * _), ← i, ← mul_assoc, mul_assoc g', ← this, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]⟩
theorem core_arithmetic_mem_lem_822 (h : MatrixLinearNs34 D g) : gᵀ * matrix_linear_mem_lem_2370 D.L R * g = matrix_linear_mem_lem_2370 D.L R := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, ← mul_one (_ * ad _ _ (g *ᵥ v)),
    ← mul_nonsing_inv g h.1, ← mul_assoc, mul_assoc _ _ g, ← h.2, ← mul_assoc, ← h.2, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, nonsing_inv_mul g h.1, one_mul]
end

theorem det_ne_zero_lem_2 {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : x ∈ D.X) : IsTensorLiouvilleMemPred2 D 1 x x := ⟨h, by simp⟩

theorem matrix_linear_iff_lem_826 {y₀ y₁ : IsPolynomialRingsEqPred490 D.n ℝ} (h₀ : y₀ ∈ D.X) (h₁ : y₁ ∈ D.X) {k : CoreArithmeticNs1920 D.n ℂ} (u : MatrixLinearNs34 D k)
    (d : (D.pm y₁ * k * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)).det ≠ 0) (e : D.pm y₁ *ᵥ k *ᵥ mvpoly_poly_eq_lem_10 y₀ = 0) :
    IsTensorLiouvilleMemPred2 D k y₀ y₁ := by
  have f : D.pm y₁ * _ * D.pm y₁ = D.pm y₁ * _ := core_arithmetic_eq_lem_21722 (convexMeasureDef_696 h₁) e
  have q : _ = k * D.pm y₀ := matrix_eq_lem_2502 (u.2 (mvpoly_poly_eq_lem_10 y₀)).symm
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := core_arithmetic_eq_zero_lem_696 (convexMeasureDef_696 h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := core_arithmetic_eq_zero_lem_696 (convexMeasureDef_696 h₁)
  have g1 : D.pm y₁ * injDef_100 (ad D.L ℂ (k *ᵥ mvpoly_poly_eq_lem_10 y₀)) * D.pm y₁ = D.pm y₁ * injDef_100 (ad D.L ℂ (k *ᵥ mvpoly_poly_eq_lem_10 y₀)) := by
    generalize ad D.L ℂ (k *ᵥ mvpoly_poly_eq_lem_10 y₀) = A at *
    have : D.pm y₁ * (A * A) * D.pm y₁ = D.pm y₁ * (A * A) := by
      linear_combination (norm := noncomm_ring) D.pm y₁ * A * f + f * A - f * A * D.pm y₁
    simp only [injDef_100, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, pow_two, f, this]
  have i := mul_nonsing_inv k u.1
  suffices injDef_100 (ad D.L ℂ (k *ᵥ mvpoly_poly_eq_lem_10 y₀)) * D.pm y₁ = injDef_100 (ad D.L ℂ (k *ᵥ mvpoly_poly_eq_lem_10 y₀)) ∧
      D.pm y₁ * injDef_100 (ad D.L ℂ (k *ᵥ mvpoly_poly_eq_lem_10 y₀)) = D.pm y₁ from ⟨h₁, core_arithmetic_eq_lem_25422 (convexMeasureDef_370 (convexMeasureDef_696 h₁) this.1 this.2)⟩
  generalize injDef_100 (ad D.L ℂ (k *ᵥ mvpoly_poly_eq_lem_10 y₀)) = Q at *
  generalize D.pm y₀ = P₀ at *
  generalize D.pm y₁ = P₁ at *
  generalize k⁻¹ = k' at *
  have q' : Q = k * P₀ * k' := by rw [← q, mul_assoc, i, mul_one]
  have r : P₀ * k' * P₁ = P₀ * k' := det_ne_zero_lem_136 d (by
    linear_combination (norm := noncomm_ring) g1 - P₁ * q' * (P₁ - 1) + (P₁ * k - (1 - P₁)) * s₀ * k' * (P₁ - 1))
  have r' : Q * P₁ = Q := by rw [q', mul_assoc k, mul_assoc k, r]
  refine ⟨r', det_eq_lem_66 d ?_⟩
  linear_combination (norm := noncomm_ring) P₁ * r' * (k * P₀ - (1 - P₀)) + P₁ * q * P₀ + P₁ * k * s₀
    - s₁ * (k * P₀ - (1 - P₀))

end PureShimura.N.CoreArithmeticNs322

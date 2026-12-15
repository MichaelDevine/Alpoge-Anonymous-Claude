import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1032.PolynomialRingsNs186.PolynomialRingsNs1242

open Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

lemma mvpoly_poly_eq_lem_864 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : ℂ) (y : Space2 N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := hp (MvPolynomial.mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
  ring

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1078 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N) (a : ℂ)
    (c : Space2 R) : schemes_curves_prop_lem_8 σ y (a • c) = a • schemes_curves_prop_lem_8 σ y c := by
  funext l
  simp only [schemes_curves_prop_lem_8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_mem_of_mvpoly_poly_lem_32 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N) {ι : Type}
    (s : Finset ι) (c : ι → Space2 R) : schemes_curves_prop_lem_8 σ y (∑ i ∈ s, c i) = ∑ i ∈ s, schemes_curves_prop_lem_8 σ y (c i) := by
  funext l
  simp only [schemes_curves_prop_lem_8, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1256 {R P d : ℕ} {σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous d) (a : ℂ) (y : Space2 N) (c : Space2 R) :
    schemes_curves_prop_lem_8 σ (a • y) c = a ^ d • schemes_curves_prop_lem_8 σ y c := by
  funext l
  simp only [schemes_curves_prop_lem_8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mvpoly_poly_eq_lem_864 (hσ _ l)]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma polynomial_rings_eq_lem_4638 (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : Space2 N) (c : Space2 C.R) :
    schemes_curves_prop_lem_8 C.field (a • y) (a ^ ((1 : ℤ) - C.e) • c) = a • schemes_curves_prop_lem_8 C.field y c := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1078, polynomial_rings_eq_of_mvpoly_poly_lem_1256 C.degrees.1, smul_smul]
  congr 1
  rw [← zpow_natCast, ← zpow_add₀ ha]
  simp

lemma polynomial_rings_eq_lem_5208 (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : Space2 N) (c : Fin n → Space2 C.R) :
    C.mvpolyPolyCoeffDef (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = a ^ (C.k + 1) • C.mvpolyPolyCoeffDef y c := by
  have core_arithmetic_eq_lem_15176 : ∀ d, schemes_curves_prop_lem_8 C.value (a • y) (a ^ ((1 : ℤ) - C.e) • d) = a ^ (C.k + 1) • schemes_curves_prop_lem_8 C.value y d := by
    intro d
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1078, polynomial_rings_eq_of_mvpoly_poly_lem_1256 C.degrees.2.1, smul_smul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ha]
    congr 1
    push_cast
    ring
  funext a' l
  refine Fin.cases ?_ (fun j => ?_) a'
  · simp [Pair.mvpolyPolyCoeffDef, mvpoly_poly_eq_lem_864 (C.degrees.2.2 l)]
  · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ, Pi.smul_apply]
    rw [core_arithmetic_eq_lem_15176]
    rfl

lemma polynomial_rings_eq_lem_7130 (hC : IsMvpolyPolyCompactIffPred) {C : Pair N n} {y : Space2 N}
    {c : Fin n → Space2 C.R} {a : ℂ} (ha : a ≠ 0) (h : C.LinearRecurrenceNs4 y c) :
    C.LinearRecurrenceNs4 (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) := by
  refine ⟨((hC N n C.toCone).2.2 y h.1).1 a ha |>.1, ?_⟩
  rw [polynomial_rings_eq_lem_5208 C ha]
  exact h.2.units_smul (fun _ => Units.mk0 _ (pow_ne_zero _ ha))

lemma polynomial_rings_eq_of_mvpoly_poly_lem_758 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (b : Space2 R) :
    Continuous fun z : Space2 N => schemes_curves_prop_lem_8 σ z b := by
  refine continuous_pi fun l => ?_
  simp only [schemes_curves_prop_lem_8]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)

lemma polynomial_rings_eq_of_cont_lem_6 (C : Pair N n) (c : Fin n → Space2 C.R) :
    Continuous fun z : Space2 N => C.mvpolyPolyCoeffDef z c := by
  unfold Pair.mvpolyPolyCoeffDef
  exact Continuous.finCons (continuous_pi fun a => (MvPolynomial.continuous_eval _))
    (continuous_pi fun j => polynomial_rings_eq_of_mvpoly_poly_lem_758 _ _)

lemma norm_eq_lem_112 (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (a : ℂ) (V : Space2 N) :
    C.sum_eq_lem_32 δ φ y (a • V) = ‖a‖ ^ 2 * C.sum_eq_lem_32 δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [convexMeasureDef_116, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖a‖ : ℂ) ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

lemma polynomial_rings_eq_zero_lem_294 (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (a : ℂ) : C.sum_eq_lem_32 δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  simpa using norm_eq_lem_112 hF (δ := δ) hφ hy 0 0

end Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1032.PolynomialRingsNs186.PolynomialRingsNs1242

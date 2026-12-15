import Mathlib
import Proofs.CoreArithmetic.ExplicitBoundsCommRingDerivSuppCoeff

noncomputable section

namespace ExplicitBounds

open Polynomial

variable {R : Type} [CommRing R]

def CoreArithmeticNs1364 (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def IsMatrixLinearLePred90 (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def polynomial_rings_prop_lem_984 (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def polynomialRingsDef_182 (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

theorem matrix_linear_eq_lem_4354 (P Q : R[X][X]) (e : ℕ × ℕ) :
    polynomialRingsDef_182 (P + Q) e = polynomialRingsDef_182 P e + polynomialRingsDef_182 Q e := by
  simp [polynomialRingsDef_182]

theorem matrix_linear_eq_zero_lem_834 (P : R[X][X]) (e : ℕ × ℕ) : polynomialRingsDef_182 (-P) e = -polynomialRingsDef_182 P e := by
  simp [polynomialRingsDef_182]

theorem sum_eq_zero_lem_220 (e : ℕ × ℕ) : polynomialRingsDef_182 (0 : R[X][X]) e = 0 := by
  simp [polynomialRingsDef_182]

theorem sum_mem_lem_796 {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    polynomialRingsDef_182 (∑ i ∈ s, f i) e = ∑ i ∈ s, polynomialRingsDef_182 (f i) e := by
  simp [polynomialRingsDef_182]

theorem coeff_eq_lem_410 (c : R) (P : R[X][X]) (e : ℕ × ℕ) :
    polynomialRingsDef_182 (C (C c) * P) e = c * polynomialRingsDef_182 P e := by
  simp [polynomialRingsDef_182, coeff_C_mul]

theorem core_arithmetic_eq_lem_8476 (e f : ℕ × ℕ) :
    polynomialRingsDef_182 (polynomial_rings_prop_lem_984 e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  by_cases h₁ : e₁ = f₁ <;> by_cases h₂ : e₂ = f₂ <;>
    simp [polynomialRingsDef_182, polynomial_rings_prop_lem_984, coeff_monomial, h₁, h₂]

theorem matrix_linear_eq_lem_9868 {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    polynomialRingsDef_182 (P.map (mapRingHom φ)) e = φ (polynomialRingsDef_182 P e) := by
  simp [polynomialRingsDef_182, coeff_map]

theorem artin_galois_eq_lem_3842 {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (polynomial_rings_prop_lem_984 e : R[X][X]).map (mapRingHom φ) = polynomial_rings_prop_lem_984 e := by
  simp [polynomial_rings_prop_lem_984]

theorem inj_prop_lem_118 (A T : ℕ) : Function.Injective (IsMatrixLinearLePred90 A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [IsMatrixLinearLePred90, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem submodule_le_lem_168 {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) :
    (IsMatrixLinearLePred90 A T k).1 ≤ A ∧ (IsMatrixLinearLePred90 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2,
    Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

theorem core_arithmetic_exists_lem_168 {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) :
    ∃ k, IsMatrixLinearLePred90 A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩),
    by simp [IsMatrixLinearLePred90]⟩

def sumDef_420 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * polynomial_rings_prop_lem_984 (IsMatrixLinearLePred90 A T k)

theorem sum_eq_lem_852 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    polynomialRingsDef_182 (sumDef_420 A T v) e = ∑ k, if IsMatrixLinearLePred90 A T k = e then v k else 0 := by
  simp only [sumDef_420, sum_mem_lem_796, coeff_eq_lem_410, core_arithmetic_eq_lem_8476, mul_ite, mul_one,
    mul_zero]

theorem core_arithmetic_eq_lem_17324 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R)
    (k : Fin ((A + 1) * (T + 1))) :
    polynomialRingsDef_182 (sumDef_420 A T v) (IsMatrixLinearLePred90 A T k) = v k := by
  rw [sum_eq_lem_852, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(inj_prop_lem_118 A T).ne hl]
  · simp

theorem core_arithmetic_eq_zero_lem_832 {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : polynomialRingsDef_182 (sumDef_420 A T v) e = 0 := by
  rw [sum_eq_lem_852]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  exact hk ▸ submodule_le_lem_168 k

theorem core_arithmetic_ne_zero_lem_432 {A T : ℕ} {P : R[X][X]} :
    CoreArithmeticNs1364 A T P ↔ ∀ e : ℕ × ℕ, polynomialRingsDef_182 P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h₁, h₂⟩ e he
    refine ⟨not_lt.mp fun h => he ?_, not_lt.mp fun h => he ?_⟩
    · simp [polynomialRingsDef_182, coeff_eq_zero_of_natDegree_lt (h₁.trans_lt h)]
    · exact coeff_eq_zero_of_natDegree_lt ((h₂ e.1).trans_lt h)
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      by_contra hc
      exact (h (i, j) hc).1.not_gt hi
    · by_contra hc
      exact (h (i, j) hc).2.not_gt hj

theorem core_arithmetic_prop_lem_3626 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) :
    CoreArithmeticNs1364 A T (sumDef_420 A T v) :=
  core_arithmetic_ne_zero_lem_432.mpr fun _ he => by_contra fun h => he (core_arithmetic_eq_zero_lem_832 v h)

theorem core_arithmetic_eq_lem_2046 {A T : ℕ} {P : R[X][X]} (hP : CoreArithmeticNs1364 A T P) :
    sumDef_420 A T (fun k => polynomialRingsDef_182 P (IsMatrixLinearLePred90 A T k)) = P := by
  ext i j
  change polynomialRingsDef_182 _ (i, j) = polynomialRingsDef_182 P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_168 (e := (i, j)) h.1 h.2
    rw [← hk, core_arithmetic_eq_lem_17324]
  · rw [core_arithmetic_eq_zero_lem_832 _ h]
    by_contra hc
    exact h (core_arithmetic_ne_zero_lem_432.mp hP (i, j) (Ne.symm hc))

theorem core_arithmetic_eq_zero_lem_532 {A T : ℕ} {P : R[X][X]} (hP : CoreArithmeticNs1364 A T P)
    (h : ∀ k, polynomialRingsDef_182 P (IsMatrixLinearLePred90 A T k) = 0) : P = 0 := by
  rw [← core_arithmetic_eq_lem_2046 hP]
  simp [h, sumDef_420]

theorem core_arithmetic_eq_lem_12120 {A T : ℕ} : CoreArithmeticNs1364 A T (0 : R[X][X]) :=
  ⟨by simp, fun _ => by simp⟩

theorem core_arithmetic_le_lem_6638 (e : ℕ × ℕ) : CoreArithmeticNs1364 e.1 e.2 (polynomial_rings_prop_lem_984 e : R[X][X]) := by
  refine core_arithmetic_ne_zero_lem_432.mpr fun f hf => ?_
  rw [core_arithmetic_eq_lem_8476] at hf
  split_ifs at hf with h
  · exact h ▸ ⟨le_rfl, le_rfl⟩
  · exact absurd rfl hf

theorem CoreArithmeticNs1364.mono {A T A' T' : ℕ} {u : R[X][X]} (h : CoreArithmeticNs1364 A T u) (hA : A ≤ A')
    (hT : T ≤ T') : CoreArithmeticNs1364 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem CoreArithmeticNs1364.nat_deg_eq_lem {A T : ℕ} {P : R[X][X]} (c : R) (hP : CoreArithmeticNs1364 A T P) :
    CoreArithmeticNs1364 A T (C (C c) * P) :=
  core_arithmetic_ne_zero_lem_432.mpr fun e he =>
    core_arithmetic_ne_zero_lem_432.mp hP e (right_ne_zero_of_mul (by rwa [coeff_eq_lem_410] at he))

theorem CoreArithmeticNs1364.mvpoly_poly_deriv_mem_lem {A T : ℕ} {u : R[X][X]} (h : CoreArithmeticNs1364 A T u) :
    CoreArithmeticNs1364 A T (Polynomial.derivative u) := by
  refine ⟨(natDegree_derivative_le u).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← C_add]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

theorem CoreArithmeticNs1364.derivSuppCoeffDef {A T : ℕ} {u : R[X][X]} (h : CoreArithmeticNs1364 A T u) :
    CoreArithmeticNs1364 A T (derivSuppCoeffDef u) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [deriv_coeff_eq_lem_22, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hj), derivative_zero]
  · rw [deriv_coeff_eq_lem_22]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

theorem CoreArithmeticNs1364.add {A T : ℕ} {u v : R[X][X]} (hu : CoreArithmeticNs1364 A T u) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1364 A T v) :
    CoreArithmeticNs1364 A T (u + v) := by
  refine ⟨natDegree_add_le_of_degree_le hu.1 core_arithmetic_eq_lem_15176.1, fun i => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hu.2 i) (core_arithmetic_eq_lem_15176.2 i)

theorem CoreArithmeticNs1364.mvpoly_poly_eq_lem_14 {A T : ℕ} {u : R[X][X]} (hu : CoreArithmeticNs1364 A T u) : CoreArithmeticNs1364 A T (-u) :=
  ⟨(natDegree_neg u).trans_le hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

theorem CoreArithmeticNs1364.core_arithmetic_prop_lem_12 {A T : ℕ} {u v : R[X][X]} (hu : CoreArithmeticNs1364 A T u) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1364 A T v) :
    CoreArithmeticNs1364 A T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add core_arithmetic_eq_lem_15176.mvpoly_poly_eq_lem_14

theorem CoreArithmeticNs1364.mul {A T A₂ T₂ : ℕ} {u v : R[X][X]} (hu : CoreArithmeticNs1364 A T u)
    (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1364 A₂ T₂ v) : CoreArithmeticNs1364 (A + A₂) (T + T₂) (u * v) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hu.1 core_arithmetic_eq_lem_15176.1), fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (add_le_add (hu.2 _) (core_arithmetic_eq_lem_15176.2 _))

def matrixDef_766 (A T A' T' : ℕ) (u w : R[X][X]) :
    Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => polynomialRingsDef_182 u (IsMatrixLinearLePred90 A T k))
    (fun k => polynomialRingsDef_182 w (IsMatrixLinearLePred90 A' T' k))

def coreArithmeticDef_906 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  sumDef_420 A T fun k => v (Fin.castAdd _ k)

def coreArithmeticDef_1452 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  sumDef_420 A' T' fun k => v (Fin.natAdd _ k)

section
variable {A T A' T' : ℕ}

theorem core_arithmetic_eq_lem_18312 {u : R[X][X]} (w : R[X][X]) (hu : CoreArithmeticNs1364 A T u) :
    coreArithmeticDef_906 A T A' T' (matrixDef_766 A T A' T' u w) = u := by
  simpa only [coreArithmeticDef_906, matrixDef_766, Fin.addCases_left] using core_arithmetic_eq_lem_2046 hu

theorem core_arithmetic_eq_lem_3252 (u : R[X][X]) {w : R[X][X]} (hw : CoreArithmeticNs1364 A' T' w) :
    coreArithmeticDef_1452 A T A' T' (matrixDef_766 A T A' T' u w) = w := by
  simpa only [coreArithmeticDef_1452, matrixDef_766, Fin.addCases_right] using core_arithmetic_eq_lem_2046 hw

theorem core_arithmetic_eq_lem_10814 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    matrixDef_766 A T A' T' (coreArithmeticDef_906 A T A' T' v) (coreArithmeticDef_1452 A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [matrixDef_766, coreArithmeticDef_906, coreArithmeticDef_1452, core_arithmetic_eq_lem_17324]

theorem core_arithmetic_eq_lem_7238 (c : R) (u w : R[X][X]) :
    c • matrixDef_766 A T A' T' u w = matrixDef_766 A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [matrixDef_766, coeff_eq_lem_410]

theorem core_arithmetic_eq_zero_lem_238 : matrixDef_766 A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [matrixDef_766, sum_eq_zero_lem_220]

theorem core_arithmetic_eq_lem_9852 {u w u' w' : R[X][X]} (hu : CoreArithmeticNs1364 A T u) (hw : CoreArithmeticNs1364 A' T' w)
    (hu' : CoreArithmeticNs1364 A T u') (hw' : CoreArithmeticNs1364 A' T' w')
    (h : matrixDef_766 A T A' T' u w = matrixDef_766 A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← core_arithmetic_eq_lem_18312 w hu, h, core_arithmetic_eq_lem_18312 w' hu'],
    by rw [← core_arithmetic_eq_lem_3252 u hw, h, core_arithmetic_eq_lem_3252 u' hw']⟩

theorem core_arithmetic_prop_lem_1350 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    CoreArithmeticNs1364 A T (coreArithmeticDef_906 A T A' T' v) :=
  core_arithmetic_prop_lem_3626 _ _ _

theorem core_arithmetic_prop_lem_3630 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    CoreArithmeticNs1364 A' T' (coreArithmeticDef_1452 A T A' T' v) :=
  core_arithmetic_prop_lem_3626 _ _ _

end

end ExplicitBounds

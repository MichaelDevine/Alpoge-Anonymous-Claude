import Mathlib

noncomputable section

namespace ExplicitBounds

open Polynomial

section CommRing

variable {R : Type} [CommRing R]

def derivSuppCoeffDef (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def mvpolyPolyDetDef_2 (G u : R[X][X]) : R[X][X] :=
  derivative G * derivSuppCoeffDef u - derivSuppCoeffDef G * derivative u

def derivDef_120 (G u : R[X][X]) : R[X][X] :=
  derivative G * mvpolyPolyDetDef_2 G u - u * mvpolyPolyDetDef_2 G (derivative G)

end CommRing

def IsDerivCoeffEqPred {K : Type} [Field K] (G u w : K[X][X]) : Prop := derivDef_120 G u = G * w

section CommRing

variable {R : Type} [CommRing R]

theorem deriv_coeff_eq_lem_22 (u : R[X][X]) (i : ℕ) :
    (derivSuppCoeffDef u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [derivSuppCoeffDef, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

end CommRing

theorem core_arithmetic_eq_zero_lem_376 {K : Type} [Field K] : derivSuppCoeffDef (0 : K[X][X]) = 0 := by
  simp [derivSuppCoeffDef]

theorem core_arithmetic_eq_lem_23536 {R : Type} [CommRing R] (P Q : R[X][X]) :
    derivSuppCoeffDef (P + Q) = derivSuppCoeffDef P + derivSuppCoeffDef Q := by
  ext1 i
  simp [deriv_coeff_eq_lem_22]

section Field

variable {K : Type} [Field K]

theorem core_arithmetic_eq_lem_22020 (a b : K[X][X]) :
    derivSuppCoeffDef (a * b) = derivSuppCoeffDef a * b + a * derivSuppCoeffDef b := by
  ext1 n
  simp [deriv_coeff_eq_lem_22, coeff_mul, derivative_mul, Finset.sum_add_distrib]

theorem deriv_coeff_abs_eq_zero_lem (q : K[X]) : derivSuppCoeffDef (C q) = C (derivative q) := by
  ext1 i
  rcases eq_or_ne i 0 with rfl | hi <;> simp [deriv_coeff_eq_lem_22, coeff_C, *]

theorem deriv_eq_zero_lem_18 (c : K) : derivSuppCoeffDef (C (C c) : K[X][X]) = 0 := by
  rw [deriv_coeff_abs_eq_zero_lem, derivative_C, map_zero]

end Field

theorem core_arithmetic_eq_lem_25486 {R : Type} [CommRing R] (c : R) (P : R[X][X]) :
    derivSuppCoeffDef (C (C c) * P) = C (C c) * derivSuppCoeffDef P := by
  ext1 i
  simp [deriv_coeff_eq_lem_22, coeff_C_mul]

theorem nat_deg_le_lem_188 {K : Type} [Field K] (Q : K[X][X]) :
    (derivSuppCoeffDef Q).natDegree ≤ Q.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [deriv_coeff_eq_lem_22, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

theorem core_arithmetic_eq_lem_18918 {R : Type} [CommRing R] {K : Type} [CommRing K] (φ : R →+* K)
    (u : R[X][X]) :
    (derivSuppCoeffDef u).map (mapRingHom φ) = derivSuppCoeffDef (u.map (mapRingHom φ)) := by
  ext1 i
  simp [deriv_coeff_eq_lem_22, derivative_map]

section Field

variable {K : Type} [Field K]
variable (G : K[X][X])

private theorem sum_mem_lem_846 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    derivSuppCoeffDef (∑ i ∈ s, f i) = ∑ i ∈ s, derivSuppCoeffDef (f i) := by
  ext1 n
  simp [deriv_coeff_eq_lem_22, finsetSum_coeff]

theorem core_arithmetic_eq_lem_19212 (a b : K[X][X]) :
    mvpolyPolyDetDef_2 G (a + b) = mvpolyPolyDetDef_2 G a + mvpolyPolyDetDef_2 G b := by
  simp only [mvpolyPolyDetDef_2, core_arithmetic_eq_lem_23536, derivative_add]
  ring

theorem sum_mem_lem_780 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    mvpolyPolyDetDef_2 G (∑ i ∈ s, f i) = ∑ i ∈ s, mvpolyPolyDetDef_2 G (f i) := by
  simp only [mvpolyPolyDetDef_2, sum_mem_lem_846, derivative_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

theorem core_arithmetic_eq_lem_14286 (a b : K[X][X]) :
    mvpolyPolyDetDef_2 G (a * b) = mvpolyPolyDetDef_2 G a * b + a * mvpolyPolyDetDef_2 G b := by
  simp only [mvpolyPolyDetDef_2, core_arithmetic_eq_lem_22020, derivative_mul]
  ring

theorem deriv_eq_lem_846 (q : K[X]) :
    mvpolyPolyDetDef_2 G (C q) = derivative G * C (derivative q) := by
  simp [mvpolyPolyDetDef_2, deriv_coeff_abs_eq_zero_lem]

theorem core_arithmetic_eq_zero_lem_886 : mvpolyPolyDetDef_2 G 1 = 0 := by
  simpa using deriv_eq_lem_846 G 1

theorem core_arithmetic_eq_zero_lem_1016 : mvpolyPolyDetDef_2 G G = 0 := by
  rw [mvpolyPolyDetDef_2, mul_comm, sub_self]

end Field

section Field

variable {K : Type} [Field K]

theorem core_arithmetic_eq_lem_19592 (G u : K[X][X]) (c : K) :
    mvpolyPolyDetDef_2 G (C (C c) * u) = C (C c) * mvpolyPolyDetDef_2 G u := by
  simp only [mvpolyPolyDetDef_2, core_arithmetic_eq_lem_25486, derivative_C_mul]
  ring

theorem core_arithmetic_eq_lem_824 {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (mvpolyPolyDetDef_2 G u).map (mapRingHom f) =
      mvpolyPolyDetDef_2 (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp [mvpolyPolyDetDef_2, derivative_map, core_arithmetic_eq_lem_18918]

end Field

section CommRing

variable {R : Type} [CommRing R]

theorem deriv_eq_lem_444 (G P Q : R[X][X]) :
    derivDef_120 G (P + Q) = derivDef_120 G P + derivDef_120 G Q := by
  simp only [derivDef_120, mvpolyPolyDetDef_2, core_arithmetic_eq_lem_23536, derivative_add]
  ring

theorem matrix_linear_eq_lem_9662 (G : R[X][X]) (c : R) (P : R[X][X]) :
    derivDef_120 G (C (C c) * P) = C (C c) * derivDef_120 G P := by
  simp only [derivDef_120, mvpolyPolyDetDef_2, core_arithmetic_eq_lem_25486, derivative_C_mul]
  ring

theorem sum_mem_lem_1392 (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    derivDef_120 G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * derivDef_120 G (m k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derivDef_120, mvpolyPolyDetDef_2, derivSuppCoeffDef]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, deriv_eq_lem_444, matrix_linear_eq_lem_9662, ih]

theorem deriv_eq_zero_lem_126 (G : R[X][X]) : derivDef_120 G (derivative G) = 0 := by
  rw [derivDef_120, mul_comm, sub_self]

theorem matrix_linear_eq_lem_12978 {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (derivDef_120 G u).map (mapRingHom φ) =
      derivDef_120 (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp [derivDef_120, mvpolyPolyDetDef_2, derivative_map, core_arithmetic_eq_lem_18918]

end CommRing

section Field

variable {K : Type} [Field K]

theorem core_arithmetic_prop_lem_2372 {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]}
    (h : IsDerivCoeffEqPred G u w) :
    IsDerivCoeffEqPred (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold IsDerivCoeffEqPred at *
  rw [← matrix_linear_eq_lem_12978, h, Polynomial.map_mul]

theorem deriv_prop_lem_44 (G₁ G₂ : K[X][X]) :
    IsDerivCoeffEqPred (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ *
          (derivative G₂ * derivSuppCoeffDef G₁ - derivSuppCoeffDef G₂ * derivative G₁))) +
        derivative G₂ * mvpolyPolyDetDef_2 (G₁ * G₂) (derivative G₁) -
          derivative G₁ * mvpolyPolyDetDef_2 (G₁ * G₂) (derivative G₂)) := by
  simp only [IsDerivCoeffEqPred, derivDef_120, mvpolyPolyDetDef_2, derivative_mul, derivative_add,
    core_arithmetic_eq_lem_22020, core_arithmetic_eq_lem_23536]
  ring

theorem deriv_ne_zero_of_nat_deg_lem_2 {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h' := congrArg (coeff · m) h
  simp only [coeff_derivative, coeff_zero, ← hm, hP.coeff_natDegree, one_mul] at h'
  exact hc (by simpa [hm] using congrArg (coeff · 0) h')

end Field

end ExplicitBounds

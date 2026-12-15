module
public import Mathlib

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs648
open Polynomial

variable {T T' : Type*} [CommRing T] [CommRing T'] {N : ℕ} {F G L L' : T[X]}

def CoreArithmeticNs3874 (N : ℕ) (F L : T[X]) : Prop := X ^ N ∣ X * derivative F - F * L

theorem CoreArithmeticNs3874.congr (h : CoreArithmeticNs3874 N F L) (hL : X ^ N ∣ L - L') : CoreArithmeticNs3874 N F L' := by
  have e : X * derivative F - F * L' = (X * derivative F - F * L) + F * (L - L') := by ring
  rw [CoreArithmeticNs3874, e]
  exact dvd_add h (hL.mul_left F)

theorem CoreArithmeticNs3874.mvpoly_poly_eq_lem : CoreArithmeticNs3874 N (1 : T[X]) 0 := by simp [CoreArithmeticNs3874]

theorem CoreArithmeticNs3874.mul (h : CoreArithmeticNs3874 N F L) (h' : CoreArithmeticNs3874 N G L') : CoreArithmeticNs3874 N (F * G) (L + L') := by
  have e : X * derivative (F * G) - F * G * (L + L') =
      G * (X * derivative F - F * L) + F * (X * derivative G - G * L') := by
    rw [derivative_mul]; ring
  rw [CoreArithmeticNs3874, e]
  exact dvd_add (Dvd.dvd.mul_left h G) (Dvd.dvd.mul_left h' F)

theorem CoreArithmeticNs3874.sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} (s : Finset ι) {F L : ι → T[X]} (h : ∀ i ∈ s, CoreArithmeticNs3874 N (F i) (L i)) :
    CoreArithmeticNs3874 N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoreArithmeticNs3874.mvpoly_poly_eq_lem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CoreArithmeticNs3874.pow (h : CoreArithmeticNs3874 N F L) (m : ℕ) : CoreArithmeticNs3874 N (F ^ m) (m * L) := by
  simpa using CoreArithmeticNs3874.sum_prod_mem_of_mvpoly_poly_lem (Finset.range m) (F := fun _ => F) (L := fun _ => L) fun _ _ => h

theorem CoreArithmeticNs3874.map (h : CoreArithmeticNs3874 N F L) (f : T →+* T') : CoreArithmeticNs3874 N (F.map f) (L.map f) := by
  simpa [CoreArithmeticNs3874, derivative_map] using Polynomial.map_dvd f h

theorem CoreArithmeticNs3874.matrix_linear_prop_of_mvpoly_poly_lem (f : T →+* T') (hf : Function.Injective f) (h : CoreArithmeticNs3874 N (F.map f) (L.map f)) :
    CoreArithmeticNs3874 N F L := by
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [← coeff_map, map_zero]
  simpa [derivative_map] using X_pow_dvd_iff.1 h m hm

theorem CoreArithmeticNs3874.comp (h : CoreArithmeticNs3874 N F L) (c : T) {q : ℕ} (hq : q ≠ 0) :
    CoreArithmeticNs3874 N (F.comp (C c * X ^ q)) (q * L.comp (C c * X ^ q)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  obtain ⟨D, hD⟩ := h
  have h1 := congrArg (fun P : T[X] => P.comp (C c * X ^ (r + 1))) hD
  simp only [sub_comp, mul_comp, pow_comp, X_comp] at h1
  refine ⟨((r : T[X]) + 1) * (C c * X ^ r) ^ N * D.comp (C c * X ^ (r + 1)), ?_⟩
  have h2 : (C c * X ^ (r + 1) : T[X]) ^ N = X ^ N * (C c * X ^ r) ^ N := by ring
  rw [h2] at h1
  rw [derivative_comp, derivative_C_mul, derivative_X_pow_succ, map_add, map_natCast, map_one]
  push_cast
  linear_combination ((r : T[X]) + 1) * h1

theorem deriv_coeff_eq_lem_70 (F : T[X]) (m : ℕ) : (X * derivative F).coeff m = m * F.coeff m := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem CoreArithmeticNs3874.convex_measure_mem_lem_14 [NoZeroDivisors T] [CharZero T] (h : CoreArithmeticNs3874 N F L) (h' : CoreArithmeticNs3874 N G L)
    (h0 : F.coeff 0 = G.coeff 0) (hL : L.coeff 0 = 0) : X ^ N ∣ F - G := by
  have hD : X ^ N ∣ X * derivative (F - G) - (F - G) * L := by
    have e : X * derivative (F - G) - (F - G) * L =
        (X * derivative F - F * L) - (X * derivative G - G * L) := by rw [derivative_sub]; ring
    rw [e]
    exact dvd_sub h h'
  suffices H : ∀ m ≤ N, X ^ m ∣ F - G from H N le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (by omega)
    have h1 : X ^ (m + 1) ∣ (F - G) * L := by
      rw [pow_succ]
      exact mul_dvd_mul ih (X_dvd_iff.2 hL)
    have h2 : X ^ (m + 1) ∣ X * derivative (F - G) := by
      simpa using dvd_add ((pow_dvd_pow X hm).trans hD) h1
    have h3 : (m : T) * (F - G).coeff m = 0 := by
      rw [← deriv_coeff_eq_lem_70]
      exact X_pow_dvd_iff.1 h2 m (Nat.lt_succ_self m)
    have h4 : (F - G).coeff m = 0 := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · obtain rfl : m = 0 := by exact_mod_cast h5
        rw [coeff_sub, h0, sub_self]
      · exact h5
    refine X_pow_dvd_iff.2 fun d hd => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | rfl
    · exact X_pow_dvd_iff.1 ih d hd
    · exact h4

def core_arithmetic_prop_lem_2 (a : ℕ → T) (N : ℕ) : T[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ i

theorem coeff_eq_lem_946 (a : ℕ → T) {m : ℕ} (hm : m < N) : (core_arithmetic_prop_lem_2 a N).coeff m = a m := by
  simp [core_arithmetic_prop_lem_2, coeff_X_pow, hm]

theorem poly_eq_lem_128 (a : ℕ → T) (f : T →+* T') : (core_arithmetic_prop_lem_2 a N).map f = core_arithmetic_prop_lem_2 (fun i => f (a i)) N := by
  simp [core_arithmetic_prop_lem_2, Polynomial.map_sum]

theorem coeff_sum_lt_lem_12 (a : ℕ → T) : core_arithmetic_prop_lem_2 a (N + 1) = core_arithmetic_prop_lem_2 a N + C (a N) * X ^ N := Finset.sum_range_succ _ _

theorem core_arithmetic_prop_of_coeff_sum_lem_6 {a : ℕ → T}
    (h : ∀ m < N, m * a m = ∑ mvpolyPolyAbsDef_78 ∈ Finset.HasAntidiagonal.antidiagonal m, a mvpolyPolyAbsDef_78.1 * L.coeff mvpolyPolyAbsDef_78.2) :
    CoreArithmeticNs3874 N (core_arithmetic_prop_lem_2 a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, deriv_coeff_eq_lem_70, coeff_eq_lem_946 a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
  rw [coeff_eq_lem_946 a (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij; omega)]

variable {p : ℕ}

variable (p) in
def sumDef_376 (w : ℕ → T) (J : ℕ) : T[X] := ∑ j ∈ Finset.range J, C (w j) * X ^ p ^ j

theorem core_arithmetic_eq_lem_25404 (w : ℕ → T) (J : ℕ) (f : T →+* T') :
    (sumDef_376 p w J).map f = sumDef_376 p (fun j => f (w j)) J := by
  simp [sumDef_376, Polynomial.map_sum]

theorem coeff_eq_zero_lem_64 (hp : p ≠ 0) (w : ℕ → T) (J : ℕ) : (sumDef_376 p w J).coeff 0 = 0 := by
  have (j : ℕ) : 0 ≠ p ^ j := (pow_ne_zero j hp).symm
  simp [sumDef_376, coeff_X_pow, this]

theorem core_arithmetic_dvd_lem_182 (hp : p ≠ 0) (w : ℕ → T) {J J' : ℕ} (matrix_eq_zero_lem_168 : N ≤ p ^ J) (hJ' : N ≤ p ^ J') :
    X ^ N ∣ sumDef_376 p w J - sumDef_376 p w J' := by
  wlog hle : J' ≤ J generalizing J J'
  · rw [← dvd_neg, neg_sub]
    exact this hJ' matrix_eq_zero_lem_168 (by omega)
  rw [sumDef_376, sumDef_376, Finset.sum_range_sub_sum_range hle]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X (hJ'.trans ?_)) _
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_filter.1 hj).2

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs648

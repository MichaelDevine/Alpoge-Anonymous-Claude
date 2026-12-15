module
public import Mathlib

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs648
open Polynomial

variable {T T' : Type*} [CommRing T] [CommRing T'] {N : ℕ} {F G L L' : T[X]}

def CoreArithmeticNs3874 (N : ℕ) (F L : T[X]) : Prop := X ^ N ∣ X * derivative F - F * L

theorem CoreArithmeticNs3874.congr (h : CoreArithmeticNs3874 N F L) (hL : X ^ N ∣ L - L') : CoreArithmeticNs3874 N F L' := by
  unfold CoreArithmeticNs3874 at *; convert dvd_add h (dvd_mul_of_dvd_right hL F) using 1; ring

theorem CoreArithmeticNs3874.mvpoly_poly_eq_lem : CoreArithmeticNs3874 N (1 : T[X]) 0 := ⟨0, by simp⟩

theorem CoreArithmeticNs3874.mul (h : CoreArithmeticNs3874 N F L) (h' : CoreArithmeticNs3874 N G L') : CoreArithmeticNs3874 N (F * G) (L + L') := by
  unfold CoreArithmeticNs3874 at *; rw [derivative_mul]
  convert dvd_add (dvd_mul_of_dvd_right h G) (dvd_mul_of_dvd_right h' F) using 1; ring

theorem CoreArithmeticNs3874.sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} (s : Finset ι) {F L : ι → T[X]}
    (h : ∀ i ∈ s, CoreArithmeticNs3874 N (F i) (L i)) :
    CoreArithmeticNs3874 N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact CoreArithmeticNs3874.mvpoly_poly_eq_lem
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem CoreArithmeticNs3874.pow (h : CoreArithmeticNs3874 N F L) (m : ℕ) : CoreArithmeticNs3874 N (F ^ m) (m * L) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact CoreArithmeticNs3874.mvpoly_poly_eq_lem
  | succ m ih => simpa [pow_succ, add_mul] using ih.mul h

private theorem deriv_eq_lem_792 (f : T →+* T') :
    X * derivative (F.map f) - F.map f * L.map f = (X * derivative F - F * L).map f := by
  simp [derivative_map]

theorem CoreArithmeticNs3874.map (h : CoreArithmeticNs3874 N F L) (f : T →+* T') : CoreArithmeticNs3874 N (F.map f) (L.map f) := by
  rw [CoreArithmeticNs3874, deriv_eq_lem_792]
  simpa using Polynomial.map_dvd f h

theorem CoreArithmeticNs3874.matrix_linear_prop_of_mvpoly_poly_lem (f : T →+* T') (hf : Function.Injective f)
    (h : CoreArithmeticNs3874 N (F.map f) (L.map f)) : CoreArithmeticNs3874 N F L := by
  rw [CoreArithmeticNs3874, deriv_eq_lem_792] at h
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [map_zero, ← coeff_map]; exact X_pow_dvd_iff.1 h m hm

theorem CoreArithmeticNs3874.comp (h : CoreArithmeticNs3874 N F L) (c : T) {q : ℕ} (hq : q ≠ 0) :
    CoreArithmeticNs3874 N (F.comp (C c * X ^ q)) (q * L.comp (C c * X ^ q)) := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq
  set S : T[X] := C c * X ^ (r + 1) with hS
  have h_mem_hyp_1612 : X * derivative S = ((r + 1 : ℕ) : T[X]) * S := by
    rw [hS, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast]
    ring
  have e : X * derivative (F.comp S) - F.comp S * (((r + 1 : ℕ) : T[X]) * L.comp S) =
      ((r + 1 : ℕ) : T[X]) * (X * derivative F - F * L).comp S := by
    simp only [derivative_comp, sub_comp, mul_comp, X_comp]
    linear_combination (derivative F).comp S * h_mem_hyp_1612
  rw [CoreArithmeticNs3874, e, hD, mul_comp, pow_comp, X_comp]
  have hX : X ∣ S := dvd_mul_of_dvd_right (dvd_pow_self X hq) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX N) _) _

theorem deriv_coeff_eq_lem_70 (F : T[X]) (m : ℕ) : (X * derivative F).coeff m = m * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; exact mul_comm _ _

theorem CoreArithmeticNs3874.convex_measure_mem_lem_14 [NoZeroDivisors T] [CharZero T] (h : CoreArithmeticNs3874 N F L) (h' : CoreArithmeticNs3874 N G L)
    (h0 : F.coeff 0 = G.coeff 0) (hL : L.coeff 0 = 0) : X ^ N ∣ F - G := by
  have hE : CoreArithmeticNs3874 N (F - G) L := by
    unfold CoreArithmeticNs3874 at *; rw [derivative_sub]; convert dvd_sub h h' using 1; ring
  refine X_pow_dvd_iff.2 fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have hs : ((F - G) * L).coeff m = 0 := by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases Nat.eq_zero_or_pos mvpolyPolyAbsDef_78.2 with h2 | h2
    · rw [h2, hL, mul_zero]
    · rw [ih mvpolyPolyAbsDef_78.1 (by omega) (by omega), zero_mul]
  have hc := X_pow_dvd_iff.1 hE m hm
  rw [coeff_sub, deriv_coeff_eq_lem_70, hs, sub_zero] at hc
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [coeff_sub, h0, sub_self]
  · exact (mul_eq_zero.1 hc).resolve_left (Nat.cast_ne_zero.2 hpos.ne')

def core_arithmetic_prop_lem_2 (a : ℕ → T) (N : ℕ) : T[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ i

theorem coeff_eq_lem_946 (a : ℕ → T) {m : ℕ} (hm : m < N) : (core_arithmetic_prop_lem_2 a N).coeff m = a m := by
  rw [core_arithmetic_prop_lem_2, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [hm]

theorem poly_eq_lem_128 (a : ℕ → T) (f : T →+* T') : (core_arithmetic_prop_lem_2 a N).map f = core_arithmetic_prop_lem_2 (fun i => f (a i)) N := by
  simp only [core_arithmetic_prop_lem_2, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem coeff_sum_lt_lem_12 (a : ℕ → T) : core_arithmetic_prop_lem_2 a (N + 1) = core_arithmetic_prop_lem_2 a N + C (a N) * X ^ N := by
  simp only [core_arithmetic_prop_lem_2, Finset.sum_range_succ]

theorem core_arithmetic_prop_of_coeff_sum_lem_6 {a : ℕ → T}
    (h : ∀ m < N, m * a m = ∑ mvpolyPolyAbsDef_78 ∈ Finset.HasAntidiagonal.antidiagonal m, a mvpolyPolyAbsDef_78.1 * L.coeff mvpolyPolyAbsDef_78.2) :
    CoreArithmeticNs3874 N (core_arithmetic_prop_lem_2 a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, deriv_coeff_eq_lem_70, coeff_eq_lem_946 a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij; rw [coeff_eq_lem_946 a (by omega)]

variable {p : ℕ}

variable (p) in
def sumDef_376 (w : ℕ → T) (J : ℕ) : T[X] := ∑ j ∈ Finset.range J, C (w j) * X ^ p ^ j

theorem core_arithmetic_eq_lem_25404 (w : ℕ → T) (J : ℕ) (f : T →+* T') :
    (sumDef_376 p w J).map f = sumDef_376 p (fun j => f (w j)) J := by
  simp only [sumDef_376, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem coeff_eq_zero_lem_64 (hp : p ≠ 0) (w : ℕ → T) (J : ℕ) : (sumDef_376 p w J).coeff 0 = 0 := by
  rw [sumDef_376, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow]; simp [hp, (pow_ne_zero j hp).symm]

theorem core_arithmetic_dvd_lem_182 (hp : p ≠ 0) (w : ℕ → T) {J J' : ℕ} (matrix_eq_zero_lem_168 : N ≤ p ^ J) (hJ' : N ≤ p ^ J') :
    X ^ N ∣ sumDef_376 p w J - sumDef_376 p w J' := by
  have key : ∀ {A B : ℕ}, N ≤ p ^ A → A ≤ B → X ^ N ∣ sumDef_376 p w B - sumDef_376 p w A := by
    intro A B hA hAB
    rw [sumDef_376, sumDef_376, ← Finset.sum_range_add_sum_Ico _ hAB, add_sub_cancel_left]
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (pow_dvd_pow X ?_) _
    exact hA.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_Ico.1 hj).1)
  rcases le_total J J' with hle | hle
  · rw [← neg_sub, dvd_neg]; exact key matrix_eq_zero_lem_168 hle
  · exact key hJ' hle

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs648

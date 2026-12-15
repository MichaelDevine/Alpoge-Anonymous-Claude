import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_772 polynomialRingsDef_600 polynomialRingsDef_1130 ackermannBound absDef_50 mvpolyPolyLogDef_4)

private theorem core_arithmetic_lt_lem_236 {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < polynomialRingsDef_772 n k := by
  unfold polynomialRingsDef_772
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem core_arithmetic_eq_lem_13338 {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    absDef_50 n k * (polynomialRingsDef_1130 k * J) = (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) * J := by
  have hs : (polynomialRingsDef_1130 k : ℝ) ≠ 0 := by
    unfold polynomialRingsDef_1130
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold absDef_50
  field_simp

private theorem log_le_lem_1008 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (polynomialRingsDef_772 n k : ℝ) ≤ mvpolyPolyLogDef_4 n k q J * Real.log q := by
  have hr := core_arithmetic_lt_lem_236 (n := n) hk
  have h := Nat.le_ceil (J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q))
  unfold mvpolyPolyLogDef_4
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem log_le_lem_984 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (matrix_eq_zero_lem_168 : 0 < J)
    (hq : Real.log q ≤ polynomialRingsDef_600 k * J) : mvpolyPolyLogDef_4 n k q J * Real.log q ≤ (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) * J := by
  have hr := core_arithmetic_lt_lem_236 (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg matrix_eq_zero_lem_168.le (mul_pos hr hL).le)
  unfold mvpolyPolyLogDef_4
  have e : J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q) * Real.log q = 1 / (polynomialRingsDef_772 n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem witt_subspace_eq_zero_lem_246 {F : Type} [Field F] [NumberField F] : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [logHeightFinrankDef_2, h]

theorem core_arithmetic_le_lem_4952 : LogPrimeStruct := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c matrix_eq_zero_lem_168 hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := core_arithmetic_lt_lem_236 (n := n) hk
  have mvpoly_poly_ideal_exists_lem_42 := log_le_lem_984 (n := n) hk hL matrix_eq_zero_lem_168 hq
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := log_le_lem_1008 (n := n) hk hL J
  have mvpoly_poly_supp_mem_lem_114 : (0 : ℝ) ≤ polynomialRingsDef_1130 k * J := by positivity
  have hT := core_arithmetic_eq_lem_13338 (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ l : ℕ) * Real.log q ≤ (ackermannBound n k τ l * absDef_50 n k) * (polynomialRingsDef_1130 k * J)
    push_cast
    rw [mul_assoc (ackermannBound n k τ l : ℝ) (absDef_50 n k), hT]
    have : (0 : ℝ) ≤ ackermannBound n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (logHeightFinrankDef_2 (z l) - ((mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ l : ℕ) : ℝ) * Real.log q) ≤ polynomialRingsDef_1130 k * J
    have h_le_hyp_8318 : (polynomialRingsDef_772 n k : ℝ) * τ l ≤ ackermannBound n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ ackermannBound n k τ l * (J / (polynomialRingsDef_772 n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (ackermannBound n k τ l : ℝ) * (J / (polynomialRingsDef_772 n k : ℝ)) ≤ ackermannBound n k τ l * (mvpolyPolyLogDef_4 n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 (Nat.cast_nonneg _)
    have hneg : logHeightFinrankDef_2 (z l) - ((mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (logHeightFinrankDef_2 (z l) - ((mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q ≤ absDef_50 n k * (polynomialRingsDef_1130 k * J)
    rw [hT]
    exact mvpoly_poly_ideal_exists_lem_42
  · show (Q' : ℝ) * (logHeightFinrankDef_2 (1 : 𝓞 F) - (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q) ≤ polynomialRingsDef_1130 k * J
    rw [witt_subspace_eq_zero_lem_246]
    have : 0 ≤ (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

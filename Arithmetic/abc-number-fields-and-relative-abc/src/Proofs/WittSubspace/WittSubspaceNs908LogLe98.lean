import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrankPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open NumberField Module
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_150 polynomialRingsDef_1130 polynomialRingsDef_600)

namespace CoreArithmeticNs3384

theorem log_le_lem_98 (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem log_le_lem_212 (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have h_step_hyp_61424 : 0 < X := by nlinarith
  have h1 := log_le_lem_98 X (2 * a) h_step_hyp_61424 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem log_le_of_prime_lem_2 (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have h_step_hyp_61424 : 0 < X := by nlinarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log polynomial_rings_eq_lem_1442 hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := log_le_lem_212 a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem finrank_log_le_lem_18 (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ discrFinrankLogDef_4 F) :
    Real.log (3 + finrankExpDef F) ≤ 4 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + finrankExpDef F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) := by
    unfold finrankExpDef
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + finrankExpDef F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) :=
        Real.log_le_log (by unfold finrankExpDef; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by linarith

end CoreArithmeticNs3384

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

section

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

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_220 polynomialRingsDef_600 ackermannBound polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 mvpolyPolyLogDef_4 polynomialRingsDef_772 mvpolyPolySuppDef_14)

private lemma witt_subspace_le_of_prime_lem_16 (hH : InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ polynomialRingsDef_1234 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (polynomialRingsDef_1234 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold polynomialRingsDef_1234
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma log_eq_lem_146 (hH : InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : 1 ≤ q) (i : ℕ) :
    logHeightFinrankDef_2 ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [logHeightFinrankDef_2, hh, max_eq_right h1, Real.log_pow]

private lemma mvpoly_poly_supp_eq_lem_26 {ι : Type} (w : ι → ℕ) (l : ι) : mvpolyPolySuppDef_14 w (X l : MvPolynomial ι ℤ) = w l := by
  simp [mvpolyPolySuppDef_14, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem witt_subspace_le_lem_976 : IsLogPrimeNeZeroPred := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c matrix_eq_zero_lem_168 hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < polynomialRingsDef_1130 k := by simp only [polynomialRingsDef_1130]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := witt_subspace_le_of_prime_lem_16 hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have h_step_hyp_59758 : logHeightFinrankDef_2 (z (u j)) = Real.log (house (z (u j) : F)) := by rw [logHeightFinrankDef_2, max_eq_right h1]
  have h_log_le_hyp_274 : (polynomialRingsDef_1234 q (z (u j)) : ℝ) * Real.log q ≤ logHeightFinrankDef_2 (z (u j)) := by
    rw [h_step_hyp_59758, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : logHeightFinrankDef_2 (z (u j)) - polynomialRingsDef_1234 q (z (u j)) * Real.log q < Real.log q := by
    rw [h_step_hyp_59758]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨h_log_height_finrank_le_hyp, h_le_hyp_8702, h_le_hyp_10768⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [mvpolyPolyDef_1270, polynomialRingsDef_928, mvpolyPolyDef_390, absAbsDef_16, polynomialRingsDef_220, mvpolyPolyDef_1040, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (polynomialRingsDef_1130 k : ℝ)) * (polynomialRingsDef_1130 k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (logHeightFinrankDef_2 (z (u j)) - polynomialRingsDef_1234 q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ polynomialRingsDef_1130 k * J := hQ
  · simp only [mvpolyPolyDef_1270, polynomialRingsDef_928, mvpolyPolyDef_390, absAbsDef_16, polynomialRingsDef_220, mvpolyPolyDef_1040, Matrix.cons_val_one,
        Matrix.cons_val_zero, mvpoly_poly_supp_eq_lem_26]
    have hR : (0 : ℝ) < polynomialRingsDef_772 n k := by simp only [polynomialRingsDef_772]; push_cast; positivity
    have h_step_hyp_3860 : J / (polynomialRingsDef_772 n k * Real.log q) ≤ mvpolyPolyLogDef_4 n k q J := Nat.le_ceil _
    have h_log_lt_hyp_38 : (mvpolyPolyLogDef_4 n k q J : ℝ) < J / (polynomialRingsDef_772 n k * Real.log q) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
    have h_le_hyp_8318 : (polynomialRingsDef_772 n k : ℝ) * τ (u j) ≤ ackermannBound n k τ (u j) := Nat.le_ceil _
    have log_height_le_lem_26 : J / (polynomialRingsDef_772 n k * Real.log q) * Real.log q = J / polynomialRingsDef_772 n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (ackermannBound n k τ (u j) : ℝ) * absDef_50 n k * (polynomialRingsDef_1130 k * J) =
          ackermannBound n k τ (u j) * (J / polynomialRingsDef_772 n k + polynomialRingsDef_600 k * J) := by
        unfold absDef_50; field_simp
      have hb : (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q ≤ J / polynomialRingsDef_772 n k + polynomialRingsDef_600 k * J := by
        have := mul_lt_mul_of_pos_right h_log_lt_hyp_38 hlq
        rw [add_mul, log_height_le_lem_26, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (mvpolyPolyLogDef_4 n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [log_eq_lem_146 hH hq.one_lt.le]
      have h_step_hyp_53892 : τ (u j) * J ≤ ackermannBound n k τ (u j) * (mvpolyPolyLogDef_4 n k q J * Real.log q) := by
        have h3 : J / polynomialRingsDef_772 n k ≤ mvpolyPolyLogDef_4 n k q J * Real.log q := by
          rw [← log_height_le_lem_26]; exact mul_le_mul_of_nonneg_right h_step_hyp_3860 hlq.le
        have h4 : τ (u j) * J = (polynomialRingsDef_772 n k * τ (u j)) * (J / polynomialRingsDef_772 n k) := by field_simp
        rw [h4]
        exact mul_le_mul h_le_hyp_8318 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (polynomialRingsDef_1234 q (z (u j)) : ℝ) * Real.log q - ((mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ (u j) : ℕ) : ℝ) *
          Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((polynomialRingsDef_1234 q (z (u j)) : ℝ) * Real.log
            q - ((mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ polynomialRingsDef_1130 k * J := by positivity

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 polynomialRingsDef_600 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

private theorem prime_ne_zero_lem_12 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankExpDef F := by
  unfold finrankExpDef; positivity

private theorem polynomial_rings_le_of_prime_lem_4 (hH : InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ polynomialRingsDef_1234 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (polynomialRingsDef_1234 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ polynomialRingsDef_1234 q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (polynomialRingsDef_1234 q x + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem log_le_lem_426 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ}
    (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : logHeightFinrankDef_2 y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2]
  linarith

private theorem combinatorics_graph_le_lem_3074 {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem polynomial_rings_eq_lem_912 : IsInfPlaceLogPrimeNeZeroPred := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c matrix_eq_zero_lem_168 hq h_step_hyp_6188 _ h_eq_hyp_6570 hz h_step_hyp_48842 h_eq_hyp_310 j a ha
  set x := z (u j)
  set i := polynomialRingsDef_1234 q x
  have hx : x ≠ 0 := (h_step_hyp_48842 j).1
  have hk : (0 : ℝ) < polynomialRingsDef_1130 k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold polynomialRingsDef_1130; push_cast; positivity
  have h_log_hyp_70 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := prime_ne_zero_lem_12 F
  have hB : (1 : ℝ) ≤ 3 + finrankExpDef F := by linarith
  obtain ⟨h_ideal_mem_hyp_54, h_le_hyp_12382⟩ := polynomial_rings_le_of_prime_lem_4 hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (mvpolyPolyDef_1270 (s := s) n k q J τ z u (polynomialRingsDef_220 j () 2) : ℝ) = i + 1 := by
      show ((polynomialRingsDef_1234 q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_eq_hyp_2368 : polynomialRingsDef_928 (s := s) n k τ u (polynomialRingsDef_220 j () 2) * (polynomialRingsDef_1130 k * J) = (1 / 4 + polynomialRingsDef_600 k) * J := by
      show (1 / 4 + polynomialRingsDef_600 k) / (polynomialRingsDef_1130 k : ℝ) * (polynomialRingsDef_1130 k * J) = _
      field_simp
    rw [hden, h_eq_hyp_2368]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ logHeightFinrankDef_2 x := by
        rw [← Real.log_pow]
        simp only [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (h_ideal_mem_hyp_54.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ matrix_eq_zero_lem_168.le
      nlinarith
    · refine combinatorics_graph_le_lem_3074 ?_ h_eq_hyp_6570
      have hnum : absAbsDef_16 (s := s) n k q J z u c (polynomialRingsDef_220 j () 2) =
          (q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_le_lem_426 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ finrankExpDef F * w (x : F) :=
            h_eq_hyp_310 j w
        _ ≤ finrankExpDef F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ finrankExpDef F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left h_le_hyp_12382.le hr0
        _ ≤ (3 + finrankExpDef F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (mvpolyPolyDef_1270 (s := s) n k q J τ z u (polynomialRingsDef_220 j () 3) : ℝ) = mvpolyPolyLogDef_4 n k q J + 1 := by
      show ((mvpolyPolyLogDef_4 n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_eq_hyp_2368 : polynomialRingsDef_928 (s := s) n k τ u (polynomialRingsDef_220 j () 3) * (polynomialRingsDef_1130 k * J) =
        (1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) * J := by
      show (1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) / (polynomialRingsDef_1130 k : ℝ) * (polynomialRingsDef_1130 k * J) = _
      field_simp
    rw [hden, h_eq_hyp_2368]
    constructor
    · have hr : (0 : ℝ) < polynomialRingsDef_772 n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold polynomialRingsDef_772; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg matrix_eq_zero_lem_168.le (mul_pos hr h_log_hyp_70).le)
      have h1 : (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q < J / polynomialRingsDef_772 n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc h_log_hyp_70
        have h3 : J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q) * Real.log q = J / polynomialRingsDef_772 n k := by
          field_simp
        unfold mvpolyPolyLogDef_4; nlinarith
      have h4 : J / (polynomialRingsDef_772 n k : ℝ) = 1 / polynomialRingsDef_772 n k * J := by ring
      nlinarith
    · refine combinatorics_graph_le_lem_3074 ?_ h_eq_hyp_6570
      have hnum : absAbsDef_16 (s := s) n k q J z u c (polynomialRingsDef_220 j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((mvpolyPolyLogDef_4 n k q J : ℝ) + 1) = ((mvpolyPolyLogDef_4 n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_le_lem_426 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (h_step_hyp_48842 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤
          finrankExpDef F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact h_eq_hyp_310 j w
      have coreArithmeticDef_2274 : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) - e
              ((((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have mvpoly_poly_tot_deg_le_lem_206 : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) * (3 * ‖e (x : F)‖) + finrankExpDef F * ‖e (x : F)‖ := by
        rw [← norm_mul, coreArithmeticDef_2274]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) =
            (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) * (q : ℝ) ^ i := by ring
        have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (h_ideal_mem_hyp_54.trans hbx) polynomial_rings_eq_lem_1442
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) * 3 + finrankExpDef F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
            ((q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) * 3 + finrankExpDef F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) :=
          one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

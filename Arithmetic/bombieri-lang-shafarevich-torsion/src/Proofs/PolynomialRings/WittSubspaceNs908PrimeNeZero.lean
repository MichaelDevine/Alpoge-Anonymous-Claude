import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 polynomialRingsDef_600 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

private theorem prime_ne_zero_lem_12 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankExpDef F := by
  unfold finrankExpDef; positivity

private theorem polynomial_rings_le_of_prime_lem_4 (hH : InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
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
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (polynomialRingsDef_1234 q x + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem log_le_lem_426 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ} (hq : 1 ≤ q)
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
      calc w (((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ finrankExpDef F * w (x : F) := h_eq_hyp_310 j w
        _ ≤ finrankExpDef F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ finrankExpDef F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left h_le_hyp_12382.le hr0
        _ ≤ (3 + finrankExpDef F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (mvpolyPolyDef_1270 (s := s) n k q J τ z u (polynomialRingsDef_220 j () 3) : ℝ) = mvpolyPolyLogDef_4 n k q J + 1 := by
      show ((mvpolyPolyLogDef_4 n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_eq_hyp_2368 : polynomialRingsDef_928 (s := s) n k τ u (polynomialRingsDef_220 j () 3) * (polynomialRingsDef_1130 k * J) = (1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) * J := by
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
      have hsx : ‖e ((((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤ finrankExpDef F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact h_eq_hyp_310 j w
      have coreArithmeticDef_2274 : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) - e ((((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have mvpoly_poly_tot_deg_le_lem_206 : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) * (3 * ‖e (x : F)‖) + finrankExpDef F * ‖e (x : F)‖ := by
        rw [← norm_mul, coreArithmeticDef_2274]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + i + 1) = (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) * (q : ℝ) ^ i := by ring
        have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (h_ideal_mem_hyp_54.trans hbx) polynomial_rings_eq_lem_1442
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) * 3 + finrankExpDef F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤ ((q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) * 3 + finrankExpDef F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ (q : ℝ) ^ (mvpolyPolyLogDef_4 n k q J + 1) := one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

import Proofs.PolynomialRings.WittSubspaceNs908CardStruct148

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial

theorem log_sqrt_abs_le_lem {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Real.log_sqrt hx
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h)
    linarith

theorem core_arithmetic_le_lem_6378 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (matrix_eq_zero_lem_168 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (h_le_hyp_12064 : (q : ℝ) ≤ 2 * (polynomialRingsDef_1130 k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ polynomialRingsDef_600 k * J ∧ Q' * Real.log q ≤ J ∧ (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) := ⟨_, rfl⟩
  have hJ' : m ^ 2 ≤ J := by rw [hm]; push_cast at matrix_eq_zero_lem_168; norm_num at matrix_eq_zero_lem_168 ⊢; linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_2760 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ schemes_curves_mem_lem_272
  have h_le_hyp_2552 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_le_hyp_3604 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_le_hyp_9724 : (k : ℝ) ≤ (k : ℝ) ^ 8 := by simpa using pow_le_pow_right₀ schemes_curves_mem_lem_272 (show 1 ≤ 8 by norm_num)
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hm1 : 10 ^ 4 * (k : ℝ) ^ 8 ≤ m := by rw [hm]; nlinarith
  have h_le_hyp_11174 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by rw [hm]; nlinarith
  have artin_galois_eq_lem_782 : (Q' : ℝ) * k ^ 2 ≤ m := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_3604 h_ne_zero_hyp_604]
  have hm0 : 1 ≤ m := by linarith
  have h_step_hyp_51740 : m ≤ J := by nlinarith
  have hS : m ≤ Real.sqrt J := by
    have h := Real.sqrt_le_sqrt hJ'
    rwa [Real.sqrt_sq (by linarith)] at h
  have val_fld_6544 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt J := by linarith
  have mvpoly_poly_supp_mem_lem_114 : (polynomialRingsDef_1130 k : ℝ) = 4 * k := by unfold polynomialRingsDef_1130; push_cast; ring
  have h_prod_ne_zero_hyp_6 : 0 < (polynomialRingsDef_1130 k : ℝ) * J := by rw [mvpoly_poly_supp_mem_lem_114]; exact mul_pos (by linarith) (by linarith)
  have hW : (polynomialRingsDef_1130 k : ℝ) * J ≤ J * J := by
    rw [mvpoly_poly_supp_mem_lem_114]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * Real.log ((polynomialRingsDef_1130 k : ℝ) * J) := by
    calc Real.log q ≤ Real.log (2 * ((polynomialRingsDef_1130 k : ℝ) * J) ^ 10) := Real.log_le_log polynomial_rings_eq_lem_1442 h_le_hyp_12064
      _ = Real.log 2 + 10 * Real.log ((polynomialRingsDef_1130 k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ h_prod_ne_zero_hyp_6.ne'), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((polynomialRingsDef_1130 k : ℝ) * J) ≤ 2 * Real.log J := by
    calc Real.log ((polynomialRingsDef_1130 k : ℝ) * J) ≤ Real.log (J * J) := Real.log_le_log h_prod_ne_zero_hyp_6 hW
      _ = 2 * Real.log J := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h3 : Real.log J ≤ 2 * Real.sqrt J := log_sqrt_abs_le_lem (by linarith)
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * Real.sqrt J := by linarith
  have core_arithmetic_eq_lem_23628 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ Real.sqrt J * (41 * Real.sqrt J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * (Real.sqrt J * Real.sqrt J) := by ring
      _ = 41 * J := by rw [val_fld_6544]
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 ≤ m := by nlinarith
    have h_dvd_hyp_98 := mul_le_mul_of_nonneg_right h7 hL.le
    unfold polynomialRingsDef_600
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · have h_dvd_hyp_98 := mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le
    nlinarith

theorem log_le_lem_900 {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hr : (0 : ℝ) < polynomialRingsDef_772 n k) :
    J / polynomialRingsDef_772 n k ≤ mvpolyPolyLogDef_4 n k q J * Real.log q ∧ (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q ≤ J / polynomialRingsDef_772 n k + Real.log q := by
  have h0 : 0 ≤ J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q) := div_nonneg matrix_eq_zero_lem_168 (mul_pos hr hL).le
  have h1 := Nat.le_ceil (J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q))
  have h2 := Nat.ceil_lt_add_one h0
  have he : J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q) * Real.log q = J / polynomialRingsDef_772 n k := by
    field_simp
  unfold mvpolyPolyLogDef_4
  constructor
  · calc J / polynomialRingsDef_772 n k = J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q) * Real.log q := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hL.le
  · calc (⌈J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q)⌉₊ : ℝ) * Real.log q
        ≤ (J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q) + 1) * Real.log q := mul_le_mul_of_nonneg_right h2.le hL.le
      _ = J / polynomialRingsDef_772 n k + Real.log q := by rw [add_mul, he, one_mul]

theorem polynomial_rings_lt_lem_196 {k : ℕ} (hk : 1 ≤ k) (x J : ℝ) : x / polynomialRingsDef_1130 k * (polynomialRingsDef_1130 k * J) = x * J := by
  have : (0 : ℝ) < polynomialRingsDef_1130 k := by unfold polynomialRingsDef_1130; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem polynomial_rings_lt_lem_130 {k : ℕ} (hk : 1 ≤ k) (J : ℝ) : 1 / (4 * (polynomialRingsDef_1130 k : ℝ)) * (polynomialRingsDef_1130 k * J) = J / 4 := by
  have : (0 : ℝ) < polynomialRingsDef_1130 k := by unfold polynomialRingsDef_1130; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem log_le_lem_638 {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) : J ≤ polynomialRingsDef_1130 k * J :=
  le_mul_of_one_le_left matrix_eq_zero_lem_168 (by unfold polynomialRingsDef_1130; exact_mod_cast (show 1 ≤ 4 * k by omega))

theorem log_le_lem_400 {U : ℤ} (h : 0 < U) : artinGaloisDef U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [artinGaloisDef, abs_of_pos (by linarith), max_eq_right h1]

theorem log_le_lem_488 {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ artinGaloisDef U := by
  have h1 : ((q : ℝ) ^ i) ≤ max 1 |(U : ℝ)| :=
    le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _))
  rw [artinGaloisDef, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hq) _) h1

theorem log_le_lem_100 {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    artinGaloisDef y ≤ i * Real.log q := by
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  have h1 : max 1 |(y : ℝ)| ≤ (q : ℝ) ^ i :=
    max_le polynomial_rings_eq_lem_774 (by exact_mod_cast h)
  rw [artinGaloisDef, ← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1

theorem abs_le_of_log_lem_6 {q m : ℕ} (hq : 0 < q) {x : ℤ} (h : artinGaloisDef x ≤ m * Real.log q) :
    |(x : ℝ)| ≤ (q : ℝ) ^ m := by
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : max 1 |(x : ℝ)| = Real.exp (artinGaloisDef x) := by
    rw [artinGaloisDef, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have h2 : Real.exp ((m : ℝ) * Real.log q) = (q : ℝ) ^ m := by
    rw [← Real.log_pow, Real.exp_log (pow_pos polynomial_rings_eq_lem_1442 _)]
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (artinGaloisDef x) := h1
    _ ≤ Real.exp ((m : ℝ) * Real.log q) := Real.exp_le_exp.2 h
    _ = (q : ℝ) ^ m := h2

theorem exp_abs_le_lem_8 {c : ℤ} {IsAbsExistsPred382 : ℕ} {J : ℝ} (matrix_linear_eq_lem_12664 : 0 < IsAbsExistsPred382) (h : (IsAbsExistsPred382 : ℝ) * artinGaloisDef c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / IsAbsExistsPred382) := by
  have h1 : artinGaloisDef c ≤ J / IsAbsExistsPred382 := by
    rw [le_div_iff₀ (by exact_mod_cast matrix_linear_eq_lem_12664)]; linarith
  have h2 : max 1 |(c : ℝ)| = Real.exp (artinGaloisDef c) := by
    rw [artinGaloisDef, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (artinGaloisDef c) := h2
    _ ≤ Real.exp (J / IsAbsExistsPred382) := Real.exp_le_exp.2 h1

theorem card_supp_le_of_mvpoly_poly_lem_50 {ι : Type} [Fintype ι] (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := by
    intro a ha i
    refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans h)
    by_cases hi : a i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun j => a j) (fun j _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩) ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a ha b hb hab
      ext i
      have h2 := congrArg Fin.val (congrFun hab i)
      have h3 := key a ha i
      have h4 := key b hb i
      simp only at h2
      omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

theorem exp_card_le_of_mvpoly_poly_lem {ι : Type} (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ}
    (hB : 1 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {IsAbsExistsPred382 : ℕ} {J : ℝ} (matrix_linear_eq_lem_12664 : 0 < IsAbsExistsPred382)
    (hc : ∀ a, (IsAbsExistsPred382 : ℝ) * artinGaloisDef (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / IsAbsExistsPred382) * B ^ mvpolyPolySuppDef_14 w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (exp_abs_le_lem_8 matrix_linear_eq_lem_12664 (hc d)) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ mvpolyPolySuppDef_14 w U := pow_le_pow_right₀ hB (Finset.le_sup (f := fun a => Finsupp.weight w a) hd)

theorem polynomial_rings_le_lem_470 {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h0 : U.toNat ≠ 0 := by omega
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q h0)
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

theorem polynomial_rings_le_lem_292 {Q' k : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (h : a ≤ b) :
    (Q' : ℝ) * (a - b) ≤ polynomialRingsDef_1130 k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans (matrix_eq_zero_lem_168.trans (log_le_lem_638 hk matrix_eq_zero_lem_168))

theorem polynomial_rings_le_lem_808 {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

theorem log_le_lem_984 {n k q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hr : (0 : ℝ) < polynomialRingsDef_772 n k) (hη : Real.log q ≤ polynomialRingsDef_600 k * J) :
    (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q ≤ absDef_50 n k * (polynomialRingsDef_1130 k * J) := by
  have h := (log_le_lem_900 (n := n) (k := k) (q := q) hL matrix_eq_zero_lem_168 hr).2
  rw [absDef_50, polynomial_rings_lt_lem_196 hk]
  have : (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) * J = J / polynomialRingsDef_772 n k + polynomialRingsDef_600 k * J := by ring
  linarith

theorem log_le_lem_854 {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hr : (0 : ℝ) < polynomialRingsDef_772 n k) {x : ℤ} {t : ℝ} (h : artinGaloisDef x ≤ t * J) :
    artinGaloisDef x ≤ ((mvpolyPolyLogDef_4 n k q J * ⌈(polynomialRingsDef_772 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h1 : (polynomialRingsDef_772 n k : ℝ) * t ≤ ⌈(polynomialRingsDef_772 n k : ℝ) * t⌉₊ := Nat.le_ceil _
  have h2 := (log_le_lem_900 (n := n) (k := k) (q := q) hL matrix_eq_zero_lem_168 hr).1
  have h3 : t * J = ((polynomialRingsDef_772 n k : ℝ) * t) * (J / polynomialRingsDef_772 n k) := by field_simp
  calc artinGaloisDef x ≤ t * J := h
    _ = ((polynomialRingsDef_772 n k : ℝ) * t) * (J / polynomialRingsDef_772 n k) := h3
    _ ≤ (⌈(polynomialRingsDef_772 n k : ℝ) * t⌉₊ : ℝ) * (J / polynomialRingsDef_772 n k) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg matrix_eq_zero_lem_168 hr.le)
    _ ≤ (⌈(polynomialRingsDef_772 n k : ℝ) * t⌉₊ : ℝ) * (mvpolyPolyLogDef_4 n k q J * Real.log q) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((mvpolyPolyLogDef_4 n k q J * ⌈(polynomialRingsDef_772 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by push_cast; ring

theorem log_le_lem_770 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (h_le_hyp_2596 : artinGaloisDef U ≤ J / 4) (h_eq_hyp_9128 : Q' * Real.log q ≤ J) (matrix_eq_zero_lem_168 : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤ 1 / (4 * (polynomialRingsDef_1130 k : ℝ)) * (polynomialRingsDef_1130 k * J) ∧
    (Q' : ℝ) * (artinGaloisDef U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ polynomialRingsDef_1130 k * J := by
  obtain ⟨h1, h2⟩ := polynomial_rings_le_lem_470 hq hU
  have a1 := log_le_lem_488 (by omega) h1
  have a2 := log_le_lem_100 (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [polynomial_rings_lt_lem_130 hk]; linarith, ?_⟩
  calc (Q' : ℝ) * (artinGaloisDef U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := h_eq_hyp_9128
    _ ≤ polynomialRingsDef_1130 k * J := log_le_lem_638 hk matrix_eq_zero_lem_168

theorem log_le_lem_1110 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (h_le_hyp_2596 : artinGaloisDef U ≤ J / 4) (hη : Real.log q ≤ polynomialRingsDef_600 k * J) (matrix_eq_zero_lem_168 : 0 ≤ J) (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / 4 + polynomialRingsDef_600 k) / polynomialRingsDef_1130 k * (polynomialRingsDef_1130 k * J) ∧
    (Q' : ℝ) * (artinGaloisDef (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ polynomialRingsDef_1130 k * J := by
  obtain ⟨h1, h2⟩ := polynomial_rings_le_lem_470 hq hU
  have a1 := log_le_lem_488 (by omega) h1
  have h3 : 0 ≤ ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U := Int.emod_nonneg _ hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, polynomial_rings_le_lem_292 hk matrix_eq_zero_lem_168
    (log_le_lem_100 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [polynomial_rings_lt_lem_196 hk]
  push_cast
  have : (1 / 4 + polynomialRingsDef_600 k) * J = J / 4 + polynomialRingsDef_600 k * J := by ring
  linarith

theorem abs_le_lem_1300 {q : ℕ} (hq : 0 < q) {U : ℤ} (hU : 0 < U) (a i : ℕ) (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤ (q : ℤ) ^ (a + 1) := by
  have val_fld_4070 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) := by positivity
  have h1 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U =
      U * ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U) := by rw [Int.emod_def]; ring
  rw [h1, Int.mul_ediv_cancel_left _ hU.ne']
  have h2 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U := Int.ediv_nonneg val_fld_4070 hU.le
  have h3 := Int.ediv_mul_le ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) hU.ne'
  have h4 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
  have h5 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) ≤ (q : ℤ) ^ (a + 1) * U := by
    rw [h4]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_of_nonneg h2]
  exact le_of_mul_le_mul_right (h3.trans h5) hU

theorem log_le_lem_664 {n k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (matrix_eq_zero_lem_168 : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < polynomialRingsDef_772 n k) (hη : Real.log q ≤ polynomialRingsDef_600 k * J) :
    ((mvpolyPolyLogDef_4 n k q J + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) / polynomialRingsDef_1130 k * (polynomialRingsDef_1130 k * J) ∧
    (Q' : ℝ) * (artinGaloisDef (((q : ℤ) ^ mvpolyPolyLogDef_4 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ mvpolyPolyLogDef_4 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((mvpolyPolyLogDef_4 n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ polynomialRingsDef_1130 k * J := by
  obtain ⟨h1, -⟩ := polynomial_rings_le_lem_470 hq hU
  have h2 := (log_le_lem_900 (n := n) (k := k) (q := q) hL matrix_eq_zero_lem_168 hr).2
  refine ⟨?_, polynomial_rings_le_lem_292 hk matrix_eq_zero_lem_168
    (log_le_lem_100 (by omega) (abs_le_lem_1300 (by omega) hU _ _ h1))⟩
  rw [polynomial_rings_lt_lem_196 hk]
  push_cast
  have : (1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) * J = J / polynomialRingsDef_772 n k + 2 * (polynomialRingsDef_600 k * J) := by ring
  linarith

theorem polynomial_rings_prop_of_mvpoly_poly_lem_228 {ι : Type} [Fintype ι] {n k Q' IsAbsExistsPred382 q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (matrix_eq_zero_lem_168 : 0 ≤ J) (hr : (0 : ℝ) < polynomialRingsDef_772 n k)
    (hIQ : (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q ≤ absDef_50 n k * (polynomialRingsDef_1130 k * J))
    (h_coeff_mem_hyp_6 : (Q' : ℝ) * k ^ 2 ≤ J) (h_step_hyp_2524 : Q' + 1 ≤ IsAbsExistsPred382) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, artinGaloisDef (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (h_step_hyp_30148 : ArtinGaloisNs60 k IsAbsExistsPred382 J U) (hU : 0 < eval z U) :
    ((mvpolyPolyLogDef_4 n k q J * mvpolyPolySuppDef_14 (ackermannBound n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (mvpolyPolySuppDef_14 (ackermannBound n k τ) U : ℝ) * absDef_50 n k * (polynomialRingsDef_1130 k * J) ∧
    (Q' : ℝ) * (artinGaloisDef ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((mvpolyPolyLogDef_4 n k q J * mvpolyPolySuppDef_14 (ackermannBound n k τ) U : ℕ) : ℝ) * Real.log q) ≤ polynomialRingsDef_1130 k * J := by
  refine ⟨polynomial_rings_le_lem_808 hIQ, ?_⟩
  have polynomial_rings_eq_lem_1442 : 0 < q := by omega
  have h_step_hyp_16228 : (0 : ℝ) < q := by exact_mod_cast polynomial_rings_eq_lem_1442
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have matrix_linear_eq_lem_12664 : 0 < IsAbsExistsPred382 := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ mvpolyPolyLogDef_4 n k q J := one_le_pow₀ (by exact_mod_cast polynomial_rings_eq_lem_1442)
  have h_step_hyp_35344 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ mvpolyPolyLogDef_4 n k q J) ^ ackermannBound n k τ l := by
    intro l
    rw [← pow_mul]
    exact abs_le_of_log_lem_6 polynomial_rings_eq_lem_1442 (log_le_lem_854 hL matrix_eq_zero_lem_168 hr (hz l))
  have h1 := exp_card_le_of_mvpoly_poly_lem U z (ackermannBound n k τ) hB h_step_hyp_35344 matrix_linear_eq_lem_12664 h_step_hyp_30148.2
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    have := (card_supp_le_of_mvpoly_poly_lem_50 U h_step_hyp_30148.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
    exact_mod_cast this
  have h_ideal_hyp_70 : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / IsAbsExistsPred382) * ((q : ℝ) ^ mvpolyPolyLogDef_4 n k q J) ^ mvpolyPolySuppDef_14 (ackermannBound n k τ) U :=
    mul_pos (Real.exp_pos _) (pow_pos (pow_pos h_step_hyp_16228 _) _)
  have h2 : ((eval z U : ℤ) : ℝ) ≤
      ((k : ℝ) + 1) ^ k * (Real.exp (J / IsAbsExistsPred382) * ((q : ℝ) ^ mvpolyPolyLogDef_4 n k q J) ^ mvpolyPolySuppDef_14 (ackermannBound n k τ) U) :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤ k * Real.log ((k : ℝ) + 1) +
      (J / IsAbsExistsPred382 + ((mvpolyPolyLogDef_4 n k q J * mvpolyPolySuppDef_14 (ackermannBound n k τ) U : ℕ) : ℝ) * Real.log q) := by
    calc Real.log ((eval z U : ℤ) : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ k *
          (Real.exp (J / IsAbsExistsPred382) * ((q : ℝ) ^ mvpolyPolyLogDef_4 n k q J) ^ mvpolyPolySuppDef_14 (ackermannBound n k τ) U)) := Real.log_le_log h_ideal_hyp_70 h2
      _ = k * Real.log ((k : ℝ) + 1) +
          (J / IsAbsExistsPred382 + ((mvpolyPolyLogDef_4 n k q J * mvpolyPolySuppDef_14 (ackermannBound n k τ) U : ℕ) : ℝ) * Real.log q) := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (pow_pos (pow_pos h_step_hyp_16228 _) _).ne', Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  obtain ⟨h4, -⟩ := polynomial_rings_le_lem_470 hq hU
  have h5 := log_le_lem_488 polynomial_rings_eq_lem_1442 h4
  rw [log_le_lem_400 hU] at h5
  have core_arithmetic_eq_lem_23628 : artinGaloisDef ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤ (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    log_le_lem_100 polynomial_rings_eq_lem_1442 (abs_of_nonneg (by positivity)).le
  have h7 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  have h_eq_hyp_3808 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h_dvd_hyp_98 : (Q' : ℝ) * (J / IsAbsExistsPred382) ≤ J := by
    have h_lt_hyp_1488 : (0 : ℝ) < IsAbsExistsPred382 := by exact_mod_cast matrix_linear_eq_lem_12664
    have : (Q' : ℝ) ≤ IsAbsExistsPred382 := by exact_mod_cast (show Q' ≤ IsAbsExistsPred382 by omega)
    calc (Q' : ℝ) * (J / IsAbsExistsPred382) ≤ IsAbsExistsPred382 * (J / IsAbsExistsPred382) := mul_le_mul_of_nonneg_right this (div_nonneg matrix_eq_zero_lem_168 h_lt_hyp_1488.le)
      _ = J := by field_simp
  have h_eq_hyp_32 : artinGaloisDef ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
      ((mvpolyPolyLogDef_4 n k q J * mvpolyPolySuppDef_14 (ackermannBound n k τ) U : ℕ) : ℝ) * Real.log q ≤ k ^ 2 + J / IsAbsExistsPred382 := by
    rw [sq]; linarith
  calc (Q' : ℝ) * (artinGaloisDef ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((mvpolyPolyLogDef_4 n k q J * mvpolyPolySuppDef_14 (ackermannBound n k τ) U : ℕ) : ℝ) * Real.log q) ≤ Q' * (k ^ 2 + J / IsAbsExistsPred382) :=
        mul_le_mul_of_nonneg_left h_eq_hyp_32 (Nat.cast_nonneg _)
    _ = Q' * k ^ 2 + Q' * (J / IsAbsExistsPred382) := by ring
    _ ≤ J + J := add_le_add h_coeff_mem_hyp_6 h_dvd_hyp_98
    _ ≤ polynomialRingsDef_1130 k * J := by unfold polynomialRingsDef_1130; push_cast; nlinarith

theorem polynomial_rings_le_lem_1622 : MvpolyPolyPrimeStruct26 := by
  intro ι κ φ _ _ _ n s k hι _ _ hn hnk _ IsAbsExistsPred382 Q' J z ρ u g τ γ q matrix_eq_zero_lem_168 hQ hC hq h_le_hyp_12064 l
  have hk : 1 ≤ k := by omega
  have polynomial_rings_eq_lem_774 := hq.one_lt
  obtain ⟨hL, hη, h_eq_hyp_9128, h_coeff_mem_hyp_6, h_lt_hyp_1466⟩ := core_arithmetic_le_lem_6378 hk matrix_eq_zero_lem_168 polynomial_rings_eq_lem_774 h_le_hyp_12064
  have hr : (0 : ℝ) < polynomialRingsDef_772 n k := by
    unfold polynomialRingsDef_772; exact_mod_cast Nat.mul_pos (by positivity : 0 < 4 * (n + 1)) (pow_pos (by omega : 0 < k) 2)
  have hIQ := log_le_lem_984 (n := n) hk hL h_lt_hyp_1466.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨polynomial_rings_le_lem_808 (a := mvpolyPolyLogDef_4 n k q J) (b := ackermannBound n k τ l) hIQ,
      polynomial_rings_le_lem_292 hk h_lt_hyp_1466.le (log_le_lem_854 hL h_lt_hyp_1466.le hr (hz l).1)⟩
  · refine ⟨hIQ, polynomial_rings_le_lem_292 hk h_lt_hyp_1466.le ?_⟩
    show artinGaloisDef 1 ≤ (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q
    have : artinGaloisDef 1 = 0 := by simp [artinGaloisDef]
    rw [this]; positivity
  · obtain ⟨hU, -⟩ := hu j j.2
    obtain ⟨h_step_hyp_30148, -, hpos, h_le_hyp_2596⟩ := hU f
    fin_cases a
    · exact log_le_lem_770 (U := eval z (u j f)) hk polynomial_rings_eq_lem_774 hpos h_le_hyp_2596 h_eq_hyp_9128 h_lt_hyp_1466.le
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_228 (U := u j f) hk polynomial_rings_eq_lem_774 hι hL h_lt_hyp_1466.le hr hIQ h_coeff_mem_hyp_6 hQ (fun l => (hz l).1) h_step_hyp_30148 hpos
    · exact log_le_lem_1110 (U := eval z (u j f)) hk polynomial_rings_eq_lem_774 hpos h_le_hyp_2596 hη h_lt_hyp_1466.le (mvpolyPolyLogDef_4 n k q J)
    · exact log_le_lem_664 (U := eval z (u j f)) hk polynomial_rings_eq_lem_774 hpos h_lt_hyp_1466.le hL hr hη

end Arithmetic2.E.WittSubspaceNs908

import Proofs.PolynomialRings.PolynomialRingsNs340PolynomialRingsStruct210

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville MvPolynomial

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private lemma log_le_lem_936 {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith

private lemma polynomial_rings_le_lem_74 (hk : 1 ≤ k) : (0 : ℝ) < polynomialRingsDef_464 k := by
  unfold polynomialRingsDef_464; exact_mod_cast (show 0 < 4 * k by omega)

private lemma log_le_lem_1320 (hk : 1 ≤ k) : (0 : ℝ) < polynomialRingsDef_386 n k := by
  unfold polynomialRingsDef_386; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos (by omega) 2)

private lemma log_le_lem_268 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (matrix_eq_zero_lem_168 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (h_le_hyp_12064 : (q : ℝ) ≤ 2 * (polynomialRingsDef_464 k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ polynomialRingsDef_998 k * J ∧ Q' * Real.log q ≤ J ∧
      (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  set m : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with hm
  have hJ' : m ^ 2 ≤ J := by push_cast at matrix_eq_zero_lem_168; linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_2760 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ schemes_curves_mem_lem_272
  have h_le_hyp_2552 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_le_hyp_3604 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h_le_hyp_11174 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by nlinarith
  have artin_galois_eq_lem_782 : (Q' : ℝ) * k ^ 2 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_3604 h_ne_zero_hyp_604]
  have hm1 : 1 ≤ m := by nlinarith
  have h_step_hyp_51740 : m ≤ J := by nlinarith
  have hS : m ≤ √J := Real.le_sqrt_of_sq_le hJ'
  have val_fld_6544 : √J * √J = J := Real.mul_self_sqrt (by linarith)
  have mvpoly_poly_supp_mem_lem_114 : (polynomialRingsDef_464 k : ℝ) = 4 * k := by unfold polynomialRingsDef_464; push_cast; ring
  have h_prod_ne_zero_hyp_6 : 0 < (polynomialRingsDef_464 k : ℝ) * J := mul_pos (polynomial_rings_le_lem_74 hk) (by linarith)
  have hW : (polynomialRingsDef_464 k : ℝ) * J ≤ J * J := by
    rw [mvpoly_poly_supp_mem_lem_114]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by positivity
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * (2 * Real.log J) := by
    calc Real.log q ≤ Real.log (2 * ((polynomialRingsDef_464 k : ℝ) * J) ^ 10) := Real.log_le_log polynomial_rings_eq_lem_1442 h_le_hyp_12064
      _ = Real.log 2 + 10 * Real.log ((polynomialRingsDef_464 k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ h_prod_ne_zero_hyp_6.ne'), Real.log_pow]; push_cast; ring
      _ ≤ Real.log 2 + 10 * Real.log (J * J) := by gcongr
      _ = Real.log 2 + 10 * (2 * Real.log J) := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 := log_le_lem_936 (x := J) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * √J := by nlinarith [Real.sqrt_nonneg J]
  have core_arithmetic_eq_lem_23628 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ √J * (41 * √J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * J := by linear_combination 41 * val_fld_6544
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 * Real.log q ≤ m * Real.log q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL.le
    rw [polynomialRingsDef_998, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le]

private lemma log_le_lem_1608 {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hr : (0 : ℝ) < polynomialRingsDef_386 n k) :
    J / polynomialRingsDef_386 n k ≤ mvpolyPolyLogDef n k q J * Real.log q ∧
      (mvpolyPolyLogDef n k q J : ℝ) * Real.log q ≤ J / polynomialRingsDef_386 n k + Real.log q := by
  have h0 : 0 ≤ J / ((polynomialRingsDef_386 n k : ℝ) * Real.log q) := by positivity
  have he : J / ((polynomialRingsDef_386 n k : ℝ) * Real.log q) * Real.log q = J / polynomialRingsDef_386 n k := by
    field_simp
  unfold mvpolyPolyLogDef
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  · calc _ ≤ (J / ((polynomialRingsDef_386 n k : ℝ) * Real.log q) + 1) * Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h0).le hL.le
      _ = J / polynomialRingsDef_386 n k + Real.log q := by rw [add_mul, he, one_mul]

private lemma exp_abs_le_lem_24 (x : ℤ) : |(x : ℝ)| ≤ Real.exp (Arithmetic2.artinGaloisDef x) := by
  rw [Arithmetic2.artinGaloisDef, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _

private lemma log_le_lem_400 {U : ℤ} (h : 0 < U) : Arithmetic2.artinGaloisDef U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [Arithmetic2.artinGaloisDef, abs_of_pos (by linarith), max_eq_right h1]

private lemma log_le_lem_488 {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ Arithmetic2.artinGaloisDef U := by
  rw [Arithmetic2.artinGaloisDef, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    (le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _)))

private lemma log_le_lem_100 {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    Arithmetic2.artinGaloisDef y ≤ i * Real.log q := by
  rw [Arithmetic2.artinGaloisDef, ← Real.log_pow]
  exact Real.log_le_log (one_pos.trans_le (le_max_left _ _))
    (max_le (one_le_pow₀ (by exact_mod_cast hq)) (by exact_mod_cast h))

private lemma polynomial_rings_le_lem_470 {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q (show U.toNat ≠ 0 by omega))
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

private lemma card_supp_le_of_mvpoly_poly_lem_42 (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := fun a ha i =>
    (Finsupp.le_degree i a).trans ((MvPolynomial.le_totalDegree ha).trans h)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro a ha b hb hab
    ext i
    have h2 := congrArg Fin.val (congrFun hab i)
    have := key a ha i
    have := key b hb i
    simp only at h2
    omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

omit [Fintype ι] in
private lemma mvpoly_poly_supp_le_lem_78 (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {IsAbsExistsPred382 : ℕ} {J : ℝ} (matrix_linear_eq_lem_12664 : 0 < IsAbsExistsPred382)
    (hc : ∀ a, (IsAbsExistsPred382 : ℝ) * Arithmetic2.artinGaloisDef (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / IsAbsExistsPred382) * B ^ mvpolyPolySuppDef_94 w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (nsmul_eq_mul _ _).le)
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  have hcd : Arithmetic2.artinGaloisDef (U.coeff d) ≤ J / IsAbsExistsPred382 := by
    rw [le_div_iff₀ (by exact_mod_cast matrix_linear_eq_lem_12664)]; linarith [hc d]
  refine mul_le_mul ((exp_abs_le_lem_24 _).trans (Real.exp_le_exp.2 hcd)) ?_
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ mvpolyPolySuppDef_94 w U := pow_le_pow_right₀ hB (Finset.le_sup (f := Finsupp.weight w) hd)

private lemma log_le_lem_1196 {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hr : (0 : ℝ) < polynomialRingsDef_386 n k) {x : ℤ} {t : ℝ} (h : Arithmetic2.artinGaloisDef x ≤ t * J) :
    Arithmetic2.artinGaloisDef x ≤ ((mvpolyPolyLogDef n k q J * ⌈(polynomialRingsDef_386 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h2 := (log_le_lem_1608 (n := n) (k := k) (q := q) hL matrix_eq_zero_lem_168 hr).1
  calc Arithmetic2.artinGaloisDef x ≤ t * J := h
    _ = ((polynomialRingsDef_386 n k : ℝ) * t) * (J / polynomialRingsDef_386 n k) := by field_simp
    _ ≤ (⌈(polynomialRingsDef_386 n k : ℝ) * t⌉₊ : ℝ) * (mvpolyPolyLogDef n k q J * Real.log q) := by
        gcongr
        · exact Nat.le_ceil _
    _ = _ := by push_cast; ring

private lemma polynomial_rings_eq_lem_5716 (hk : 1 ≤ k) (x J : ℝ) :
    x / polynomialRingsDef_464 k * (polynomialRingsDef_464 k * J) = x * J ∧
      1 / (4 * (polynomialRingsDef_464 k : ℝ)) * (polynomialRingsDef_464 k * J) = J / 4 := by
  have := polynomial_rings_le_lem_74 hk
  constructor <;> field_simp

private lemma polynomial_rings_le_lem_744 (hk : 1 ≤ k) {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) : J ≤ polynomialRingsDef_464 k * J :=
  le_mul_of_one_le_left matrix_eq_zero_lem_168 (by unfold polynomialRingsDef_464; exact_mod_cast (show 1 ≤ 4 * k by omega))

private lemma polynomial_rings_le_lem_1112 {Q' : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J)
    (h : a ≤ b) : (Q' : ℝ) * (a - b) ≤ polynomialRingsDef_464 k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
    (matrix_eq_zero_lem_168.trans (polynomial_rings_le_lem_744 hk matrix_eq_zero_lem_168))

private lemma polynomial_rings_le_lem_808 {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

private lemma log_le_lem_200 {q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q)
    (matrix_eq_zero_lem_168 : 0 ≤ J) (hr : (0 : ℝ) < polynomialRingsDef_386 n k) (hη : Real.log q ≤ polynomialRingsDef_998 k * J) :
    (mvpolyPolyLogDef n k q J : ℝ) * Real.log q ≤ mvpolyPolyAbsDef_38 n k * (polynomialRingsDef_464 k * J) := by
  have h := (log_le_lem_1608 (n := n) (k := k) (q := q) hL matrix_eq_zero_lem_168 hr).2
  rw [mvpolyPolyAbsDef_38, (polynomial_rings_eq_lem_5716 hk _ _).1]
  linarith [show (1 / (polynomialRingsDef_386 n k : ℝ) + polynomialRingsDef_998 k) * J =
    J / polynomialRingsDef_386 n k + polynomialRingsDef_998 k * J by ring]

private lemma log_le_lem_278 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (h_le_hyp_2596 : Arithmetic2.artinGaloisDef U ≤ J / 4) (h_eq_hyp_9128 : Q' * Real.log q ≤ J) (matrix_eq_zero_lem_168 : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤
        1 / (4 * (polynomialRingsDef_464 k : ℝ)) * (polynomialRingsDef_464 k * J) ∧
      (Q' : ℝ) * (Arithmetic2.artinGaloisDef U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ polynomialRingsDef_464 k * J := by
  obtain ⟨h1, h2⟩ := polynomial_rings_le_lem_470 hq hU
  have a1 := log_le_lem_488 (by omega) h1
  have a2 := log_le_lem_100 (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [(polynomial_rings_eq_lem_5716 hk 0 J).2]; linarith, ?_⟩
  calc (Q' : ℝ) * (Arithmetic2.artinGaloisDef U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := h_eq_hyp_9128
    _ ≤ polynomialRingsDef_464 k * J := polynomial_rings_le_lem_744 hk matrix_eq_zero_lem_168

private lemma log_le_lem_1004 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (h_le_hyp_2596 : Arithmetic2.artinGaloisDef U ≤ J / 4) (hη : Real.log q ≤ polynomialRingsDef_998 k * J) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / 4 + polynomialRingsDef_998 k) / polynomialRingsDef_464 k * (polynomialRingsDef_464 k * J) ∧
      (Q' : ℝ) * (Arithmetic2.artinGaloisDef (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ polynomialRingsDef_464 k * J := by
  obtain ⟨h1, h2⟩ := polynomial_rings_le_lem_470 hq hU
  have a1 := log_le_lem_488 (by omega) h1
  have h3 := Int.emod_nonneg ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, polynomial_rings_le_lem_1112 hk matrix_eq_zero_lem_168
    (log_le_lem_100 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [(polynomial_rings_eq_lem_5716 hk _ _).1]
  push_cast
  linarith [show (1 / 4 + polynomialRingsDef_998 k) * J = J / 4 + polynomialRingsDef_998 k * J by ring]

private lemma abs_le_lem_1858 {q : ℕ} {U : ℤ} (hU : 0 < U) (a i : ℕ)
    (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤
      (q : ℤ) ^ (a + 1) := by
  set N := (q : ℤ) ^ a * (q : ℤ) ^ (i + 1)
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hU.ne',
    abs_of_nonneg (Int.ediv_nonneg (by positivity) hU.le)]
  have h5 : N ≤ (q : ℤ) ^ (a + 1) * U := by
    calc N = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right ((Int.ediv_mul_le N hU.ne').trans h5) hU

private lemma log_le_lem_1076 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (matrix_eq_zero_lem_168 : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < polynomialRingsDef_386 n k)
    (hη : Real.log q ≤ polynomialRingsDef_998 k * J) :
    ((mvpolyPolyLogDef n k q J + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / (polynomialRingsDef_386 n k : ℝ) + 2 * polynomialRingsDef_998 k) / polynomialRingsDef_464 k * (polynomialRingsDef_464 k * J) ∧
      (Q' : ℝ) * (Arithmetic2.artinGaloisDef (((q : ℤ) ^ mvpolyPolyLogDef n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ mvpolyPolyLogDef n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((mvpolyPolyLogDef n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ polynomialRingsDef_464 k * J := by
  obtain ⟨h1, -⟩ := polynomial_rings_le_lem_470 hq hU
  have h2 := (log_le_lem_1608 (n := n) (k := k) (q := q) hL matrix_eq_zero_lem_168 hr).2
  refine ⟨?_, polynomial_rings_le_lem_1112 hk matrix_eq_zero_lem_168
    (log_le_lem_100 (by omega) (abs_le_lem_1858 hU _ _ h1))⟩
  rw [(polynomial_rings_eq_lem_5716 hk _ _).1]
  push_cast
  linarith [show (1 / (polynomialRingsDef_386 n k : ℝ) + 2 * polynomialRingsDef_998 k) * J =
    J / polynomialRingsDef_386 n k + 2 * (polynomialRingsDef_998 k * J) by ring]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_982 {Q' IsAbsExistsPred382 q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hr : (0 : ℝ) < polynomialRingsDef_386 n k)
    (hI : (mvpolyPolyLogDef n k q J : ℝ) * Real.log q ≤ mvpolyPolyAbsDef_38 n k * (polynomialRingsDef_464 k * J))
    (h_coeff_mem_hyp_6 : (Q' : ℝ) * k ^ 2 ≤ J) (h_step_hyp_2524 : Q' + 1 ≤ IsAbsExistsPred382) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, Arithmetic2.artinGaloisDef (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (h_step_hyp_30148 : Arithmetic2.ArtinGaloisNs60 k IsAbsExistsPred382 J U)
    (hU : 0 < eval z U) :
    ((mvpolyPolyLogDef n k q J * mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) U : ℝ) * mvpolyPolyAbsDef_38 n k * (polynomialRingsDef_464 k * J) ∧
      (Q' : ℝ) * (Arithmetic2.artinGaloisDef ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((mvpolyPolyLogDef n k q J * mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) U : ℕ) : ℝ) * Real.log q) ≤
        polynomialRingsDef_464 k * J := by
  refine ⟨polynomial_rings_le_lem_808 hI, ?_⟩
  set I := mvpolyPolyLogDef n k q J
  set E := mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) U
  have polynomial_rings_eq_lem_1442 : 0 < q := by omega
  have h_step_hyp_16228 : (0 : ℝ) < q := by exact_mod_cast polynomial_rings_eq_lem_1442
  have matrix_linear_eq_lem_12664 : 0 < IsAbsExistsPred382 := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ I := one_le_pow₀ (by exact_mod_cast hq.le)
  have h_step_hyp_35344 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ I) ^ mvpolyPolyDef_696 n k τ l := by
    intro l
    rw [← pow_mul, ← Real.exp_log (pow_pos h_step_hyp_16228 _), Real.log_pow]
    exact (exp_abs_le_lem_24 _).trans (Real.exp_le_exp.2 (log_le_lem_1196 hL matrix_eq_zero_lem_168 hr (hz l)))
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    exact_mod_cast (card_supp_le_of_mvpoly_poly_lem_42 U h_step_hyp_30148.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
  have h_ideal_hyp_70 : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / IsAbsExistsPred382) * ((q : ℝ) ^ I) ^ E := by positivity
  have h2 : ((eval z U : ℤ) : ℝ) ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / IsAbsExistsPred382) * ((q : ℝ) ^ I) ^ E) :=
    (le_abs_self _).trans ((mvpoly_poly_supp_le_lem_78 U z _ hB h_step_hyp_35344 matrix_linear_eq_lem_12664 h_step_hyp_30148.2).trans
      (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤
      k * Real.log ((k : ℝ) + 1) + (J / IsAbsExistsPred382 + ((I * E : ℕ) : ℝ) * Real.log q) := by
    calc _ ≤ Real.log (((k : ℝ) + 1) ^ k * (Real.exp (J / IsAbsExistsPred382) * ((q : ℝ) ^ I) ^ E)) :=
          Real.log_le_log h_ideal_hyp_70 h2
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (by positivity), Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  have h5 := log_le_lem_488 polynomial_rings_eq_lem_1442 (polynomial_rings_le_lem_470 hq hU).1
  rw [log_le_lem_400 hU] at h5
  have core_arithmetic_eq_lem_23628 : Arithmetic2.artinGaloisDef ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤
      (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    log_le_lem_100 polynomial_rings_eq_lem_1442 (abs_of_nonneg (by positivity)).le
  have h7 : k * Real.log ((k : ℝ) + 1) ≤ k * k := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  have h_dvd_hyp_98 : (Q' : ℝ) * (J / IsAbsExistsPred382) ≤ J := by
    have h_lt_hyp_1488 : (0 : ℝ) < IsAbsExistsPred382 := by exact_mod_cast matrix_linear_eq_lem_12664
    calc (Q' : ℝ) * (J / IsAbsExistsPred382) ≤ IsAbsExistsPred382 * (J / IsAbsExistsPred382) := by gcongr; exact_mod_cast (by omega : Q' ≤ IsAbsExistsPred382)
      _ = J := by field_simp
  have h_eq_hyp_32 : Arithmetic2.artinGaloisDef ((q : ℤ) ^ Nat.log q (eval z U).toNat) - ((I * E : ℕ) : ℝ) * Real.log q ≤
      k ^ 2 + J / IsAbsExistsPred382 := by
    rw [sq]; linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ (Q' : ℝ) * (k ^ 2 + J / IsAbsExistsPred382) := mul_le_mul_of_nonneg_left h_eq_hyp_32 (Nat.cast_nonneg _)
    _ ≤ J + J := by rw [mul_add]; exact add_le_add h_coeff_mem_hyp_6 h_dvd_hyp_98
    _ ≤ polynomialRingsDef_464 k * J := by unfold polynomialRingsDef_464; push_cast; nlinarith

theorem polynomial_rings_prop_of_mvpoly_poly_lem_210 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {IsAbsExistsPred382 Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (matrix_eq_zero_lem_168 : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ IsAbsExistsPred382) (hC : Arithmetic2.ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ) (hq : q.Prime)
    (h_le_hyp_12064 : (q : ℝ) ≤ 2 * (polynomialRingsDef_464 k * J) ^ 10) (l : PolynomialRingsStruct210 ι φ s) :
    mvpolyPolyDef_1046 n k q J τ z u l * Real.log q ≤ mvpolyPolyDef_734 n k τ u l * (polynomialRingsDef_464 k * J) ∧
      Q' * (Arithmetic2.artinGaloisDef (absMvpolyPolyDef_6 n k q J z u l) - mvpolyPolyDef_1046 n k q J τ z u l * Real.log q) ≤
        polynomialRingsDef_464 k * J := by
  have hk : 1 ≤ k := by omega
  have polynomial_rings_eq_lem_774 := hq.one_lt
  obtain ⟨hL, hη, h_eq_hyp_9128, h_coeff_mem_hyp_6, h_lt_hyp_1466⟩ := log_le_lem_268 hk matrix_eq_zero_lem_168 polynomial_rings_eq_lem_774 h_le_hyp_12064
  have hr : (0 : ℝ) < polynomialRingsDef_386 n k := log_le_lem_1320 hk
  have hI := log_le_lem_200 (n := n) hk hL h_lt_hyp_1466.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨polynomial_rings_le_lem_808 hI,
      polynomial_rings_le_lem_1112 hk h_lt_hyp_1466.le (log_le_lem_1196 hL h_lt_hyp_1466.le hr (hz l).1)⟩
  · refine ⟨hI, polynomial_rings_le_lem_1112 hk h_lt_hyp_1466.le ?_⟩
    simp only [absMvpolyPolyDef_6, Arithmetic2.artinGaloisDef, Int.cast_one, abs_one, max_self, Real.log_one]
    positivity
  · obtain ⟨h_step_hyp_30148, -, hpos, h_le_hyp_2596⟩ := (hu j j.2).1 f
    fin_cases a
    · exact log_le_lem_278 hk polynomial_rings_eq_lem_774 hpos h_le_hyp_2596 h_eq_hyp_9128 h_lt_hyp_1466.le
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_982 hk polynomial_rings_eq_lem_774 hι hL h_lt_hyp_1466.le hr hI h_coeff_mem_hyp_6 hQ (fun l => (hz l).1) h_step_hyp_30148 hpos
    · exact log_le_lem_1004 hk polynomial_rings_eq_lem_774 hpos h_le_hyp_2596 hη h_lt_hyp_1466.le _
    · exact log_le_lem_1076 hk polynomial_rings_eq_lem_774 hpos h_lt_hyp_1466.le hL hr hη

end ExplicitBounds.PolynomialRingsNs340

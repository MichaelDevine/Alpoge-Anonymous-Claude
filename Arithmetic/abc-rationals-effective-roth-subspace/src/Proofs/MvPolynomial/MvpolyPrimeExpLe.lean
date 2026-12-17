import Proofs.MvPolynomial.MvpolyLogNnreal2

noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 MvPolynomial

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private lemma log_le_lem_493 {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith

private lemma aux_lt_lem_45 (hk : 1 ≤ k) : (0 : ℝ) < auxDef_4985 k := by
  unfold auxDef_4985; exact_mod_cast (show 0 < 4 * k by omega)

private lemma aux_lt_lem_1066 (hk : 1 ≤ k) : (0 : ℝ) < auxDef_4315 n k := by
  unfold auxDef_4315; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos (by omega) 2)

private lemma log_le_lem_137 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (aux_sym_5952 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (h_step_43330 : (q : ℝ) ≤ 2 * (auxDef_4985 k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ auxDef_11171 k * J ∧ Q' * Real.log q ≤ J ∧
      (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  set m : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with hm
  have hJ' : m ^ 2 ≤ J := by push_cast at aux_sym_5952; linarith
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_10197 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ aux_sym_6640
  have h_step_9346 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ aux_sym_6640 (by norm_num)
  have h_step_13075 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ aux_sym_6640 (by norm_num)
  have h_step_17208 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h_step_40041 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by nlinarith
  have aux_sym_1068 : (Q' : ℝ) * k ^ 2 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left h_step_13075 h_step_17208]
  have hm1 : 1 ≤ m := by nlinarith
  have h_step_45809 : m ≤ J := by nlinarith
  have hS : m ≤ √J := Real.le_sqrt_of_sq_le hJ'
  have aux_sym_10652 : √J * √J = J := Real.mul_self_sqrt (by linarith)
  have aux_sym_9897 : (auxDef_4985 k : ℝ) = 4 * k := by unfold auxDef_4985; push_cast; ring
  have h_step_30850 : 0 < (auxDef_4985 k : ℝ) * J := mul_pos (aux_lt_lem_45 hk) (by linarith)
  have hW : (auxDef_4985 k : ℝ) * J ≤ J * J := by
    rw [aux_sym_9897]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have aux_sym_2439 : (0 : ℝ) < q := by positivity
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * (2 * Real.log J) := by
    calc Real.log q ≤ Real.log (2 * ((auxDef_4985 k : ℝ) * J) ^ 10) := Real.log_le_log aux_sym_2439 h_step_43330
      _ = Real.log 2 + 10 * Real.log ((auxDef_4985 k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ h_step_30850.ne'), Real.log_pow]; push_cast; ring
      _ ≤ Real.log 2 + 10 * Real.log (J * J) := by gcongr
      _ = Real.log 2 + 10 * (2 * Real.log J) := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 := log_le_lem_493 (x := J) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * √J := by nlinarith [Real.sqrt_nonneg J]
  have aux_sym_10106 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ √J * (41 * √J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * J := by linear_combination 41 * aux_sym_10652
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 * Real.log q ≤ m * Real.log q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL.le
    rw [auxDef_11171, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le]

private lemma log_le_lem_864 {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (aux_sym_5952 : 0 ≤ J)
    (hr : (0 : ℝ) < auxDef_4315 n k) :
    J / auxDef_4315 n k ≤ aux_sym_454 n k q J * Real.log q ∧
      (aux_sym_454 n k q J : ℝ) * Real.log q ≤ J / auxDef_4315 n k + Real.log q := by
  have h0 : 0 ≤ J / ((auxDef_4315 n k : ℝ) * Real.log q) := by positivity
  have he : J / ((auxDef_4315 n k : ℝ) * Real.log q) * Real.log q = J / auxDef_4315 n k := by
    field_simp
  unfold aux_sym_454
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  · calc _ ≤ (J / ((auxDef_4315 n k : ℝ) * Real.log q) + 1) * Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h0).le hL.le
      _ = J / auxDef_4315 n k + Real.log q := by rw [add_mul, he, one_mul]

private lemma exp_le_lem_201 (x : ℤ) : |(x : ℝ)| ≤ Real.exp (aux_sym_5167.aux_sym_17 x) := by
  rw [aux_sym_5167.aux_sym_17, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _

private lemma log_eq_lem_30 {U : ℤ} (h : 0 < U) : aux_sym_5167.aux_sym_17 U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [aux_sym_5167.aux_sym_17, abs_of_pos (by linarith), max_eq_right h1]

private lemma log_le_lem_242 {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ aux_sym_5167.aux_sym_17 U := by
  rw [aux_sym_5167.aux_sym_17, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    (le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _)))

private lemma log_le_lem_43 {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    aux_sym_5167.aux_sym_17 y ≤ i * Real.log q := by
  rw [aux_sym_5167.aux_sym_17, ← Real.log_pow]
  exact Real.log_le_log (one_pos.trans_le (le_max_left _ _))
    (max_le (one_le_pow₀ (by exact_mod_cast hq)) (by exact_mod_cast h))

private lemma log_le_lem_202 {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q (show U.toNat ≠ 0 by omega))
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

private lemma aux_sym_9947 (U : MvPolynomial ι ℤ) {k : ℕ}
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
private lemma eval_le_lem_15 (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {aux_sym_10966 : ℕ} {J : ℝ} (aux_sym_9943 : 0 < aux_sym_10966)
    (hc : ∀ a, (aux_sym_10966 : ℝ) * aux_sym_5167.aux_sym_17 (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / aux_sym_10966) * B ^ aux_sym_10427 w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (nsmul_eq_mul _ _).le)
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  have hcd : aux_sym_5167.aux_sym_17 (U.coeff d) ≤ J / aux_sym_10966 := by
    rw [le_div_iff₀ (by exact_mod_cast aux_sym_9943)]; linarith [hc d]
  refine mul_le_mul ((exp_le_lem_201 _).trans (Real.exp_le_exp.2 hcd)) ?_
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ aux_sym_10427 w U := pow_le_pow_right₀ hB (Finset.le_sup (f := Finsupp.weight w) hd)

private lemma log_le_lem_646 {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (aux_sym_5952 : 0 ≤ J)
    (hr : (0 : ℝ) < auxDef_4315 n k) {x : ℤ} {t : ℝ} (h : aux_sym_5167.aux_sym_17 x ≤ t * J) :
    aux_sym_5167.aux_sym_17 x ≤ ((aux_sym_454 n k q J * ⌈(auxDef_4315 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h2 := (log_le_lem_864 (n := n) (k := k) (q := q) hL aux_sym_5952 hr).1
  calc aux_sym_5167.aux_sym_17 x ≤ t * J := h
    _ = ((auxDef_4315 n k : ℝ) * t) * (J / auxDef_4315 n k) := by field_simp
    _ ≤ (⌈(auxDef_4315 n k : ℝ) * t⌉₊ : ℝ) * (aux_sym_454 n k q J * Real.log q) := by
        gcongr
        · exact Nat.le_ceil _
    _ = _ := by push_cast; ring

private lemma aux_eq_lem_12714 (hk : 1 ≤ k) (x J : ℝ) :
    x / auxDef_4985 k * (auxDef_4985 k * J) = x * J ∧
      1 / (4 * (auxDef_4985 k : ℝ)) * (auxDef_4985 k * J) = J / 4 := by
  have := aux_lt_lem_45 hk
  constructor <;> field_simp

private lemma aux_le_lem_4020 (hk : 1 ≤ k) {J : ℝ} (aux_sym_5952 : 0 ≤ J) : J ≤ auxDef_4985 k * J :=
  le_mul_of_one_le_left aux_sym_5952 (by unfold auxDef_4985; exact_mod_cast (show 1 ≤ 4 * k by omega))

private lemma aux_le_lem_6032 {Q' : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (aux_sym_5952 : 0 ≤ J)
    (h : a ≤ b) : (Q' : ℝ) * (a - b) ≤ auxDef_4985 k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
    (aux_sym_5952.trans (aux_le_lem_4020 hk aux_sym_5952))

private lemma aux_le_lem_4343 {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

private lemma log_le_lem_104 {q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q)
    (aux_sym_5952 : 0 ≤ J) (hr : (0 : ℝ) < auxDef_4315 n k) (hη : Real.log q ≤ auxDef_11171 k * J) :
    (aux_sym_454 n k q J : ℝ) * Real.log q ≤ auxDef_7826 n k * (auxDef_4985 k * J) := by
  have h := (log_le_lem_864 (n := n) (k := k) (q := q) hL aux_sym_5952 hr).2
  rw [auxDef_7826, (aux_eq_lem_12714 hk _ _).1]
  linarith [show (1 / (auxDef_4315 n k : ℝ) + auxDef_11171 k) * J =
    J / auxDef_4315 n k + auxDef_11171 k * J by ring]

private lemma log_le_lem_142 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (h_step_9611 : aux_sym_5167.aux_sym_17 U ≤ J / 4) (h_step_52295 : Q' * Real.log q ≤ J) (aux_sym_5952 : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤
        1 / (4 * (auxDef_4985 k : ℝ)) * (auxDef_4985 k * J) ∧
      (Q' : ℝ) * (aux_sym_5167.aux_sym_17 U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ auxDef_4985 k * J := by
  obtain ⟨h1, h2⟩ := log_le_lem_202 hq hU
  have a1 := log_le_lem_242 (by omega) h1
  have a2 := log_le_lem_43 (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [(aux_eq_lem_12714 hk 0 J).2]; linarith, ?_⟩
  calc (Q' : ℝ) * (aux_sym_5167.aux_sym_17 U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := h_step_52295
    _ ≤ auxDef_4985 k * J := aux_le_lem_4020 hk aux_sym_5952

private lemma log_le_lem_531 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (h_step_9611 : aux_sym_5167.aux_sym_17 U ≤ J / 4) (hη : Real.log q ≤ auxDef_11171 k * J) (aux_sym_5952 : 0 ≤ J)
    (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / 4 + auxDef_11171 k) / auxDef_4985 k * (auxDef_4985 k * J) ∧
      (Q' : ℝ) * (aux_sym_5167.aux_sym_17 (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ auxDef_4985 k * J := by
  obtain ⟨h1, h2⟩ := log_le_lem_202 hq hU
  have a1 := log_le_lem_242 (by omega) h1
  have h3 := Int.emod_nonneg ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, aux_le_lem_6032 hk aux_sym_5952
    (log_le_lem_43 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [(aux_eq_lem_12714 hk _ _).1]
  push_cast
  linarith [show (1 / 4 + auxDef_11171 k) * J = J / 4 + auxDef_11171 k * J by ring]

private lemma aux_le_lem_8119 {q : ℕ} {U : ℤ} (hU : 0 < U) (a i : ℕ)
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

private lemma log_le_lem_577 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (aux_sym_5952 : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < auxDef_4315 n k)
    (hη : Real.log q ≤ auxDef_11171 k * J) :
    ((aux_sym_454 n k q J + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / (auxDef_4315 n k : ℝ) + 2 * auxDef_11171 k) / auxDef_4985 k * (auxDef_4985 k * J) ∧
      (Q' : ℝ) * (aux_sym_5167.aux_sym_17 (((q : ℤ) ^ aux_sym_454 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ aux_sym_454 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((aux_sym_454 n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ auxDef_4985 k * J := by
  obtain ⟨h1, -⟩ := log_le_lem_202 hq hU
  have h2 := (log_le_lem_864 (n := n) (k := k) (q := q) hL aux_sym_5952 hr).2
  refine ⟨?_, aux_le_lem_6032 hk aux_sym_5952
    (log_le_lem_43 (by omega) (aux_le_lem_8119 hU _ _ h1))⟩
  rw [(aux_eq_lem_12714 hk _ _).1]
  push_cast
  linarith [show (1 / (auxDef_4315 n k : ℝ) + 2 * auxDef_11171 k) * J =
    J / auxDef_4315 n k + 2 * (auxDef_11171 k * J) by ring]

private lemma log_eval_le_of_mvpoly_lem_2 {Q' aux_sym_10966 q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (aux_sym_5952 : 0 ≤ J)
    (hr : (0 : ℝ) < auxDef_4315 n k)
    (hI : (aux_sym_454 n k q J : ℝ) * Real.log q ≤ auxDef_7826 n k * (auxDef_4985 k * J))
    (h_step_17065 : (Q' : ℝ) * k ^ 2 ≤ J) (h_step_2166 : Q' + 1 ≤ aux_sym_10966) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (h_step_26619 : aux_sym_5167.AuxNs296 k aux_sym_10966 J U)
    (hU : 0 < eval z U) :
    ((aux_sym_454 n k q J * aux_sym_10427 (aux_sym_5226 n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (aux_sym_10427 (aux_sym_5226 n k τ) U : ℝ) * auxDef_7826 n k * (auxDef_4985 k * J) ∧
      (Q' : ℝ) * (aux_sym_5167.aux_sym_17 ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((aux_sym_454 n k q J * aux_sym_10427 (aux_sym_5226 n k τ) U : ℕ) : ℝ) * Real.log q) ≤
        auxDef_4985 k * J := by
  refine ⟨aux_le_lem_4343 hI, ?_⟩
  set I := aux_sym_454 n k q J
  set E := aux_sym_10427 (aux_sym_5226 n k τ) U
  have aux_sym_2439 : 0 < q := by omega
  have h_step_14299 : (0 : ℝ) < q := by exact_mod_cast aux_sym_2439
  have aux_sym_9943 : 0 < aux_sym_10966 := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ I := one_le_pow₀ (by exact_mod_cast hq.le)
  have h_step_31160 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ I) ^ aux_sym_5226 n k τ l := by
    intro l
    rw [← pow_mul, ← Real.exp_log (pow_pos h_step_14299 _), Real.log_pow]
    exact (exp_le_lem_201 _).trans (Real.exp_le_exp.2 (log_le_lem_646 hL aux_sym_5952 hr (hz l)))
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    exact_mod_cast (aux_sym_9947 U h_step_26619.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
  have h_step_23503 : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / aux_sym_10966) * ((q : ℝ) ^ I) ^ E := by positivity
  have h2 : ((eval z U : ℤ) : ℝ) ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / aux_sym_10966) * ((q : ℝ) ^ I) ^ E) :=
    (le_abs_self _).trans ((eval_le_lem_15 U z _ hB h_step_31160 aux_sym_9943 h_step_26619.2).trans
      (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤
      k * Real.log ((k : ℝ) + 1) + (J / aux_sym_10966 + ((I * E : ℕ) : ℝ) * Real.log q) := by
    calc _ ≤ Real.log (((k : ℝ) + 1) ^ k * (Real.exp (J / aux_sym_10966) * ((q : ℝ) ^ I) ^ E)) :=
          Real.log_le_log h_step_23503 h2
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (by positivity), Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  have h5 := log_le_lem_242 aux_sym_2439 (log_le_lem_202 hq hU).1
  rw [log_eq_lem_30 hU] at h5
  have aux_sym_10106 : aux_sym_5167.aux_sym_17 ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤
      (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    log_le_lem_43 aux_sym_2439 (abs_of_nonneg (by positivity)).le
  have h7 : k * Real.log ((k : ℝ) + 1) ≤ k * k := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  have h_step_21241 : (Q' : ℝ) * (J / aux_sym_10966) ≤ J := by
    have h_step_35832 : (0 : ℝ) < aux_sym_10966 := by exact_mod_cast aux_sym_9943
    calc (Q' : ℝ) * (J / aux_sym_10966) ≤ aux_sym_10966 * (J / aux_sym_10966) := by gcongr; exact_mod_cast (by omega : Q' ≤ aux_sym_10966)
      _ = J := by field_simp
  have h_step_256 : aux_sym_5167.aux_sym_17 ((q : ℤ) ^ Nat.log q (eval z U).toNat) - ((I * E : ℕ) : ℝ) * Real.log q ≤
      k ^ 2 + J / aux_sym_10966 := by
    rw [sq]; linarith
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ (Q' : ℝ) * (k ^ 2 + J / aux_sym_10966) := mul_le_mul_of_nonneg_left h_step_256 (Nat.cast_nonneg _)
    _ ≤ J + J := by rw [mul_add]; exact add_le_add h_step_17065 h_step_21241
    _ ≤ auxDef_4985 k * J := by unfold auxDef_4985; push_cast; nlinarith

theorem log_le_of_mvpoly_prime_lem (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {aux_sym_10966 Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (aux_sym_5952 : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ aux_sym_10966) (hC : aux_sym_5167.aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ) (hq : q.Prime)
    (h_step_43330 : (q : ℝ) ≤ 2 * (auxDef_4985 k * J) ^ 10) (l : auxDef_6520 ι φ s) :
    mvpolyDef_246 n k q J τ z u l * Real.log q ≤ mvpolyDef_167 n k τ u l * (auxDef_4985 k * J) ∧
      Q' * (aux_sym_5167.aux_sym_17 (mvpolyEvalDef_49 n k q J z u l) - mvpolyDef_246 n k q J τ z u l * Real.log q) ≤
        auxDef_4985 k * J := by
  have hk : 1 ≤ k := by omega
  have aux_sym_1386 := hq.one_lt
  obtain ⟨hL, hη, h_step_52295, h_step_17065, h_step_35628⟩ := log_le_lem_137 hk aux_sym_5952 aux_sym_1386 h_step_43330
  have hr : (0 : ℝ) < auxDef_4315 n k := aux_lt_lem_1066 hk
  have hI := log_le_lem_104 (n := n) hk hL h_step_35628.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨aux_le_lem_4343 hI,
      aux_le_lem_6032 hk h_step_35628.le (log_le_lem_646 hL h_step_35628.le hr (hz l).1)⟩
  · refine ⟨hI, aux_le_lem_6032 hk h_step_35628.le ?_⟩
    simp only [mvpolyEvalDef_49, aux_sym_5167.aux_sym_17, Int.cast_one, abs_one, max_self, Real.log_one]
    positivity
  · obtain ⟨h_step_26619, -, hpos, h_step_9611⟩ := (hu j j.2).1 f
    fin_cases a
    · exact log_le_lem_142 hk aux_sym_1386 hpos h_step_9611 h_step_52295 h_step_35628.le
    · exact log_eval_le_of_mvpoly_lem_2 hk aux_sym_1386 hι hL h_step_35628.le hr hI h_step_17065 hQ (fun l => (hz l).1) h_step_26619 hpos
    · exact log_le_lem_531 hk aux_sym_1386 hpos h_step_9611 hη h_step_35628.le _
    · exact log_le_lem_577 hk aux_sym_1386 hpos h_step_35628.le hL hr hη

end aux_sym_4781.AuxNs1107

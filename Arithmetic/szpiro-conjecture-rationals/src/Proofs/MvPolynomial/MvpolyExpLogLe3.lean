import Proofs.MvPolynomial.MvpolyPrimeLog2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 MvPolynomial

theorem log_sqrt_le_lem_79 {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Real.log_sqrt hx
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h)
    linarith

theorem log_le_lem_830 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (aux_sym_5952 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (h_step_43330 : (q : ℝ) ≤ 2 * (auxDef_12700 k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ auxDef_6706 k * J ∧ Q' * Real.log q ≤ J ∧ (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) := ⟨_, rfl⟩
  have hJ' : m ^ 2 ≤ J := by rw [hm]; push_cast at aux_sym_5952; norm_num at aux_sym_5952 ⊢; linarith
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_10197 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ aux_sym_6640
  have h_step_9346 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ aux_sym_6640 (by norm_num)
  have h_step_13075 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ aux_sym_6640 (by norm_num)
  have h_step_34632 : (k : ℝ) ≤ (k : ℝ) ^ 8 := by simpa using pow_le_pow_right₀ aux_sym_6640 (show 1 ≤ 8 by norm_num)
  have h_step_17208 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hm1 : 10 ^ 4 * (k : ℝ) ^ 8 ≤ m := by rw [hm]; nlinarith
  have h_step_40041 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by rw [hm]; nlinarith
  have aux_sym_1068 : (Q' : ℝ) * k ^ 2 ≤ m := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left h_step_13075 h_step_17208]
  have hm0 : 1 ≤ m := by linarith
  have h_step_45809 : m ≤ J := by nlinarith
  have hS : m ≤ Real.sqrt J := by
    have h := Real.sqrt_le_sqrt hJ'
    rwa [Real.sqrt_sq (by linarith)] at h
  have aux_sym_10652 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt J := by linarith
  have aux_sym_9897 : (auxDef_12700 k : ℝ) = 4 * k := by unfold auxDef_12700; push_cast; ring
  have h_step_30850 : 0 < (auxDef_12700 k : ℝ) * J := by rw [aux_sym_9897]; exact mul_pos (by linarith) (by linarith)
  have hW : (auxDef_12700 k : ℝ) * J ≤ J * J := by
    rw [aux_sym_9897]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * Real.log ((auxDef_12700 k : ℝ) * J) := by
    calc Real.log q ≤ Real.log (2 * ((auxDef_12700 k : ℝ) * J) ^ 10) := Real.log_le_log aux_sym_2439 h_step_43330
      _ = Real.log 2 + 10 * Real.log ((auxDef_12700 k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ h_step_30850.ne'), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((auxDef_12700 k : ℝ) * J) ≤ 2 * Real.log J := by
    calc Real.log ((auxDef_12700 k : ℝ) * J) ≤ Real.log (J * J) := Real.log_le_log h_step_30850 hW
      _ = 2 * Real.log J := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h3 : Real.log J ≤ 2 * Real.sqrt J := log_sqrt_le_lem_79 (by linarith)
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * Real.sqrt J := by linarith
  have aux_sym_10106 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ Real.sqrt J * (41 * Real.sqrt J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * (Real.sqrt J * Real.sqrt J) := by ring
      _ = 41 * J := by rw [aux_sym_10652]
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 ≤ m := by nlinarith
    have h_step_21241 := mul_le_mul_of_nonneg_right h7 hL.le
    unfold auxDef_6706
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · have h_step_21241 := mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le
    nlinarith

theorem log_le_lem_469 {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (aux_sym_5952 : 0 ≤ J)
    (hr : (0 : ℝ) < aux_sym_6686 n k) :
    J / aux_sym_6686 n k ≤ aux_sym_6111 n k q J * Real.log q ∧ (aux_sym_6111 n k q J : ℝ) * Real.log q ≤ J / aux_sym_6686 n k + Real.log q := by
  have h0 : 0 ≤ J / ((aux_sym_6686 n k : ℝ) * Real.log q) := div_nonneg aux_sym_5952 (mul_pos hr hL).le
  have h1 := Nat.le_ceil (J / ((aux_sym_6686 n k : ℝ) * Real.log q))
  have h2 := Nat.ceil_lt_add_one h0
  have he : J / ((aux_sym_6686 n k : ℝ) * Real.log q) * Real.log q = J / aux_sym_6686 n k := by
    field_simp
  unfold aux_sym_6111
  constructor
  · calc J / aux_sym_6686 n k = J / ((aux_sym_6686 n k : ℝ) * Real.log q) * Real.log q := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hL.le
  · calc (⌈J / ((aux_sym_6686 n k : ℝ) * Real.log q)⌉₊ : ℝ) * Real.log q
        ≤ (J / ((aux_sym_6686 n k : ℝ) * Real.log q) + 1) * Real.log q := mul_le_mul_of_nonneg_right h2.le hL.le
      _ = J / aux_sym_6686 n k + Real.log q := by rw [add_mul, he, one_mul]

theorem aux_eq_lem_12280 {k : ℕ} (hk : 1 ≤ k) (x J : ℝ) : x / auxDef_12700 k * (auxDef_12700 k * J) = x * J := by
  have : (0 : ℝ) < auxDef_12700 k := by unfold auxDef_12700; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem aux_eq_lem_7608 {k : ℕ} (hk : 1 ≤ k) (J : ℝ) : 1 / (4 * (auxDef_12700 k : ℝ)) * (auxDef_12700 k * J) = J / 4 := by
  have : (0 : ℝ) < auxDef_12700 k := by unfold auxDef_12700; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem aux_le_lem_4052 {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (aux_sym_5952 : 0 ≤ J) : J ≤ auxDef_12700 k * J :=
  le_mul_of_one_le_left aux_sym_5952 (by unfold auxDef_12700; exact_mod_cast (show 1 ≤ 4 * k by omega))

theorem log_eq_lem_30 {U : ℤ} (h : 0 < U) : aux_sym_17 U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [aux_sym_17, abs_of_pos (by linarith), max_eq_right h1]

theorem log_le_lem_242 {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ aux_sym_17 U := by
  have h1 : ((q : ℝ) ^ i) ≤ max 1 |(U : ℝ)| :=
    le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _))
  rw [aux_sym_17, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hq) _) h1

theorem log_le_lem_43 {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    aux_sym_17 y ≤ i * Real.log q := by
  have aux_sym_1386 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  have h1 : max 1 |(y : ℝ)| ≤ (q : ℝ) ^ i :=
    max_le aux_sym_1386 (by exact_mod_cast h)
  rw [aux_sym_17, ← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1

theorem le_of_log_lem_53 {q m : ℕ} (hq : 0 < q) {x : ℤ} (h : aux_sym_17 x ≤ m * Real.log q) :
    |(x : ℝ)| ≤ (q : ℝ) ^ m := by
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : max 1 |(x : ℝ)| = Real.exp (aux_sym_17 x) := by
    rw [aux_sym_17, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have h2 : Real.exp ((m : ℝ) * Real.log q) = (q : ℝ) ^ m := by
    rw [← Real.log_pow, Real.exp_log (pow_pos aux_sym_2439 _)]
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (aux_sym_17 x) := h1
    _ ≤ Real.exp ((m : ℝ) * Real.log q) := Real.exp_le_exp.2 h
    _ = (q : ℝ) ^ m := h2

theorem exp_le_lem_63 {c : ℤ} {aux_sym_10966 : ℕ} {J : ℝ} (aux_sym_9943 : 0 < aux_sym_10966) (h : (aux_sym_10966 : ℝ) * aux_sym_17 c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / aux_sym_10966) := by
  have h1 : aux_sym_17 c ≤ J / aux_sym_10966 := by
    rw [le_div_iff₀ (by exact_mod_cast aux_sym_9943)]; linarith
  have h2 : max 1 |(c : ℝ)| = Real.exp (aux_sym_17 c) := by
    rw [aux_sym_17, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (aux_sym_17 c) := h2
    _ ≤ Real.exp (J / aux_sym_10966) := Real.exp_le_exp.2 h1

theorem card_le_of_mvpoly_lem_19 {ι : Type} [Fintype ι] (U : MvPolynomial ι ℤ) {k : ℕ}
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

theorem exp_card_le_of_mvpoly_lem_2 {ι : Type} (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ}
    (hB : 1 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {aux_sym_10966 : ℕ} {J : ℝ} (aux_sym_9943 : 0 < aux_sym_10966)
    (hc : ∀ a, (aux_sym_10966 : ℝ) * aux_sym_17 (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / aux_sym_10966) * B ^ aux_sym_1547 w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (exp_le_lem_63 aux_sym_9943 (hc d)) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ aux_sym_1547 w U := pow_le_pow_right₀ hB (Finset.le_sup (f := fun a => Finsupp.weight w a) hd)

theorem log_le_lem_202 {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h0 : U.toNat ≠ 0 := by omega
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q h0)
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

theorem aux_le_lem_1492 {Q' k : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (aux_sym_5952 : 0 ≤ J) (h : a ≤ b) :
    (Q' : ℝ) * (a - b) ≤ auxDef_12700 k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans (aux_sym_5952.trans (aux_le_lem_4052 hk aux_sym_5952))

theorem aux_le_lem_4343 {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

theorem log_le_lem_520 {n k q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (aux_sym_5952 : 0 ≤ J)
    (hr : (0 : ℝ) < aux_sym_6686 n k) (hη : Real.log q ≤ auxDef_6706 k * J) :
    (aux_sym_6111 n k q J : ℝ) * Real.log q ≤ auxDef_709 n k * (auxDef_12700 k * J) := by
  have h := (log_le_lem_469 (n := n) (k := k) (q := q) hL aux_sym_5952 hr).2
  rw [auxDef_709, aux_eq_lem_12280 hk]
  have : (1 / (aux_sym_6686 n k : ℝ) + auxDef_6706 k) * J = J / aux_sym_6686 n k + auxDef_6706 k * J := by ring
  linarith

theorem log_le_lem_446 {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (aux_sym_5952 : 0 ≤ J)
    (hr : (0 : ℝ) < aux_sym_6686 n k) {x : ℤ} {t : ℝ} (h : aux_sym_17 x ≤ t * J) :
    aux_sym_17 x ≤ ((aux_sym_6111 n k q J * ⌈(aux_sym_6686 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h1 : (aux_sym_6686 n k : ℝ) * t ≤ ⌈(aux_sym_6686 n k : ℝ) * t⌉₊ := Nat.le_ceil _
  have h2 := (log_le_lem_469 (n := n) (k := k) (q := q) hL aux_sym_5952 hr).1
  have h3 : t * J = ((aux_sym_6686 n k : ℝ) * t) * (J / aux_sym_6686 n k) := by field_simp
  calc aux_sym_17 x ≤ t * J := h
    _ = ((aux_sym_6686 n k : ℝ) * t) * (J / aux_sym_6686 n k) := h3
    _ ≤ (⌈(aux_sym_6686 n k : ℝ) * t⌉₊ : ℝ) * (J / aux_sym_6686 n k) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg aux_sym_5952 hr.le)
    _ ≤ (⌈(aux_sym_6686 n k : ℝ) * t⌉₊ : ℝ) * (aux_sym_6111 n k q J * Real.log q) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((aux_sym_6111 n k q J * ⌈(aux_sym_6686 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by push_cast; ring

theorem log_le_lem_406 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (h_step_9611 : aux_sym_17 U ≤ J / 4) (h_step_52295 : Q' * Real.log q ≤ J) (aux_sym_5952 : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤ 1 / (4 * (auxDef_12700 k : ℝ)) * (auxDef_12700 k * J) ∧
    (Q' : ℝ) * (aux_sym_17 U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ auxDef_12700 k * J := by
  obtain ⟨h1, h2⟩ := log_le_lem_202 hq hU
  have a1 := log_le_lem_242 (by omega) h1
  have a2 := log_le_lem_43 (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [aux_eq_lem_7608 hk]; linarith, ?_⟩
  calc (Q' : ℝ) * (aux_sym_17 U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := h_step_52295
    _ ≤ auxDef_12700 k * J := aux_le_lem_4052 hk aux_sym_5952

theorem log_le_lem_599 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (h_step_9611 : aux_sym_17 U ≤ J / 4) (hη : Real.log q ≤ auxDef_6706 k * J) (aux_sym_5952 : 0 ≤ J) (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / 4 + auxDef_6706 k) / auxDef_12700 k * (auxDef_12700 k * J) ∧
    (Q' : ℝ) * (aux_sym_17 (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ auxDef_12700 k * J := by
  obtain ⟨h1, h2⟩ := log_le_lem_202 hq hU
  have a1 := log_le_lem_242 (by omega) h1
  have h3 : 0 ≤ ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U := Int.emod_nonneg _ hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, aux_le_lem_1492 hk aux_sym_5952
    (log_le_lem_43 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [aux_eq_lem_12280 hk]
  push_cast
  have : (1 / 4 + auxDef_6706 k) * J = J / 4 + auxDef_6706 k * J := by ring
  linarith

theorem aux_le_lem_5698 {q : ℕ} (hq : 0 < q) {U : ℤ} (hU : 0 < U) (a i : ℕ) (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤ (q : ℤ) ^ (a + 1) := by
  have aux_sym_6804 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) := by positivity
  have h1 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U =
      U * ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U) := by rw [Int.emod_def]; ring
  rw [h1, Int.mul_ediv_cancel_left _ hU.ne']
  have h2 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U := Int.ediv_nonneg aux_sym_6804 hU.le
  have h3 := Int.ediv_mul_le ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) hU.ne'
  have h4 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
  have h5 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) ≤ (q : ℤ) ^ (a + 1) * U := by
    rw [h4]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_of_nonneg h2]
  exact le_of_mul_le_mul_right (h3.trans h5) hU

theorem log_le_lem_340 {n k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (aux_sym_5952 : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < aux_sym_6686 n k) (hη : Real.log q ≤ auxDef_6706 k * J) :
    ((aux_sym_6111 n k q J + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) / auxDef_12700 k * (auxDef_12700 k * J) ∧
    (Q' : ℝ) * (aux_sym_17 (((q : ℤ) ^ aux_sym_6111 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ aux_sym_6111 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((aux_sym_6111 n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ auxDef_12700 k * J := by
  obtain ⟨h1, -⟩ := log_le_lem_202 hq hU
  have h2 := (log_le_lem_469 (n := n) (k := k) (q := q) hL aux_sym_5952 hr).2
  refine ⟨?_, aux_le_lem_1492 hk aux_sym_5952
    (log_le_lem_43 (by omega) (aux_le_lem_5698 (by omega) hU _ _ h1))⟩
  rw [aux_eq_lem_12280 hk]
  push_cast
  have : (1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) * J = J / aux_sym_6686 n k + 2 * (auxDef_6706 k * J) := by ring
  linarith

theorem log_eval_le_of_mvpoly_lem {ι : Type} [Fintype ι] {n k Q' aux_sym_10966 q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (aux_sym_5952 : 0 ≤ J) (hr : (0 : ℝ) < aux_sym_6686 n k)
    (hIQ : (aux_sym_6111 n k q J : ℝ) * Real.log q ≤ auxDef_709 n k * (auxDef_12700 k * J))
    (h_step_17065 : (Q' : ℝ) * k ^ 2 ≤ J) (h_step_2166 : Q' + 1 ≤ aux_sym_10966) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, aux_sym_17 (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (h_step_26619 : AuxNs296 k aux_sym_10966 J U) (hU : 0 < eval z U) :
    ((aux_sym_6111 n k q J * aux_sym_1547 (aux_sym_10288 n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (aux_sym_1547 (aux_sym_10288 n k τ) U : ℝ) * auxDef_709 n k * (auxDef_12700 k * J) ∧
    (Q' : ℝ) * (aux_sym_17 ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((aux_sym_6111 n k q J * aux_sym_1547 (aux_sym_10288 n k τ) U : ℕ) : ℝ) * Real.log q) ≤ auxDef_12700 k * J := by
  refine ⟨aux_le_lem_4343 hIQ, ?_⟩
  have aux_sym_2439 : 0 < q := by omega
  have h_step_14299 : (0 : ℝ) < q := by exact_mod_cast aux_sym_2439
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_9943 : 0 < aux_sym_10966 := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ aux_sym_6111 n k q J := one_le_pow₀ (by exact_mod_cast aux_sym_2439)
  have h_step_31160 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ aux_sym_6111 n k q J) ^ aux_sym_10288 n k τ l := by
    intro l
    rw [← pow_mul]
    exact le_of_log_lem_53 aux_sym_2439 (log_le_lem_446 hL aux_sym_5952 hr (hz l))
  have h1 := exp_card_le_of_mvpoly_lem_2 U z (aux_sym_10288 n k τ) hB h_step_31160 aux_sym_9943 h_step_26619.2
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    have := (card_le_of_mvpoly_lem_19 U h_step_26619.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
    exact_mod_cast this
  have h_step_23503 : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / aux_sym_10966) * ((q : ℝ) ^ aux_sym_6111 n k q J) ^ aux_sym_1547 (aux_sym_10288 n k τ) U :=
    mul_pos (Real.exp_pos _) (pow_pos (pow_pos h_step_14299 _) _)
  have h2 : ((eval z U : ℤ) : ℝ) ≤
      ((k : ℝ) + 1) ^ k * (Real.exp (J / aux_sym_10966) * ((q : ℝ) ^ aux_sym_6111 n k q J) ^ aux_sym_1547 (aux_sym_10288 n k τ) U) :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤ k * Real.log ((k : ℝ) + 1) +
      (J / aux_sym_10966 + ((aux_sym_6111 n k q J * aux_sym_1547 (aux_sym_10288 n k τ) U : ℕ) : ℝ) * Real.log q) := by
    calc Real.log ((eval z U : ℤ) : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ k *
          (Real.exp (J / aux_sym_10966) * ((q : ℝ) ^ aux_sym_6111 n k q J) ^ aux_sym_1547 (aux_sym_10288 n k τ) U)) := Real.log_le_log h_step_23503 h2
      _ = k * Real.log ((k : ℝ) + 1) +
          (J / aux_sym_10966 + ((aux_sym_6111 n k q J * aux_sym_1547 (aux_sym_10288 n k τ) U : ℕ) : ℝ) * Real.log q) := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (pow_pos (pow_pos h_step_14299 _) _).ne', Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  obtain ⟨h4, -⟩ := log_le_lem_202 hq hU
  have h5 := log_le_lem_242 aux_sym_2439 h4
  rw [log_eq_lem_30 hU] at h5
  have aux_sym_10106 : aux_sym_17 ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤ (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    log_le_lem_43 aux_sym_2439 (abs_of_nonneg (by positivity)).le
  have h7 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  have h_step_21577 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h_step_21241 : (Q' : ℝ) * (J / aux_sym_10966) ≤ J := by
    have h_step_35832 : (0 : ℝ) < aux_sym_10966 := by exact_mod_cast aux_sym_9943
    have : (Q' : ℝ) ≤ aux_sym_10966 := by exact_mod_cast (show Q' ≤ aux_sym_10966 by omega)
    calc (Q' : ℝ) * (J / aux_sym_10966) ≤ aux_sym_10966 * (J / aux_sym_10966) := mul_le_mul_of_nonneg_right this (div_nonneg aux_sym_5952 h_step_35832.le)
      _ = J := by field_simp
  have h_step_256 : aux_sym_17 ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
      ((aux_sym_6111 n k q J * aux_sym_1547 (aux_sym_10288 n k τ) U : ℕ) : ℝ) * Real.log q ≤ k ^ 2 + J / aux_sym_10966 := by
    rw [sq]; linarith
  calc (Q' : ℝ) * (aux_sym_17 ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((aux_sym_6111 n k q J * aux_sym_1547 (aux_sym_10288 n k τ) U : ℕ) : ℝ) * Real.log q) ≤ Q' * (k ^ 2 + J / aux_sym_10966) :=
        mul_le_mul_of_nonneg_left h_step_256 (Nat.cast_nonneg _)
    _ = Q' * k ^ 2 + Q' * (J / aux_sym_10966) := by ring
    _ ≤ J + J := add_le_add h_step_17065 h_step_21241
    _ ≤ auxDef_12700 k * J := by unfold auxDef_12700; push_cast; nlinarith

theorem aux_sym_9141 : mvpolyPrimeLogDef_5 := by
  intro ι κ φ _ _ _ n s k hι _ _ hn hnk _ aux_sym_10966 Q' J z ρ u g τ γ q aux_sym_5952 hQ hC hq h_step_43330 l
  have hk : 1 ≤ k := by omega
  have aux_sym_1386 := hq.one_lt
  obtain ⟨hL, hη, h_step_52295, h_step_17065, h_step_35628⟩ := log_le_lem_830 hk aux_sym_5952 aux_sym_1386 h_step_43330
  have hr : (0 : ℝ) < aux_sym_6686 n k := by
    unfold aux_sym_6686; exact_mod_cast Nat.mul_pos (by positivity : 0 < 4 * (n + 1)) (pow_pos (by omega : 0 < k) 2)
  have hIQ := log_le_lem_520 (n := n) hk hL h_step_35628.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨aux_le_lem_4343 (a := aux_sym_6111 n k q J) (b := aux_sym_10288 n k τ l) hIQ,
      aux_le_lem_1492 hk h_step_35628.le (log_le_lem_446 hL h_step_35628.le hr (hz l).1)⟩
  · refine ⟨hIQ, aux_le_lem_1492 hk h_step_35628.le ?_⟩
    show aux_sym_17 1 ≤ (aux_sym_6111 n k q J : ℝ) * Real.log q
    have : aux_sym_17 1 = 0 := by simp [aux_sym_17]
    rw [this]; positivity
  · obtain ⟨hU, -⟩ := hu j j.2
    obtain ⟨h_step_26619, -, hpos, h_step_9611⟩ := hU f
    fin_cases a
    · exact log_le_lem_406 (U := eval z (u j f)) hk aux_sym_1386 hpos h_step_9611 h_step_52295 h_step_35628.le
    · exact log_eval_le_of_mvpoly_lem (U := u j f) hk aux_sym_1386 hι hL h_step_35628.le hr hIQ h_step_17065 hQ (fun l => (hz l).1) h_step_26619 hpos
    · exact log_le_lem_599 (U := eval z (u j f)) hk aux_sym_1386 hpos h_step_9611 hη h_step_35628.le (aux_sym_6111 n k q J)
    · exact log_le_lem_340 (U := eval z (u j f)) hk aux_sym_1386 hpos h_step_35628.le hL hr hη

end aux_sym_5167.E.AuxNs5223

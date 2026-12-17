module
public import Proofs.NumberField.NumberFieldPlaceMvpoly55
public import Proofs.General.AuxLeLemmas21

public section
noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037.AuxNs3495
open aux_sym_5167.V.aux_sym_7037

theorem aux_le_lem_8631 (m : ℤ) : 0 ≤ aux_sym_17 m :=
  Real.log_nonneg (le_max_left _ _)

theorem log_eq_lem_35 {m : ℤ} (hm : m ≠ 0) : aux_sym_17 m = Real.log |(m : ℝ)| := by
  rw [aux_sym_17, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

theorem aux_eq_lem_5897 {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (a e : ℕ) :
    aux_sym_17 (m ^ a * n ^ e) = a * aux_sym_17 m + e * aux_sym_17 n := by
  have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hm)
  have hn' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
  rw [log_eq_lem_35 (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hn)), log_eq_lem_35 hm,
    log_eq_lem_35 hn]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Real.log_mul (pow_ne_zero _ hm') (pow_ne_zero _ hn'),
    Real.log_pow, Real.log_pow]

theorem aux_eq_lem_15958 {m : ℤ} (hm : m ≠ 0) (n : ℕ) : aux_sym_17 (m ^ n) = n * aux_sym_17 m := by
  simpa using aux_eq_lem_5897 hm one_ne_zero n 0

theorem coeff_le_of_mvpoly_lem_17 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) (m : σ →₀ ℕ) :
    aux_sym_17 (P.coeff m) ≤ b := by
  have habs : (P.coeff m).natAbs ≤ 2 ^ b := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hP.2
    · rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
      positivity
  have hle : max 1 |((P.coeff m : ℤ) : ℝ)| ≤ 2 ^ b := by
    refine max_le (one_le_pow₀ one_le_two) ?_
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast habs
  calc aux_sym_17 (P.coeff m) ≤ Real.log (2 ^ b) := Real.log_le_log (by positivity) hle
    _ = b * Real.log 2 := Real.log_pow _ _
    _ ≤ b * 1 := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
    _ = b := mul_one _

theorem aux_le_lem_5801 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g d t a e k aux_sym_7356 bs B aux_sym_6175 N : ℕ} (hg : 1 ≤ g)
    (hd : d ≤ g) (ht : t ≤ G g) (ha : a = g * (d * t * g + 1)) (h_step_44514 : e + k ≤ G (g + a))
    (hgs : aux_sym_7356 = d + a + e + k + g) (hbs : bs = G g + g + a + e + 2) (hB : B = d * (G g * g))
    (h_step_4176 : aux_sym_6175 = G aux_sym_7356 + g + 2 + bs + 2 * B + a * g + e * B)
    (hN : N ≤ d + (g + 3) + (g + 2) + 2 + 1 + aux_sym_6175) : G N * bs ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, aux_sym_5024, -⟩ := aux_lem_6251 G hG
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g :=
    fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x + y ≤ G^[i + 1] g :=
    fun hx hy => (aux_sym_5024 _ _ _ _ hx hy).1
  have mul : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x * y ≤ G^[i + 1] g :=
    fun hx hy => (aux_sym_5024 _ _ _ _ hx hy).2.1
  have app : ∀ {x i : ℕ}, x ≤ G^[i] g → G x ≤ G^[i + 1] g :=
    fun hx => (aux_sym_5024 _ _ _ _ hx hx).2.2.2.2.2
  have h0 : g ≤ G^[0] g := le_rfl
  have aux_sym_6653 : d ≤ G^[0] g := hd
  have one : 1 ≤ G^[0] g := hg
  have two : 2 ≤ G^[1] g := add one one
  have h_step_2695 : G g ≤ G^[1] g := app h0
  have hdt : d * t ≤ G^[2] g := mul (up aux_sym_6653 zero_le_one) (ht.trans h_step_2695)
  have h_step_36958 : d * t * g + 1 ≤ G^[4] g :=
    add (mul hdt (up h0 (by norm_num))) (up one (by norm_num))
  have h_step_47245 : a ≤ G^[5] g := ha ▸ mul (up h0 (by norm_num)) h_step_36958
  have h7 : G (g + a) ≤ G^[7] g := app (add (up h0 (by norm_num)) h_step_47245)
  have he : e ≤ G^[7] g := ((Nat.le_add_right e k).trans h_step_44514).trans h7
  have hk : k ≤ G^[7] g := ((Nat.le_add_left k e).trans h_step_44514).trans h7
  have hda : d + a ≤ G^[8] g := add (up aux_sym_6653 (by norm_num)) (up h_step_47245 (by norm_num))
  have h_step_3553 : d + a + e ≤ G^[9] g := add hda (up he (by norm_num))
  have h_step_56026 : d + a + e + k ≤ G^[10] g := add h_step_3553 (up hk (by norm_num))
  have hgs' : G aux_sym_7356 ≤ G^[12] g := hgs ▸ app (add h_step_56026 (up h0 (by norm_num)))
  have h_step_12486 : G g + g + a ≤ G^[6] g :=
    add (up (add h_step_2695 (up h0 (by norm_num))) (by norm_num)) (up h_step_47245 (by norm_num))
  have h_step_26888 : bs ≤ G^[9] g :=
    hbs ▸ add (add (up h_step_12486 (by norm_num)) (up he (by norm_num))) (up two (by norm_num))
  have hB' : B ≤ G^[3] g := hB ▸ mul (up aux_sym_6653 (by norm_num)) (mul h_step_2695 (up h0 (by norm_num)))
  have h_step_38335 : G aux_sym_7356 + g ≤ G^[13] g := add hgs' (up h0 (by norm_num))
  have h_step_22164 : G aux_sym_7356 + g + 2 ≤ G^[14] g := add (up h_step_38335 le_rfl) (up two (by norm_num))
  have h_step_32198 : G aux_sym_7356 + g + 2 + bs ≤ G^[15] g := add h_step_22164 (up h_step_26888 (by norm_num))
  have h_step_30070 : G aux_sym_7356 + g + 2 + bs + 2 * B ≤ G^[16] g :=
    add h_step_32198 (up (mul (up two (by norm_num)) hB') (by norm_num))
  have h_step_35991 : G aux_sym_7356 + g + 2 + bs + 2 * B + a * g ≤ G^[17] g :=
    add h_step_30070 (up (mul h_step_47245 (up h0 (by norm_num))) (by norm_num))
  have h_step_22200 : aux_sym_6175 ≤ G^[18] g := h_step_4176 ▸ add h_step_35991 (up (mul he (up hB' (by norm_num))) (by norm_num))
  have three : 3 ≤ G^[2] g := add two (up one (by norm_num))
  have aux_sym_1186 : g + 3 ≤ G^[3] g := add (up h0 (by norm_num)) three
  have aux_sym_6544 : g + 2 ≤ G^[2] g := add (up h0 (by norm_num)) two
  have aux_sym_9071 : d + (g + 3) ≤ G^[4] g := add (up aux_sym_6653 (by norm_num)) aux_sym_1186
  have aux_sym_9878 : d + (g + 3) + (g + 2) ≤ G^[5] g := add aux_sym_9071 (up aux_sym_6544 (by norm_num))
  have aux_sym_6223 : d + (g + 3) + (g + 2) + 2 ≤ G^[6] g := add aux_sym_9878 (up two (by norm_num))
  have aux_sym_9923 : d + (g + 3) + (g + 2) + 2 + 1 ≤ G^[7] g := add aux_sym_6223 (up one (by norm_num))
  have hN' : N ≤ G^[19] g := hN.trans (add (up aux_sym_9923 (by norm_num)) h_step_22200)
  exact (mul (app hN') (up h_step_26888 (by norm_num))).trans (hmono _ _ _ _ (by norm_num) le_rfl)

theorem aux_le_lem_3933 {a d t g e aux_sym_6175 : ℕ} {J γ aux_sym_2152 aux_sym_3872 : ℝ} (ha : a = g * (d * t * g + 1))
    (hg : 0 < g) (h_step_4176 : 1 ≤ aux_sym_6175) (aux_sym_5952 : 0 < J) (hx : (d * γ + 1 / g) * J ≤ aux_sym_2152) :
    (d * (a * γ + t * g + e * (aux_sym_3872 / J)) + 1 / aux_sym_6175) * J ≤ a * aux_sym_2152 + e * (d * aux_sym_3872) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h_step_22200 : (1 : ℝ) ≤ aux_sym_6175 := by exact_mod_cast h_step_4176
  have h_step_30175 : (a : ℝ) * (1 / g) = d * t * g + 1 := by
    rw [ha]
    push_cast
    field_simp
  have h_step_53199 : (d : ℝ) * (e * (aux_sym_3872 / J)) * J = e * (d * aux_sym_3872) := by
    field_simp
  have hW : 1 / (aux_sym_6175 : ℝ) * J ≤ J := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hax := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) a)
  nlinarith

theorem aux_le_lem_2402 {aux_sym_7279 bs G' ρ J aux_sym_7133 : ℝ} (hρ : 1 ≤ aux_sym_7279 * ρ) (h_step_27925 : 1 ≤ aux_sym_7279) (hbs : 1 ≤ bs)
    (h : aux_sym_7279 * bs ≤ G') (h_step_54600 : 1 ≤ aux_sym_7133) (aux_sym_5952 : G' * aux_sym_7133 ≤ J) :
    0 < ρ ∧ 1 ≤ J ∧ aux_sym_7133 ≤ ρ * J ∧ bs ≤ ρ * J := by
  have h_step_22640 : 0 < ρ := by
    by_contra hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans h_step_27925) (not_lt.mp hn)]
  have h_step_12628 : aux_sym_7279 ≤ G' := (le_mul_of_one_le_right (zero_le_one.trans h_step_27925) hbs).trans h
  have hG' : 1 ≤ G' := h_step_27925.trans h_step_12628
  refine ⟨h_step_22640, (one_le_mul_of_one_le_of_one_le hG' h_step_54600).trans aux_sym_5952, ?_, ?_⟩
  · calc aux_sym_7133 ≤ aux_sym_7133 * (aux_sym_7279 * ρ) := le_mul_of_one_le_right (zero_le_one.trans h_step_54600) hρ
      _ = aux_sym_7279 * aux_sym_7133 * ρ := by ring
      _ ≤ G' * aux_sym_7133 * ρ := by gcongr
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _
  · calc bs ≤ bs * (aux_sym_7279 * ρ) := le_mul_of_one_le_right (zero_le_one.trans hbs) hρ
      _ = aux_sym_7279 * bs * ρ := by ring
      _ ≤ G' * ρ := by gcongr
      _ ≤ G' * aux_sym_7133 * ρ := by gcongr; exact le_mul_of_one_le_right (zero_le_one.trans hG') h_step_54600
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _

end aux_sym_5167.aux_sym_3096.aux_sym_7037.AuxNs3495

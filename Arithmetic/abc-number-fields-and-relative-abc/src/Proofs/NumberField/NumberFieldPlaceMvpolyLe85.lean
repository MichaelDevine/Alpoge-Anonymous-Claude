import Proofs.NumberField.NumberFieldPlaceMvpoly145

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open NumberField Module
open aux_sym_5167.E.AuxNs5223 (aux_sym_1369 auxDef_12700 auxDef_6706)

namespace AuxNs5761

theorem log_le_lem_42 (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem log_le_lem_109 (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have h_step_54353 : 0 < X := by nlinarith
  have h1 := log_le_lem_42 X (2 * a) h_step_54353 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem log_le_of_prime_lem_3 (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have h_step_54353 : 0 < X := by nlinarith
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log aux_sym_2439 hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := log_le_lem_109 a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem finrank_log_le_of_number_field_lem_12 (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ numberFieldFinrankLogDef_102 F) :
    Real.log (3 + aux_sym_91 F) ≤ 4 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + aux_sym_91 F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) := by
    unfold aux_sym_91
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have aux_sym_5417 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + aux_sym_91 F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) :=
        Real.log_le_log (by unfold aux_sym_91; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by linarith

end AuxNs5761

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (aux_sym_6686 auxDef_6706 auxDef_12700 aux_sym_10288 auxDef_709 aux_sym_6111)

private theorem aux_lt_lem_387 {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < aux_sym_6686 n k := by
  unfold aux_sym_6686
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem aux_eq_lem_8553 {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    auxDef_709 n k * (auxDef_12700 k * J) = (1 / (aux_sym_6686 n k : ℝ) + auxDef_6706 k) * J := by
  have hs : (auxDef_12700 k : ℝ) ≠ 0 := by
    unfold auxDef_12700
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold auxDef_709
  field_simp

private theorem log_le_lem_534 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (aux_sym_6686 n k : ℝ) ≤ aux_sym_6111 n k q J * Real.log q := by
  have hr := aux_lt_lem_387 (n := n) hk
  have h := Nat.le_ceil (J / ((aux_sym_6686 n k : ℝ) * Real.log q))
  unfold aux_sym_6111
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem log_le_lem_520 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (aux_sym_5952 : 0 < J)
    (hq : Real.log q ≤ auxDef_6706 k * J) : aux_sym_6111 n k q J * Real.log q ≤ (1 / (aux_sym_6686 n k : ℝ) + auxDef_6706 k) * J := by
  have hr := aux_lt_lem_387 (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg aux_sym_5952.le (mul_pos hr hL).le)
  unfold aux_sym_6111
  have e : J / ((aux_sym_6686 n k : ℝ) * Real.log q) * Real.log q = 1 / (aux_sym_6686 n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem aux_lem_30658 {F : Type} [Field F] [NumberField F] : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [aux_sym_2211, h]

theorem aux_lem_24061 : numberFieldPrimeLogDef_3 := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c aux_sym_5952 hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := aux_lt_lem_387 (n := n) hk
  have aux_sym_10764 := log_le_lem_520 (n := n) hk hL aux_sym_5952 hq
  have aux_sym_8976 := log_le_lem_534 (n := n) hk hL J
  have aux_sym_9897 : (0 : ℝ) ≤ auxDef_12700 k * J := by positivity
  have hT := aux_eq_lem_8553 (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (aux_sym_6111 n k q J * aux_sym_10288 n k τ l : ℕ) * Real.log q ≤ (aux_sym_10288 n k τ l * auxDef_709 n k) * (auxDef_12700 k * J)
    push_cast
    rw [mul_assoc (aux_sym_10288 n k τ l : ℝ) (auxDef_709 n k), hT]
    have : (0 : ℝ) ≤ aux_sym_10288 n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (aux_sym_2211 (z l) - ((aux_sym_6111 n k q J * aux_sym_10288 n k τ l : ℕ) : ℝ) * Real.log q) ≤ auxDef_12700 k * J
    have h_step_29808 : (aux_sym_6686 n k : ℝ) * τ l ≤ aux_sym_10288 n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ aux_sym_10288 n k τ l * (J / (aux_sym_6686 n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (aux_sym_10288 n k τ l : ℝ) * (J / (aux_sym_6686 n k : ℝ)) ≤ aux_sym_10288 n k τ l * (aux_sym_6111 n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left aux_sym_8976 (Nat.cast_nonneg _)
    have hneg : aux_sym_2211 (z l) - ((aux_sym_6111 n k q J * aux_sym_10288 n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (aux_sym_2211 (z l) - ((aux_sym_6111 n k q J * aux_sym_10288 n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (aux_sym_6111 n k q J : ℝ) * Real.log q ≤ auxDef_709 n k * (auxDef_12700 k * J)
    rw [hT]
    exact aux_sym_10764
  · show (Q' : ℝ) * (aux_sym_2211 (1 : 𝓞 F) - (aux_sym_6111 n k q J : ℝ) * Real.log q) ≤ auxDef_12700 k * J
    rw [aux_lem_30658]
    have : 0 ≤ (aux_sym_6111 n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (aux_sym_6111 n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (aux_sym_1981 auxDef_6706 aux_sym_10288 auxDef_12700 auxDef_709 aux_decl_585 aux_sym_6111 aux_sym_6686 aux_sym_1547)

private lemma le_of_number_field_prime_lem (hH : numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ aux_sym_10904 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (aux_sym_10904 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold aux_sym_10904
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma log_eq_of_number_field_lem_2 (hH : numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : 1 ≤ q) (i : ℕ) :
    aux_sym_2211 ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [aux_sym_2211, hh, max_eq_right h1, Real.log_pow]

private lemma mvpoly_eq_lem_175 {ι : Type} (w : ι → ℕ) (l : ι) : aux_sym_1547 w (X l : MvPolynomial ι ℤ) = w l := by
  simp [aux_sym_1547, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem aux_lem_24082 : numberFieldPrimeLogDef_6 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c aux_sym_5952 hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < auxDef_12700 k := by simp only [auxDef_12700]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := le_of_number_field_prime_lem hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have h_step_52878 : aux_sym_2211 (z (u j)) = Real.log (house (z (u j) : F)) := by rw [aux_sym_2211, max_eq_right h1]
  have h_step_13994 : (aux_sym_10904 q (z (u j)) : ℝ) * Real.log q ≤ aux_sym_2211 (z (u j)) := by
    rw [h_step_52878, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : aux_sym_2211 (z (u j)) - aux_sym_10904 q (z (u j)) * Real.log q < Real.log q := by
    rw [h_step_52878]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨h_step_8231, h_step_31128, h_step_38468⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [auxDef_12334, auxDef_10361, aux_decl_585, auxDef_10073, aux_sym_1981, mvpolyDef_244, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (auxDef_12700 k : ℝ)) * (auxDef_12700 k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (aux_sym_2211 (z (u j)) - aux_sym_10904 q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ auxDef_12700 k * J := hQ
  · simp only [auxDef_12334, auxDef_10361, aux_decl_585, auxDef_10073, aux_sym_1981, mvpolyDef_244, Matrix.cons_val_one,
        Matrix.cons_val_zero, mvpoly_eq_lem_175]
    have hR : (0 : ℝ) < aux_sym_6686 n k := by simp only [aux_sym_6686]; push_cast; positivity
    have h_step_3395 : J / (aux_sym_6686 n k * Real.log q) ≤ aux_sym_6111 n k q J := Nat.le_ceil _
    have h_step_35447 : (aux_sym_6111 n k q J : ℝ) < J / (aux_sym_6686 n k * Real.log q) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
    have h_step_29808 : (aux_sym_6686 n k : ℝ) * τ (u j) ≤ aux_sym_10288 n k τ (u j) := Nat.le_ceil _
    have aux_sym_2075 : J / (aux_sym_6686 n k * Real.log q) * Real.log q = J / aux_sym_6686 n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (aux_sym_10288 n k τ (u j) : ℝ) * auxDef_709 n k * (auxDef_12700 k * J) =
          aux_sym_10288 n k τ (u j) * (J / aux_sym_6686 n k + auxDef_6706 k * J) := by
        unfold auxDef_709; field_simp
      have hb : (aux_sym_6111 n k q J : ℝ) * Real.log q ≤ J / aux_sym_6686 n k + auxDef_6706 k * J := by
        have := mul_lt_mul_of_pos_right h_step_35447 hlq
        rw [add_mul, aux_sym_2075, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (aux_sym_6111 n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [log_eq_of_number_field_lem_2 hH hq.one_lt.le]
      have h_step_47702 : τ (u j) * J ≤ aux_sym_10288 n k τ (u j) * (aux_sym_6111 n k q J * Real.log q) := by
        have h3 : J / aux_sym_6686 n k ≤ aux_sym_6111 n k q J * Real.log q := by
          rw [← aux_sym_2075]; exact mul_le_mul_of_nonneg_right h_step_3395 hlq.le
        have h4 : τ (u j) * J = (aux_sym_6686 n k * τ (u j)) * (J / aux_sym_6686 n k) := by field_simp
        rw [h4]
        exact mul_le_mul h_step_29808 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (aux_sym_10904 q (z (u j)) : ℝ) * Real.log q - ((aux_sym_6111 n k q J * aux_sym_10288 n k τ (u j) : ℕ) : ℝ) *
          Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((aux_sym_10904 q (z (u j)) : ℝ) * Real.log
            q - ((aux_sym_6111 n k q J * aux_sym_10288 n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ auxDef_12700 k * J := by positivity

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 auxDef_6706 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

private theorem le_of_number_field_lem_30 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_91 F := by
  unfold aux_sym_91; positivity

private theorem le_of_number_field_prime_lem_2 (hH : numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ aux_sym_10904 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (aux_sym_10904 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ aux_sym_10904 q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (aux_sym_10904 q x + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem log_le_lem_213 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ}
    (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : aux_sym_2211 y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [aux_sym_5167.aux_sym_349.aux_sym_2211]
  linarith

private theorem aux_le_lem_10386 {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem aux_lem_4401 : numberFieldPlaceRingHomDef_5 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c aux_sym_5952 hq h_step_5396 _ h_step_37700 hz h_step_43223 h_step_1963 j a ha
  set x := z (u j)
  set i := aux_sym_10904 q x
  have hx : x ≠ 0 := (h_step_43223 j).1
  have hk : (0 : ℝ) < auxDef_12700 k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold auxDef_12700; push_cast; positivity
  have h_step_7959 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := le_of_number_field_lem_30 F
  have hB : (1 : ℝ) ≤ 3 + aux_sym_91 F := by linarith
  obtain ⟨h_step_42409, h_step_44443⟩ := le_of_number_field_prime_lem_2 hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (auxDef_12334 (s := s) n k q J τ z u (aux_sym_1981 j () 2) : ℝ) = i + 1 := by
      show ((aux_sym_10904 q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_step_13495 : auxDef_10361 (s := s) n k τ u (aux_sym_1981 j () 2) * (auxDef_12700 k * J) = (1 / 4 + auxDef_6706 k) * J := by
      show (1 / 4 + auxDef_6706 k) / (auxDef_12700 k : ℝ) * (auxDef_12700 k * J) = _
      field_simp
    rw [hden, h_step_13495]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ aux_sym_2211 x := by
        rw [← Real.log_pow]
        simp only [aux_sym_5167.aux_sym_349.aux_sym_2211]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (h_step_42409.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ aux_sym_5952.le
      nlinarith
    · refine aux_le_lem_10386 ?_ h_step_37700
      have hnum : auxDef_10073 (s := s) n k q J z u c (aux_sym_1981 j () 2) =
          (q : 𝓞 F) ^ (aux_sym_6111 n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_le_lem_213 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (aux_sym_6111 n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (aux_sym_6111 n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ aux_sym_91 F * w (x : F) :=
            h_step_1963 j w
        _ ≤ aux_sym_91 F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ aux_sym_91 F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left h_step_44443.le hr0
        _ ≤ (3 + aux_sym_91 F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (auxDef_12334 (s := s) n k q J τ z u (aux_sym_1981 j () 3) : ℝ) = aux_sym_6111 n k q J + 1 := by
      show ((aux_sym_6111 n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_step_13495 : auxDef_10361 (s := s) n k τ u (aux_sym_1981 j () 3) * (auxDef_12700 k * J) =
        (1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) * J := by
      show (1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) / (auxDef_12700 k : ℝ) * (auxDef_12700 k * J) = _
      field_simp
    rw [hden, h_step_13495]
    constructor
    · have hr : (0 : ℝ) < aux_sym_6686 n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold aux_sym_6686; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg aux_sym_5952.le (mul_pos hr h_step_7959).le)
      have h1 : (aux_sym_6111 n k q J : ℝ) * Real.log q < J / aux_sym_6686 n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc h_step_7959
        have h3 : J / ((aux_sym_6686 n k : ℝ) * Real.log q) * Real.log q = J / aux_sym_6686 n k := by
          field_simp
        unfold aux_sym_6111; nlinarith
      have h4 : J / (aux_sym_6686 n k : ℝ) = 1 / aux_sym_6686 n k * J := by ring
      nlinarith
    · refine aux_le_lem_10386 ?_ h_step_37700
      have hnum : auxDef_10073 (s := s) n k q J z u c (aux_sym_1981 j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((aux_sym_6111 n k q J : ℝ) + 1) = ((aux_sym_6111 n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_le_lem_213 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (h_step_43223 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (aux_sym_6111 n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤
          aux_sym_91 F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact h_step_1963 j w
      have aux_sym_8526 : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (aux_sym_6111 n k q J + i + 1) - e
              ((((q : 𝓞 F) ^ (aux_sym_6111 n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have aux_sym_8200 : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (aux_sym_6111 n k q J + 1) * (3 * ‖e (x : F)‖) + aux_sym_91 F * ‖e (x : F)‖ := by
        rw [← norm_mul, aux_sym_8526]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (aux_sym_6111 n k q J + i + 1) =
            (q : ℝ) ^ (aux_sym_6111 n k q J + 1) * (q : ℝ) ^ i := by ring
        have aux_sym_2439 : (0 : ℝ) ≤ (q : ℝ) ^ (aux_sym_6111 n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (h_step_42409.trans hbx) aux_sym_2439
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (aux_sym_6111 n k q J + 1) * 3 + aux_sym_91 F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
            ((q : ℝ) ^ (aux_sym_6111 n k q J + 1) * 3 + aux_sym_91 F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have aux_sym_1386 : (1 : ℝ) ≤ (q : ℝ) ^ (aux_sym_6111 n k q J + 1) :=
          one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

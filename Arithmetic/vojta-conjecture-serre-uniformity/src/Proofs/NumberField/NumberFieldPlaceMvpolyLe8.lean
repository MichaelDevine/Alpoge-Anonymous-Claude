import Proofs.NumberField.NumberFieldPlaceMvpoly8

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (aux_sym_1981 auxDef_6706 aux_sym_10288 auxDef_12700 auxDef_709 aux_decl_585 aux_sym_6111 aux_sym_6686 aux_sym_1547)

private lemma le_of_number_field_prime_lem (hH : numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ aux_sym_10904 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (aux_sym_10904 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold aux_sym_10904
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma log_eq_of_number_field_lem_2 (hH : numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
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
  · simp only [auxDef_12334, auxDef_10361, aux_decl_585, auxDef_10073, aux_sym_1981, mvpolyDef_244, Matrix.cons_val_one, Matrix.cons_val_zero, mvpoly_eq_lem_175]
    have hR : (0 : ℝ) < aux_sym_6686 n k := by simp only [aux_sym_6686]; push_cast; positivity
    have h_step_3395 : J / (aux_sym_6686 n k * Real.log q) ≤ aux_sym_6111 n k q J := Nat.le_ceil _
    have h_step_35447 : (aux_sym_6111 n k q J : ℝ) < J / (aux_sym_6686 n k * Real.log q) + 1 := Nat.ceil_lt_add_one (by positivity)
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
      have hneg : (aux_sym_10904 q (z (u j)) : ℝ) * Real.log q - ((aux_sym_6111 n k q J * aux_sym_10288 n k τ (u j) : ℕ) : ℝ) * Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((aux_sym_10904 q (z (u j)) : ℝ) * Real.log q - ((aux_sym_6111 n k q J * aux_sym_10288 n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ auxDef_12700 k * J := by positivity

end aux_sym_5167.aux_sym_10058.AuxNs5223

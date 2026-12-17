import Proofs.WittVector.WittNumberFieldPlace23

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open Fintype (card)

private theorem aux_lem_23 {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have aux_sym_9068 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have aux_sym_7858 : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [aux_sym_7858]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have aux_sym_755 : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [aux_sym_755, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem aux_le_lem_2231 {G G' : ℕ → ℕ} {k y : ℕ} (hE : (2 * y + 3) * G y + 1 ≤ G' y)
    (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (aux_lem_23 hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans (h2.trans (Nat.pow_le_pow_right (by omega) hE))

private theorem aux_le_lem_8702 {G G' : ℕ → ℕ} {y : ℕ} (hE : (2 * y + 3) * G y + 1 ≤ G' y) :
    G y ≤ G' y := by
  nlinarith

private theorem aux_eq_zero_lem_1488 (F : Type) [Field F] [NumberField F] : aux_sym_4393 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_4393, aux_sym_5167.aux_sym_17]

private theorem aux_lem_16810 (h_step_53332 : numberFieldDef_42) {G G' : ℕ → ℕ}
    (hG : ∀ y, (2 * y + 3) * G y + 1 ≤ G' y) (h_step_31614 : AuxNs108.numberFieldCardDef_5 G) :
    AuxNs108.numberFieldMvpolyRingHomDef_5 G' := by
  intro ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with h_step_54288
  set b := y + k with h_step_42297
  set c := 4 * k with h_step_12036
  have hc : 0 < c := by omega
  have aux_sym_8713 : k ≤ b := by omega
  have h_step_54400 : k ≤ c * b := aux_sym_8713.trans (Nat.le_mul_of_pos_left b hc)
  have h_step_15471 : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := aux_le_lem_2231 (hG y) hk
  set Q : ℕ := (c * b + 2) ^ G y with h_step_15839
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M aux_sym_8119 hz hr hg hM h_step_19980
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, h_step_25479⟩ := h_step_53332 F
  have aux_sym_9303 : 1 ≤ numberFieldFinrankLogDef_10 (G y) F := (h_step_25479 (G y)).1
  have hmono : numberFieldFinrankLogDef_10 (G y) F ≤ numberFieldFinrankLogDef_10 (G' y) F :=
    (h_step_25479 (G y)).2.2 _ (aux_le_lem_8702 (hG y))
  have h_step_25441 := scale _ aux_sym_8119
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have h_step_35628 : 0 < J := by linarith
  have aux_sym_6640 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [h_step_12036]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_step_16957 : J ≤ c * J := by nlinarith
  have h_step_2843 : (k : ℝ) ≤ b := by exact_mod_cast aux_sym_8713
  have h_step_11496 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have h_step_16030 : ((c * b + 2 : ℕ) : ℝ) ^ G y * numberFieldFinrankLogDef_10 (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [h_step_15839]; push_cast; ring
    rw [e]
    nlinarith
  have hC := h_step_31614 F ι κ n s y (c * b) (c * J) le_rfl h_step_15471 hn (by exact_mod_cast h_step_16030)
  obtain ⟨p, hp, σ, h_step_41104, hkp, h_step_30039⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_step_54400, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ aux_sym_2211 ((r i).coeff a) := aux_sym_5167.aux_sym_349.aux_le_lem_8466 _
      have h2 : (Q : ℝ) * aux_sym_2211 ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans h_step_16957)
    (fun j hj => by
      obtain ⟨hg1, h_step_29846, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_step_54400, fun h0 => ?_, div_nonneg h_step_29846 hcpos.le, ?_⟩
      · rw [h0, aux_eq_zero_lem_1488, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (aux_sym_4393 (z (u j)) / (c * J)) =
            (g j * (aux_sym_4393 (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [h_step_11496]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h_step_2843 hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_step_11496]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) h_step_16957 h_step_35628.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_step_41104, lt_of_le_of_lt h_step_54400 hkp, fun P hP =>
    h_step_30039 P (aux_sym_5167.aux_sym_10678.Core.le_of_prime_lem_60 p _ n h_step_54400 hcpos _ _ γ _ s hP)⟩

private theorem aux_le_lem_4661 (aux_sym_8186 : auxDef_8382) (y : ℕ) :
    (2 * y + 3) * aux_sym_217 0 1 y + 1 ≤ (y + 2) ^ (6 * 10 ^ 18) := by
  have h1 : aux_sym_217 0 1 y ≤ (0 + y + 2) ^ (0 + 11) ^ (2 * 9) := by
    unfold aux_sym_217
    rw [pow_one]
    exact (aux_sym_8186 0).2.1 9 y
  rw [zero_add, zero_add] at h1
  set E : ℕ := 11 ^ (2 * 9) with hE
  have aux_sym_2947 : E + 2 ≤ 6 * 10 ^ 18 := by rw [hE]; norm_num
  set X : ℕ := (y + 2) ^ E with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hsq : (y + 2) ^ (E + 2) = (y + 2) ^ 2 * X := by rw [pow_add, mul_comm]
  calc (2 * y + 3) * aux_sym_217 0 1 y + 1 ≤ (2 * y + 3) * X + 1 := by gcongr
    _ ≤ (y + 2) ^ 2 * X := by nlinarith [Nat.zero_le (y * y * X)]
    _ = (y + 2) ^ (E + 2) := hsq.symm
    _ ≤ (y + 2) ^ (6 * 10 ^ 18) := Nat.pow_le_pow_right (by omega)  aux_sym_2947

theorem aux_sym_4267 : auxDef_6507 := fun h_step_53332 aux_sym_7066 h_step_31614 =>
  aux_lem_16810 h_step_53332 (aux_le_lem_4661 aux_sym_7066) h_step_31614

end aux_sym_5167.AuxNs1036

import Proofs.NumberField.NumberFieldPlaceMvpoly24

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open Fintype (card)

private theorem aux_le_lem_2123 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem aux_le_lem_8443 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem aux_lem_33159 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := aux_le_lem_2123 hS.1 y
  have aux_sym_8526 : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (aux_le_lem_2123 hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (aux_le_lem_8443 hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le aux_sym_8526 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem aux_le_lem_9241 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') (y : ℕ) : G y ≤ G' y := by
  have h := aux_lem_33159 hS y
  nlinarith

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

private theorem aux_le_lem_2231 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (aux_lem_23 hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (aux_lem_33159 hS y)))

private theorem aux_eq_zero_lem_1488 (F : Type) [Field F] [NumberField F] : aux_sym_4393 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_4393, aux_sym_5167.aux_sym_17]

theorem aux_lem_938 : auxDef_6718 := by
  intro h_step_53332 a G G' hS h_step_31614 ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with h_step_54288
  set b := y + k with h_step_42297
  set c := 4 * k with h_step_12036
  have hc : 0 < c := by omega
  have aux_sym_8713 : k ≤ b := by omega
  have h_step_54400 : k ≤ c * b := aux_sym_8713.trans (Nat.le_mul_of_pos_left b hc)
  have h_step_15471 : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := aux_le_lem_2231 hS hk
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
  have hmono : numberFieldFinrankLogDef_10 (G y) F ≤ numberFieldFinrankLogDef_10 (G' y) F := (h_step_25479 (G y)).2.2 _ (aux_le_lem_9241 hS y)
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
        have e₂ : (g j : ℝ) * (aux_sym_4393 (z (u j)) / (c * J)) = (g j * (aux_sym_4393 (z (u j)) / J)) / c := by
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

end aux_sym_5167.AuxNs108

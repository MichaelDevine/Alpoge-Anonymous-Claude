import Proofs.NumberField.NumberFieldMvpolyFinrank40

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620
open aux_sym_9078 MvPolynomial
variable {g M : ℕ}

theorem AuxNs1367.mono {b b' : ℕ} (h : AuxNs1367 g M b) (hb : b ≤ b') : AuxNs1367 g M b' := fun τ k 𝔫 X h1 h2 h3 h4 h5 =>
  let ⟨τ₁, k₁, a, b, c, d⟩ := h τ k 𝔫 X h1 h2 h3 h4 h5
  ⟨τ₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)), c, fun N₁ e =>
    let ⟨N, aux_sym_5336, aux_sym_5555⟩ := d N₁ e; ⟨N, aux_sym_5336, aux_sym_5555.trans (Nat.pow_le_pow_right (by omega) hb)⟩⟩
theorem AuxNs3778.mono {c C C' : ℝ} (h : AuxNs3778 g c C) (hC : C ≤ C') : AuxNs3778 g c C' := fun 𝔩 τ N h1 h2 h3 =>
  let ⟨v, aux_sym_5336, aux_sym_5555⟩ := h 𝔩 τ N h1 h2 h3; ⟨v, fun a b => (aux_sym_5336 a b).trans (by gcongr), aux_sym_5555⟩

theorem AuxNs203.mono {C C' : ℕ → ℕ → ℕ} {κ κ' : ℕ} (h : AuxNs203 g M C κ) (hC : ∀ δ e, C δ e ≤ C' δ e) (h1 : ∀ δ, 1 ≤ C' δ 1)
    (hκ : κ ≤ κ') : AuxNs203 g M C' κ' := fun Γ hΓ V hV => ⟨(h Γ hΓ V hV).1, fun δ D e K he hK hc => by
  obtain ⟨a, b, c⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, _, k, -⟩ := hK
    exact le_trans Module.finrank_pos k
  have aux_sym_5336 : (C δ e : ℝ) * (D : ℝ) ^ (1 / (e : ℝ)) ≤ C' δ e * (D : ℝ) ^ (1 / (e : ℝ)) := by gcongr; exact hC δ e
  have aux_sym_5555 : ((C δ 1 * D : ℝ)) ^ κ ≤ (C' δ 1 * D : ℝ) ^ κ' :=
    (by gcongr; exact hC δ 1 : _ ≤ (C' δ 1 * D : ℝ) ^ κ).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (h1 δ) hD) hκ)
  refine ⟨a, b.trans aux_sym_5336, fun W hW => ?_⟩
  obtain ⟨d, S, s1, γ, 𝔥, s2, aux_sym_7098⟩ := c W hW
  refine ⟨fun x => ?_, S, s1, γ, 𝔥, s2, fun A hA => Submodule.span_mono ?_ (aux_sym_7098 A hA)⟩
  · obtain ⟨e', P, p1, p2⟩ := d x
    exact ⟨e', P, p1.trans aux_sym_5336, p2⟩
  · rintro B ⟨aux_sym_8407, Z, aux_sym_6691, aux_sym_5404⟩
    exact ⟨aux_sym_8407, Z, aux_sym_6691, fun i j => (aux_sym_5404 i j).trans aux_sym_5555⟩⟩

theorem aux_le_lem_1476 (k x : ℕ) : aux_sym_8248 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, aux_eq_lem_13993, pow_add]
    have h1 : 2 ^ aux_sym_8248 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ aux_sym_8248 k x = z at h1 ⊢
    omega
theorem aux_le_lem_7764 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, aux_eq_lem_13095]
    refine (aux_le_lem_1476 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem aux_sym_9560 (n : ℕ) {x b₁ b₂ δ e : ℕ} (aux_sym_3409 : aux_sym_6058 x) (x1 : b₁ ≤ x) (aux_sym_9368 : b₂ ≤ x) (aux_sym_9616 : δ ≤ x) (aux_sym_647 : e ≤ x) :
    (aux_sym_8248 3 b₁ * (aux_sym_8248 (n + 27) (δ + 1 + 16 * b₁ * e + b₂) + 1)) ^ 8 ≤ aux_sym_8248 (n + 40) x := by
  have aux_sym_2778 : aux_sym_8248 3 b₁ ≤ aux_sym_8248 (n + 31) x := (aux_lem_19385 3 x1).trans (aux_le_lem_2757 (by omega) x)
  have y2 : aux_sym_8248 (n + 27) (δ + 1 + 16 * b₁ * e + b₂) ≤ aux_sym_8248 (n + 31) x := by
    have : Le 4 x (δ + 1 + 16 * b₁ * e + b₂) :=
      Le.add (Le.add (Le.add (Le.aux_decl_256 aux_sym_9616) Le.aux_sym_373) (Le.mul (Le.mul Le.aux_sym_373 (Le.aux_decl_256 x1)) (Le.aux_decl_256 aux_sym_647))) (Le.aux_decl_256 aux_sym_9368)
    rw [show n + 31 = n + 27 + 4 from rfl, ← aux_eq_lem_8616 (n + 27) 4]
    exact aux_lem_19385 _ (this aux_sym_3409)
  have h_step_41716 := aux_sym_3409.aux_sym_8248 (n + 31)
  rw [show n + 40 = 9 + (n + 31) by ring, ← aux_eq_lem_8616 9]
  generalize aux_sym_8248 (n + 31) x = y at *
  generalize aux_sym_8248 3 b₁ = z at *
  generalize aux_sym_8248 (n + 27) _ = w at *
  have : Le 9 y ((z * (w + 1)) ^ 8) := Le.pow (Le.mul (Le.aux_decl_256 aux_sym_2778) (Le.add (Le.aux_decl_256 y2) Le.aux_sym_373)) Le.aux_sym_373
  exact this h_step_41716

theorem top (hq : ∀ g M, 0 < M → ∀ T, T ∈ aux_sym_1465 g M ↔ aux_sym_6091.finsetCardDef_52 T) : auxDef_6280 := by
  intro good frame aux_sym_1650 aux_sym_1062 aux_sym_6077 aux_sym_4293 aux_sym_6827 eqn ht aux_sym_822 g M hM hd
  have aux_sym_1573 := good g M hM hd
  generalize hb : E 20 M = b at aux_sym_1573
  have aux_sym_8675 := aux_sym_1573.aux_sym_7269
  obtain ⟨e1, e2⟩ := aux_sym_6827 g M b aux_sym_1573
  have lv : aux_sym_6091.AuxNs34 g M := ⟨dvd_trans ⟨4, rfl⟩ aux_sym_1573.dvd, ⟨_, aux_sym_1573.aux_sym_5190, hq g M hM⟩, aux_sym_1573.aux_sym_7594, _, e1⟩
  have h := ht g M _ lv ⟨aux_sym_1573.mono (aux_le_lem_6896 30 b), e1, (eqn g M b aux_sym_1573 lv).mono (up le_rfl)⟩
  rw [aux_eq_lem_9873] at h
  have c := aux_sym_822 g M _ (aux_sym_8675.E _) (aux_sym_8093 _ aux_sym_1573.aux_sym_1786) hM (aux_sym_8093 _ aux_sym_1573.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [aux_eq_lem_9873] at c
  have lo := aux_sym_1573.low.trans aux_sym_1573.le.1
  have t := aux_sym_6077 g M _ (aux_sym_8093 _ lo) (aux_sym_1062 g M b aux_sym_1573)
  rw [aux_eq_lem_9873] at t
  have aux_sym_5381 : (0 : ℝ) < N.aux_sym_27 g := by exact_mod_cast N.aux_lt_lem_743 g
  have f := frame g M _ N.matrixDef_295 _ _ _ aux_sym_1573.aux_sym_5190 aux_sym_1573.aux_sym_7594 aux_sym_1573.as (le_trans (by norm_num) (aux_sym_8675.E _)) (aux_sym_8093 _ aux_sym_1573.le.1) (aux_sym_8093 _ aux_sym_1573.le.2)
    (one_div_pos.2 aux_sym_5381) aux_sym_1573.red.1 aux_sym_1573.red.2.1 ((aux_sym_1650 g _ b aux_sym_8675 aux_sym_1573.aux_sym_1786 (one_div_pos.2 aux_sym_5381)
      (by rw [one_div, inv_inv]; exact_mod_cast aux_sym_1573.red.2.2)).mono (aux_le_lem_10282 le_rfl)) c (aux_sym_4293 g M _ hM (aux_sym_8093 _ lo) t)
  have k : E 74 b ≤ aux_sym_10288 M := by
    rw [← hb, aux_eq_lem_9873]
    exact (aux_le_lem_7764 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine f.mono (fun δ e => ?_) (fun δ => Nat.two_pow_pos _)
    (le_trans (aux_sym_302 aux_sym_8675 (Le.mul Le.aux_sym_373 (Le.aux_decl_256 le_rfl))) k)
  unfold aux_sym_1797
  generalize aux_sym_10288 M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + e + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have aux_sym_9368 : E (1 + 2) b ≤ δ + e + κ := (up le_rfl).trans x1
  have aux_sym_9616 : δ ≤ δ + e + κ := by omega
  have aux_sym_647 : e ≤ δ + e + κ := by omega
  have aux_sym_3409 : aux_sym_6058 (δ + e + κ) := (aux_sym_8675.E _).mono x1
  exact aux_sym_9560 _ aux_sym_3409 x1 aux_sym_9368 aux_sym_9616 aux_sym_647

end aux_sym_3620

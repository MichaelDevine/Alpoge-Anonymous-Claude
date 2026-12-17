import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open NumberField Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416
open aux_sym_4157 (aux_sym_8097)

namespace AuxNs5665

private theorem aux_lem_7501 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem aux_lem_26399 {e e' : ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℝ → ℝ} (h : numberFieldFinrankNormDef_4 e err)
    (he : ∀ g d, e g d ≤ e' g d) (h_step_1806 : ∀ g d L, 1 ≤ d → 0 ≤ L → err g d L ≤ err' g d L) :
    numberFieldFinrankNormDef_4 e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (aux_lem_7501 (he _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (h_step_1806 _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem aux_lem_23499 {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : AuxNs4761 e err)
    (he : ∀ g j d, e g j d ≤ e' g j d) (h_step_1806 : ∀ g j d L, 1 ≤ d → 0 ≤ L → err g j d L ≤ err' g j d L) :
    AuxNs4761 e' err' := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (aux_lem_7501 (he _ _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (h_step_1806 _ _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem aux_le_lem_1316 (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le

private theorem aux_le_lem_9077 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2 ^ x + 2 ^ y ≤ 2 ^ (x + y) := by
  have h1 : 2 ≤ 2 ^ x := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx
  have h2 : 2 ≤ 2 ^ y := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hy
  rw [pow_add]
  nlinarith

private theorem aux_le_lem_8039 : ∀ (h x : ℕ), x ≤ aux_sym_8097 h x
  | 0, _ => le_rfl
  | h + 1, x => (aux_le_lem_8039 h x).trans (aux_le_lem_1316 _)

private theorem aux_lem_28060 : ∀ (h : ℕ) {x y : ℕ}, x ≤ y → aux_sym_8097 h x ≤ aux_sym_8097 h y
  | 0, _, _, hxy => hxy
  | h + 1, _, _, hxy => Nat.pow_le_pow_right (by norm_num) (aux_lem_28060 h hxy)

private theorem aux_le_lem_8774 :
    ∀ (h : ℕ) {x y : ℕ}, 1 ≤ x → 1 ≤ y → aux_sym_8097 h x + aux_sym_8097 h y ≤ aux_sym_8097 h (x + y)
  | 0, _, _, _, _ => le_rfl
  | h + 1, x, y, hx, hy =>
    (aux_le_lem_9077 (hx.trans (aux_le_lem_8039 h x)) (hy.trans (aux_le_lem_8039 h y))).trans
      (Nat.pow_le_pow_right (by norm_num) (aux_le_lem_8774 h hx hy))

private theorem aux_le_lem_3596 (h : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    aux_sym_8097 (h + 1) x * aux_sym_8097 (h + 1) y ≤ aux_sym_8097 (h + 1) (x + y) := by
  change 2 ^ aux_sym_8097 h x * 2 ^ aux_sym_8097 h y ≤ 2 ^ aux_sym_8097 h (x + y)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (aux_le_lem_8774 h hx hy)

private theorem aux_eq_lem_9961 (h x : ℕ) : aux_sym_8097 (h + 1) x = aux_sym_8097 h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (2 ^ ·) ih

private theorem aux_eq_lem_2995 (x : ℕ) : aux_sym_8097 5 x = aux_sym_8097 4 (2 ^ x) := aux_eq_lem_9961 4 x

private theorem aux_le_lem_9288 (g k : ℕ) : 1 ≤ aux_sym_4185 g k := by
  have : 0 < aux_sym_4185 g k := by unfold aux_sym_4185; positivity
  omega

private theorem aux_le_lem_10198 {g b : ℕ} (h : g ≤ b) :
    10 ^ 4 * (b + 1) ^ 3 + aux_sym_4185 g 5 + aux_sym_4185 g 4 + 2 * b + 160 ≤ 2 * 10 ^ 15 * (b + 1) ^ 5 := by
  unfold aux_sym_4185
  have hq : 1000 * (g + 1) ≤ 1000 * (b + 1) := by omega
  have hb : b ≤ b + 1 := by omega
  have hp : 1 ≤ b + 1 := by omega
  generalize b + 1 = p at hq hb hp ⊢
  have h5 : (1000 * (g + 1)) ^ 5 ≤ 1000 ^ 5 * p ^ 5 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 5
  have h4 : (1000 * (g + 1)) ^ 4 ≤ 1000 ^ 4 * p ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 4
  have h_step_13364 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have h_step_18467 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have h_step_8262 : p ≤ p ^ 5 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 5 by norm_num)
  nlinarith

private theorem le_of_log_lem_47 {z z' x y j n : ℕ} (hz : 1 ≤ z) (hz' : 1 ≤ z') (he : z + z' = Nat.log 2 (j + 1) * x + y)
    (h : x + y ≤ n) : aux_sym_8097 4 z + aux_sym_8097 4 z' ≤ aux_sym_8097 3 ((j + 2) ^ n) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 2 := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  refine (aux_le_lem_8774 4 hz hz').trans ?_
  rw [he, aux_eq_lem_9961 3]
  refine aux_lem_28060 3 (le_trans ?_ (Nat.pow_le_pow_right (by omega) h))
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left (by omega) _)

private theorem log_le_lem_313 {u c e y j : ℕ} (he : 1 ≤ e) (h : u + (c + 2) + e ≤ y) :
    aux_sym_8097 4 (2 ^ u * (2 ^ c + (Nat.log 2 (j + 1) + 1) + 1)) + aux_sym_8097 4 e ≤ aux_sym_8097 3 ((j + 2) ^ 2 ^ y) := by
  refine le_of_log_lem_47 (x := 2 ^ u) (y := 2 ^ u * (2 ^ c + 2) + e) (Nat.one_le_iff_ne_zero.mpr (by positivity)) he
    (by ring) ?_
  have h1 : 2 ^ u + 2 ^ u * (2 ^ c + 2) ≤ 2 ^ (u + (c + 2)) := by
    have : 0 < 2 ^ c := by positivity
    rw [pow_add, pow_add]
    nlinarith [Nat.zero_le (2 ^ u), Nat.mul_le_mul_left (2 ^ u) this]
  calc _ ≤ 2 ^ (u + (c + 2)) + 2 ^ e := by
        have := aux_le_lem_1316 e
        omega
    _ ≤ 2 ^ (u + (c + 2) + e) := aux_le_lem_9077 (by omega) he
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h

private theorem aux_le_lem_8138 (g j d : ℕ) :
    auxDef_2572 (g + d) (auxDef_6723 g j) + (d + 1) * aux_sym_8097 4 (aux_sym_4185 g 4) ≤ auxDef_7953 (g + d) j := by
  have h4 := aux_le_lem_9288 g 4
  have hm : (d + 1) * aux_sym_8097 4 (aux_sym_4185 g 4) ≤ aux_sym_8097 4 (d + 1 + aux_sym_4185 g 4) :=
    (Nat.mul_le_mul_right _ (aux_le_lem_8039 4 (d + 1))).trans (aux_le_lem_3596 3 (by omega) h4)
  have hs := aux_le_lem_10198 (show g ≤ g + d by omega)
  rw [auxDef_2572, auxDef_6723, auxDef_7953]
  generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hs ⊢
  generalize 2 * 10 ^ 15 * (g + d + 1) ^ 5 = y at hs ⊢
  generalize aux_sym_4185 g 5 = c at hs ⊢
  generalize aux_sym_4185 g 4 = e at hs h4 hm ⊢
  exact (Nat.add_le_add_left hm _).trans (log_le_lem_313 (by omega) (by omega))

private theorem aux_le_lem_8005 {b j : ℕ} (h : j ≤ b) : auxDef_7953 b j ≤ auxDef_5271 b := by
  have hs : j + 2 + 2 * 10 ^ 15 * (b + 1) ^ 5 ≤ 10 ^ 16 * (b + 1) ^ 5 := by
    have : b + 1 ≤ (b + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    generalize (b + 1) ^ 5 = q at this ⊢
    omega
  rw [auxDef_7953, auxDef_5271]
  generalize 2 * 10 ^ 15 * (b + 1) ^ 5 = y at hs ⊢
  generalize 10 ^ 16 * (b + 1) ^ 5 = z at hs ⊢
  rw [aux_eq_lem_2995, aux_eq_lem_9961 3]
  refine aux_lem_28060 3 ((Nat.pow_le_pow_left (aux_le_lem_1316 _) _).trans ?_)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_right _ (aux_le_lem_1316 _)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hs

private theorem aux_le_lem_10611 (g : ℕ) : aux_sym_8097 3 (aux_sym_4185 g 3) ≤ aux_sym_8097 4 (aux_sym_4185 g 4) := by
  have h : aux_sym_4185 g 3 ≤ aux_sym_4185 g 4 := by
    unfold aux_sym_4185
    exact Nat.pow_le_pow_right (by positivity) (by norm_num)
  exact (aux_lem_28060 3 h).trans (aux_le_lem_1316 _)

private theorem aux_le_lem_9896 {A B C E d : ℕ} (hB : B ≤ C) (h : A + (d + 1) * C ≤ E) :
    A + B ≤ E ∧ ∀ L : ℝ, L + A + ((d * C : ℕ) : ℝ) ≤ L + E := by
  rw [add_mul, one_mul] at h
  refine ⟨by omega, fun L => ?_⟩
  have h' : ((A + d * C : ℕ) : ℝ) ≤ (E : ℝ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_add] at h'
  linarith

end AuxNs5665

open AuxNs5665 in
theorem aux_sym_7936 : AuxNs5665 := by
  intro hAD h_step_24382 hBC
  have h : auxDef_2893 :=
    aux_lem_23499 (hAD (fun n β d => auxDef_2572 (n + d) β) (fun n β d L => L + auxDef_2572 (n + d) β) h_step_24382)
      (fun g j d => (aux_le_lem_9896 (aux_le_lem_10611 g) (aux_le_lem_8138 g j d)).1)
      fun g j d L _ _ => (aux_le_lem_9896 (aux_le_lem_10611 g) (aux_le_lem_8138 g j d)).2 L
  refine ⟨h, aux_lem_26399 h.aux_sym_4679 (fun g d => ?_) fun g d _ _ _ =>
    add_le_add le_rfl (Nat.cast_le.2 (aux_le_lem_8005 (Nat.le_add_right g d))), hBC⟩
  rw [auxDef_4561]
  exact aux_le_lem_8005 (Nat.le_add_right g d)

end aux_sym_5167.V.AuxNs1303

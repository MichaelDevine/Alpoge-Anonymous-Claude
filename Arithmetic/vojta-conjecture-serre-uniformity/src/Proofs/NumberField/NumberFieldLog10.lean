import Proofs.Sheaf.SheafNumberFieldDerivation
import Proofs.NumberField.NumberFieldMvpolyLog6

noncomputable section
namespace aux_sym_5167.AuxNs2703
open NumberField aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs4368 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs890.aux_sym_7242

namespace AuxNs2971

theorem aux_lem_23499 {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : AuxNs4761 e err)
    (he : ∀ g n d, e g n d ≤ e' g n d) (h_step_1806 : ∀ g n d L, 0 ≤ L → err g n d L ≤ err' g n d L) :
    AuxNs4761 e' err' := by
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g n k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (aux_lem_7501 (he _ _ _))
    fun hb b T Y W c u v h_step_6270 hc => (hb b T Y W c u v h_step_6270 hc).trans
      (add_le_add le_rfl (h_step_1806 _ _ _ _ (log_le_lem_384 F)))

theorem aux_lem_33365 {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} {e' : ℕ → ℕ → ℕ} {err' : ℕ → ℕ → ℝ → ℝ}
    (h : AuxNs4761 e err) (he : ∀ g d, e g g d ≤ e' g d) (h_step_1806 : ∀ g d L, 0 ≤ L → err g g d L ≤ err' g d L) :
    AuxNs4368.numberFieldFinrankNormDef_4 e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (aux_lem_7501 (he _ _))
    fun hb b T Y W c u v h_step_6270 hc => (hb b T Y W c u v h_step_6270 hc).trans
      (add_le_add le_rfl (h_step_1806 _ _ _ (log_le_lem_384 F)))

theorem aux_le_lem_1158 {a b : ℕ} (L : ℝ) (h : a ≤ b) : L + a ≤ L + b := by
  gcongr

theorem log_le_lem_532 (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h₁ : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
  have h₂ := Real.log_le_log (by exact_mod_cast hN) h₁
  rw [Real.log_pow] at h₂
  have h₃ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h₄ : (0 : ℝ) ≤ (Nat.log 2 N + 1 : ℕ) := Nat.cast_nonneg _
  have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
  push_cast at h₂ h₅
  linarith

theorem aux_lem_18212 (s N d : ℕ) :
    (d : ℝ) + d * (1 + 2 * Real.log N) ≤ d * ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
  have h := log_le_lem_532 N
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hc : (2 : ℝ) + 2 * Real.log N ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
    push_cast
    linarith
  calc (d : ℝ) + d * (1 + 2 * Real.log N) = d * (2 + 2 * Real.log N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)

theorem aux_sym_2842 {X T Y d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + T ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d * T ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc (show X ≤ Y by omega)
    gcongr
  have h2 : (d : ℝ) ≤ d * (1 + Real.log d) ^ Y + L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ hc)) hL
  have h3 : (X : ℝ) + T ≤ Y := by exact_mod_cast h
  generalize (d : ℝ) * (1 + Real.log d) ^ Y + L = M at h1 h2
  have hM : 0 ≤ M := (Nat.cast_nonneg d).trans h2
  rw [mul_comm (d : ℝ) T]
  calc _ ≤ X * M + T * M := by gcongr
    _ = (X + T) * M := by ring
    _ ≤ _ := by gcongr

theorem aux_le_lem_5315 {S Y s x d : ℕ} (h : S + (d + 1) * (s + x + 4) ≤ Y) : S + s ≤ Y := by
  have h₁ : s ≤ (d + 1) * (s + x + 4) := (show s ≤ s + x + 4 by omega).trans (Nat.le_mul_of_pos_left _ d.succ_pos)
  generalize (d + 1) * (s + x + 4) = M at h h₁
  omega

theorem aux_le_lem_6247 {S Y s N d : ℕ} {L : ℝ} (h : S + (d + 1) * (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    L + S + d * (1 + 2 * Real.log N) ≤ L + Y := by
  have h₁ := aux_lem_18212 s N d
  have h₂ : ((S + (d + 1) * (s + 2 * Nat.log 2 N + 4) : ℕ) : ℝ) ≤ Y := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at h₂
  have hc : (0 : ℝ) ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  generalize ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) = c at h₁ h₂ hc
  nlinarith

theorem aux_le_lem_4336 {X Y s x : ℕ} (h : X + (s + x + 4) ≤ Y) : X + s ≤ Y := by
  omega

theorem log_le_lem_29 {X Y s N d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d + d * (1 + 2 * Real.log N) ≤
      (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have h₁ := aux_sym_2842 (d := d) hL h
  have h₂ := aux_lem_18212 s N d
  linarith

theorem of_log_lem_7 (hB : logDef_150)
    (h : AuxNs4761 (fun g n d => auxDef_2572 (g + d) (logDef_55 g n) + size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) 3))
      fun g n d L => L + auxDef_2572 (g + d) (logDef_55 g n) + d * (1 + 2 * Real.log (aux_sym_9147 g : ℕ))) :
    AuxNs2703.auxDef_2893 :=
  aux_lem_23499 h (fun g n d => aux_le_lem_5315 (hB g n d).2.1) fun g n d _ _ => aux_le_lem_6247 (hB g n d).2.1

theorem aux_lem_2341 {F : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hFG : ∀ g d, F (g + d) g ≤ G (g + d))
    (h : AuxNs4761 (fun g n d => F (g + d) n) fun g n d L => L + F (g + d) n) : auxDef_7810 G :=
  aux_lem_33365 h hFG fun g d L _ => aux_le_lem_1158 L (hFG g d)

theorem of_log_lem_8 (hB : logDef_150)
    (h : AuxNs4761 (fun g n _ => aux_decl_761 g n + size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) 3)) fun g n d L =>
      aux_decl_761 g n * (d * (1 + Real.log d) ^ aux_decl_761 g n + L) + d + d * (1 + 2 * Real.log (aux_sym_9147 g : ℕ))) :
    logDef_63 :=
  aux_lem_23499 h (fun g n d => aux_le_lem_4336 (hB g n d).1) fun g n d _ hL => log_le_lem_29 hL (hB g n d).1

end AuxNs2971

open AuxNs2971 in
theorem aux_lem_11322 : AuxNs2971 := fun hB =>
  ⟨fun h => have hS := of_log_lem_7 hB h
    ⟨hS, aux_lem_2341 (F := auxDef_4884) (G := auxDef_14213) (fun g d => (hB g g d).2.2) hS⟩, of_log_lem_8 hB⟩

end aux_sym_5167.AuxNs2703

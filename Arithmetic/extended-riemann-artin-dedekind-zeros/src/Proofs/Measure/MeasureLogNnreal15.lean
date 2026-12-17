module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter45
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs2329

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200
open aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem aux_lem_21713 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R o o' : ℝ}
    (h : AuxNs5581 y R o) (ho : o ≤ o') : AuxNs5581 y R o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

private theorem aux_le_lem_9119 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
  have h_step_44630 : (2 : ℝ) ^ (2000 : ℕ) ≤ sc.T := by
    have h1 : (2 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (2000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (10 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h1.trans (h2.trans hT.1)
  have h3 := Real.rpow_le_rpow (by positivity) h_step_44630 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  have h4 : ((2 : ℝ) ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

theorem aux_le_lem_5787 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ sc.T ^ (1 / 2000 : ℝ)) : a + b ≤ sc.T ^ (1 / 100 : ℝ) := by
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have h_step_11988 : sc.T ^ (1 / 100 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]; norm_num
  have hx2 := aux_le_lem_9119 hT
  have hx0 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg aux_sym_4786 _
  have h_step_9170 : (2 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) :=
    le_trans hx2 (le_self_pow₀ (by linarith) (by norm_num))
  have h_step_41701 : 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_right h_step_9170 hx0
    calc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) * sc.T ^ (1 / 2000 : ℝ) := this
      _ = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by ring
  rw [h_step_11988]; linarith

theorem aux_le_lem_9985 {c C ρ X r₁ S₁ : ℝ} (hc : 0 < c) (h_step_43568 : c ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r₁)
    (hS : 0 ≤ S₁) (h : C * ρ * X * r₁ ≤ S₁) : c * ρ * X * r₁ ≤ S₁ := by
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ ρ * X * r₁ := by positivity
    have h2 : c * (ρ * X * r₁) ≤ C * (ρ * X * r₁) := mul_le_mul_of_nonneg_right h_step_43568 h1
    have h3 : c * ρ * X * r₁ = c * (ρ * X * r₁) := by ring
    have h4 : C * ρ * X * r₁ = C * (ρ * X * r₁) := by ring
    linarith
  · have h1 : 0 ≤ c * ρ * r₁ := by positivity
    have h2 : c * ρ * X * r₁ = X * (c * ρ * r₁) := by ring
    have h3 : X * (c * ρ * r₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem aux_le_lem_6982 {c C a X r₁ y R₀ : ℝ} (hc : 0 < c) (h_step_43568 : c ≤ C) (ha : 0 < a) (hr : 0 ≤ r₁)
    (hy : 0 ≤ y) (hR₀ : 0 ≤ R₀) (h : a * (C * X * r₁ + y) + 2 ≤ R₀) : c * X * r₁ ≤ R₀ / a := by
  rw [le_div_iff₀ ha]
  have h0 : a * (C * X * r₁ + y) = a * (C * X * r₁) + a * y := by ring
  have hay : 0 ≤ a * y := mul_nonneg ha.le hy
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ X * r₁ := mul_nonneg hX hr
    have h2 : c * (X * r₁) ≤ C * (X * r₁) := mul_le_mul_of_nonneg_right h_step_43568 h1
    have h3 : a * (c * (X * r₁)) ≤ a * (C * (X * r₁)) := mul_le_mul_of_nonneg_left h2 ha.le
    have h4 : c * X * r₁ * a = a * (c * (X * r₁)) := by ring
    have h5 : a * (C * X * r₁) = a * (C * (X * r₁)) := by ring
    linarith
  · have h1 : 0 ≤ c * r₁ * a := by positivity
    have h2 : c * X * r₁ * a = X * (c * r₁ * a) := by ring
    have h3 : X * (c * r₁ * a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem aux_le_lem_5197 {ε e Λ κ aux_sym_3065 E6 E8 t r₁ sq o h_step_27043 m c : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hΛ : 0 ≤ Λ)
    (hκ : 0 ≤ κ) (h5 : aux_sym_3065 ≤ E8) (aux_sym_10106 : E6 ≤ E8) (ht : 1 / t ≤ E8) (h_step_53876 : 0 ≤ E8) (hr : 0 ≤ r₁)
    (hsq : 0 ≤ sq) (ho : 0 ≤ o) (hδ : 0 ≤ h_step_27043) (hm : 1 ≤ m) (h_step_36574 : sq ≤ m) :
    ε + r₁ * e + r₁ * Λ * κ + aux_sym_3065 + 20 * (c * (sq * (o + h_step_27043)) + E6) + 100 / t ≤
      ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * h_step_27043 +
        (20 * c + 200) * r₁ * (e + Λ * κ)) * m := by
  have hf : 0 ≤ e + Λ * κ := add_nonneg he (mul_nonneg hΛ hκ)
  have hm0 : 0 ≤ m := by linarith
  have h_step_40367 : 100 / t = 100 * (1 / t) := by ring
  have aux_sym_5336 : (20 * c) * (sq * o) ≤ (20 * c + 200) * (sq * o * m) :=
    mul_le_mul (by linarith) (le_mul_of_one_le_right (mul_nonneg hsq ho) hm) (mul_nonneg hsq ho)
      (by linarith)
  have aux_sym_5555 : (20 * c) * (sq * h_step_27043) ≤ (20 * c + 200) * (h_step_27043 * m) :=
    mul_le_mul (by linarith) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_step_36574 hδ)
      (mul_nonneg hsq hδ) (by linarith)
  have aux_sym_3657 : r₁ * (e + Λ * κ) ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by
    have h1 : r₁ * (e + Λ * κ) ≤ r₁ * (e + Λ * κ) * m := le_mul_of_one_le_right (mul_nonneg hr hf) hm
    have h2 : 0 ≤ r₁ * (e + Λ * κ) * m := by positivity
    have h3 : r₁ * (e + Λ * κ) * m ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) :=
      le_mul_of_one_le_left h2 (by linarith)
    linarith
  have aux_sym_9236 : 121 * E8 ≤ (20 * c + 200) * (E8 * m) := by
    have h1 : E8 ≤ E8 * m := le_mul_of_one_le_right h_step_53876 hm
    have h2 : 121 * (E8 * m) ≤ (20 * c + 200) * (E8 * m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have aux_sym_2347 : ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * h_step_27043 +
      (20 * c + 200) * r₁ * (e + Λ * κ)) * m = ε + (20 * c + 200) * (E8 * m) +
      (20 * c + 200) * (sq * o * m) + (20 * c + 200) * (h_step_27043 * m) +
      (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by ring
  have aux_sym_7377 : ε + r₁ * e + r₁ * Λ * κ + aux_sym_3065 + 20 * (c * (sq * (o + h_step_27043)) + E6) + 100 / t =
      ε + r₁ * (e + Λ * κ) + aux_sym_3065 + (20 * c) * (sq * o) + (20 * c) * (sq * h_step_27043) + 20 * E6 +
      100 * (1 / t) := by rw [h_step_40367]; ring
  rw [aux_sym_2347, aux_sym_7377]
  linarith

theorem of_log_card_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r) {q q' aux_sym_4692 q₁' : ℕ} [NeZero q] [NeZero q'] [NeZero aux_sym_4692]
    [NeZero q₁'] (h_step_17569 : (aux_sym_637 β r : ℝ) + 2 * r ≤ sc.T)
    (y : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q)) (Y : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q₁'))
    {ε S Λ e : ℝ} (h : Le zmodDef_292 y Y ε) (hy : AuxNs462 y S Λ e)
    (hS : Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) ≤ S)
    (hQ' : (aux_sym_4692 : ℝ) * sc.T ^ 4 ≤ q')
    (hq : 3 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * (aux_sym_4692 : ℝ) * sc.T ^ 4 ≤ q₁')
    (aux_sym_5417 : Real.log (∏ _x : aux_sym_4585 Φ β r, (q' : ℝ)) + Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : AuxNs269)
    (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le zmodDef_292 (aux_sym_9018 v q' y) (aux_sym_9018 v aux_sym_4692 Y) (ε + e + Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S + aux_sym_7357.aux_decl_302 sc 5) := by
  have h_step_22640 : (0 : ℝ) < (aux_sym_3513 β r : ℝ) := by
    have : 0 < aux_sym_3513 β r := by unfold aux_sym_3513; omega
    exact_mod_cast this
  have h_step_36804 : (1 : ℝ) ≤ (aux_sym_3513 β r : ℝ) := by
    have : 1 ≤ aux_sym_3513 β r := by unfold aux_sym_3513; omega
    exact_mod_cast this
  have h1 := AuxNs207.aux_lem_6993 h (aux_sym_3513 β r : ℝ≥0)
  have h2 := AuxNs207.of_nnreal_lem_76 (aux_sym_3513 β r : ℝ≥0) hy
  have h3 := aux_sym_86.of_zmod_log_lem_5 (Φ := Φ × Fin (r + 1)) (r := aux_sym_637 β r) (Q := fun _ => q)
    (q := fun _ => q₁') (Q' := fun _ => q') (q' := fun _ => aux_sym_4692) aux_sym_9897 v aux_sym_6589 (2 * r : ℝ≥0)
    (by push_cast; linarith) _ _ h1 h2 hS (fun _ => hQ') (fun _ _ => hq) aux_sym_5417 hnm
  have h4 := AuxNs207.aux_lem_6993 h3 ((aux_sym_3513 β r : ℝ≥0)⁻¹)
  unfold aux_sym_9018
  refine AuxNs207.aux_lem_29511 h4 ?_
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg (by linarith [aux_sym_9897.1, (by positivity : (0:ℝ) < 10 ^ 5000)]) _
  push_cast
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ h_step_22640.ne', one_mul, one_mul, one_mul]
  have : ((aux_sym_3513 β r : ℝ))⁻¹ * aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    calc ((aux_sym_3513 β r : ℝ))⁻¹ * aux_sym_7357.aux_decl_302 sc 5 ≤ 1 * aux_sym_7357.aux_decl_302 sc 5 :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h_step_36804) h_step_18935
      _ = aux_sym_7357.aux_decl_302 sc 5 := one_mul _
  linarith

end aux_sym_10207.AuxNs2329

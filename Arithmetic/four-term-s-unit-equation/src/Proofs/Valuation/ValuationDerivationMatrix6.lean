import Proofs.Derivation.DerivationAlgHomNorm
import Proofs.Derivation.DerivationPolyIdealDefs

noncomputable section
namespace aux_sym_5167.AuxNs1900.ValuationDerivationNs10
open aux_sym_5167.AuxNs3564

variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

def aux_sym_4818 (f f' : F) (r : Γ) : Prop := w (δ f - f') ≤ r

variable {w δ}

theorem aux_lem_28423 (ap : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have a := ap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at a
  exact (Valuation.zero_iff w).1 (le_antisymm a zero_le')

theorem aux_lem_16797 (f : F) (r : Γ) : aux_sym_4818 w δ f (δ f) r := by
  simp only [aux_sym_4818, sub_self, Valuation.map_zero]; exact zero_le'

theorem aux_lem_9834 {f f' : F} {r r' : Γ} (h : aux_sym_4818 w δ f f' r) (hr : r ≤ r') : aux_sym_4818 w δ f f' r' := h.trans hr

theorem aux_lem_15392 (ap : aux_sym_49 2 w δ) {f g f' g' : F} {r : Γ} (h1 : aux_sym_4818 w δ f f' r) (h2 : aux_sym_4818 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : aux_sym_4818 w δ (f + g) (f' + g') r := by
  have a := ap.add f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f + g) - (f' + g') = (δ (f + g) - δ f - δ g) + (δ f - f') + (δ g - g') := by ring
  unfold aux_sym_4818; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans ?_) h1)) h2)
  rcases le_total (w f) (w g) with h | h
  · rw [max_eq_right h]; exact hg
  · rw [max_eq_left h]; exact hf

theorem aux_lem_21298 (ap : aux_sym_49 2 w δ) {f g f' g' : F} {r1 r2 r : Γ} (h1 : aux_sym_4818 w δ f f' r1) (h2 : aux_sym_4818 w δ g g' r2)
    (h : w 2 * (w f * w g) ≤ r) (hf : w f * r2 ≤ r) (hg : w g * r1 ≤ r) :
    aux_sym_4818 w δ (f * g) (f * g' + g * f') r := by
  have a := ap.mul f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f * g) - (f * g' + g * f') =
      (δ (f * g) - f * δ g - g * δ f) + f * (δ g - g') + g * (δ f - f') := by ring
  unfold aux_sym_4818; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans h) ?_)) ?_)
  · rw [w.map_mul]; exact (mul_le_mul_right h2 _).trans hf
  · rw [w.map_mul]; exact (mul_le_mul_right h1 _).trans hg

theorem aux_lem_29403 (ap : aux_sym_49 2 w δ) {f f' : F} {r : Γ} (h1 : aux_sym_4818 w δ f f' r) (hf : w 2 * w f ≤ r) :
    aux_sym_4818 w δ (-f) (-f') r := by
  have a := ap.add f (-f)
  rw [Nat.cast_ofNat, add_neg_cancel, aux_lem_28423 ap, Valuation.map_neg, max_self] at a
  have e : δ (-f) - -f' = -(0 - δ f - δ (-f)) - (δ f - f') := by ring
  unfold aux_sym_4818; rw [e]
  refine (w.map_sub _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]; exact a.trans hf

theorem aux_lem_4985 (ap : aux_sym_49 2 w δ) {f g f' g' : F} {r : Γ} (h1 : aux_sym_4818 w δ f f' r) (h2 : aux_sym_4818 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : aux_sym_4818 w δ (f - g) (f' - g') r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact aux_lem_15392 ap h1 (aux_lem_29403 ap h2 hg) hf (by rwa [Valuation.map_neg])

theorem aux_lem_13434 {f g f' g' : F} {r : Γ} (h : aux_sym_4818 w δ f f' r) (e : f = g) (e' : f' = g') : aux_sym_4818 w δ g g' r := by
  subst e e'; exact h

section aux_sym_5639
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem aux_le_lem_10286 : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right' hμ
theorem aux_le_lem_4007 : μ ^ 2 ≤ 1 := (aux_le_lem_10286 hε hμ).trans hμ
theorem aux_lem_28913 : w 2 ≤ μ := hε.trans (aux_le_lem_10286 hε hμ)

theorem aux_le_lem_1418 (ap : aux_sym_49 2 w δ) {x b : F} (hx : w x ≤ 1) (hb : w b ≤ 1) (hxb : w (x - b) ≤ μ) :
    w (x ^ 4 - b ^ 4) ≤ μ ^ 2 ∧
      aux_sym_4818 w δ (x ^ 4 - b ^ 4) (4 * x ^ 3 * δ x - 4 * b ^ 3 * δ b) (w 2 * μ ^ 2) := by
  have f1 := aux_lem_28913 hε hμ
  have f2 := aux_le_lem_10286 hε hμ
  have e1 : ∀ y : F, w y ≤ 1 → w 2 * w y ≤ w 2 := fun y hy => mul_le_of_le_one_right' hy
  have h_step_3185 : w (x + b) ≤ μ := by
    rw [show x + b = (x - b) + 2 * b by ring]
    refine (w.map_add _ _).trans (max_le hxb ?_)
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hb).trans f1
  have h_step_30607 : w (x * x + b * b) ≤ μ ^ 2 := by
    rw [show x * x + b * b = (x - b) * (x - b) + 2 * (x * b) by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [w.map_mul, sq]; exact mul_le_mul' hxb hxb
    · rw [w.map_mul, w.map_mul]; exact (mul_le_of_le_one_right' (mul_le_one' hx hb)).trans hε
  have bQ : w ((x + b) * (x * x + b * b)) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' h_step_3185 h_step_30607).trans (mul_le_of_le_one_left' hμ)
  have aux_sym_9583 : w ((x - b) * ((x + b) * (x * x + b * b))) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hxb bQ).trans (mul_le_of_le_one_left' hμ)
  have ex : x ^ 4 - b ^ 4 = (x - b) * ((x + b) * (x * x + b * b)) := by ring
  refine ⟨ex ▸ aux_sym_9583, ?_⟩
  have d1 : aux_sym_4818 w δ (x - b) (δ x - δ b) (w 2) :=
    aux_lem_4985 ap (aux_lem_16797 _ _) (aux_lem_16797 _ _) (e1 _ hx) (e1 _ hb)
  have d2 : aux_sym_4818 w δ (x + b) (δ x + δ b) (w 2) :=
    aux_lem_15392 ap (aux_lem_16797 _ _) (aux_lem_16797 _ _) (e1 _ hx) (e1 _ hb)
  have aux_sym_7478 : ∀ y : F, w y ≤ 1 → aux_sym_4818 w δ (y * y) (y * δ y + y * δ y) (w 2) := fun y hy =>
    aux_lem_21298 ap (aux_lem_16797 _ 0) (aux_lem_16797 _ 0) (mul_le_of_le_one_right' (mul_le_one' hy hy))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have aux_sym_5663 : aux_sym_4818 w δ (x * x + b * b) ((x * δ x + x * δ x) + (b * δ b + b * δ b)) (w 2) :=
    aux_lem_15392 ap (aux_sym_7478 x hx) (aux_sym_7478 b hb) (e1 _ (by rw [w.map_mul]; exact mul_le_one' hx hx))
      (e1 _ (by rw [w.map_mul]; exact mul_le_one' hb hb))
  have aux_sym_6133 := aux_lem_21298 ap d2 aux_sym_5663 (r := w 2 * μ)
    (mul_le_mul_right ((mul_le_mul' h_step_3185 (h_step_30607.trans (aux_le_lem_4007 hε hμ))).trans (mul_one μ).le) _)
    (by rw [mul_comm]; exact mul_le_mul_right h_step_3185 _)
    (by rw [mul_comm]; exact mul_le_mul_right (h_step_30607.trans f2) _)
  have aux_sym_7310 := aux_lem_21298 ap d1 aux_sym_6133 (r := w 2 * μ ^ 2)
    (mul_le_mul_right (by rw [← w.map_mul]; exact aux_sym_9583) _)
    ((mul_le_mul_left hxb _).trans (by rw [sq, mul_left_comm]))
    (by rw [mul_comm]; exact mul_le_mul_right bQ _)
  exact aux_lem_13434 aux_sym_7310 ex.symm (by ring)
end aux_sym_5639

theorem aux_lem_26123 (ap : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have a := ap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, Valuation.map_one] at a
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at a

section core
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem aux_le_lem_10510 (ap : aux_sym_49 2 w δ) (h_step_41701 : (2 : F) ≠ 0) {b P P' aux_sym_2935 h_step_15231 : F} (hb : w b ≤ 1)
    (aux_sym_9583 : w P ≤ μ ^ 2) (h_step_34200 : w P' ≤ μ ^ 2) (hP : aux_sym_4818 w δ P aux_sym_2935 (w 2 * μ ^ 2))
    (hP' : aux_sym_4818 w δ P' h_step_15231 (w 2 * μ ^ 2)) (key : (P - P') * (P - P') + 2 * ((P - P' - 1) * P' + P * b ^ 4) = 0) :
    w ((P - P') * (aux_sym_2935 - h_step_15231) + ((P - P' - 1) * h_step_15231 + P' * ((aux_sym_2935 - h_step_15231) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * aux_sym_2935)) +
      ((P - P' - 1) * P' + P * b ^ 4)) ≤ w 2 * μ ^ 2 := by
  have one := aux_le_lem_4007 hε hμ
  have e1 : ∀ {y : F}, w y ≤ μ ^ 2 → w 2 * w y ≤ w 2 * μ ^ 2 := fun h => mul_le_mul_right h _
  have h_step_48120 : w 2 * μ ^ 2 ≤ w 2 := mul_le_of_le_one_right' one
  have aux_sym_6275 : aux_sym_4818 w δ (P - P') (aux_sym_2935 - h_step_15231) (w 2 * μ ^ 2) := aux_lem_4985 ap hP hP' (e1 aux_sym_9583) (e1 h_step_34200)
  have aux_sym_2622 : w (P - P') ≤ μ ^ 2 := (w.map_sub _ _).trans (max_le aux_sym_9583 h_step_34200)
  have h_step_54864 : aux_sym_4818 w δ (P - P' - 1) ((aux_sym_2935 - h_step_15231) - δ 1) (w 2) :=
    aux_lem_4985 ap (aux_lem_9834 aux_sym_6275 h_step_48120) (aux_lem_16797 1 _) (mul_le_of_le_one_right' (aux_sym_2622.trans one))
      (by rw [Valuation.map_one, mul_one])
  have h_step_10017 : w (P - P' - 1) ≤ 1 := (w.map_sub _ _).trans (max_le (aux_sym_2622.trans one) w.map_one.le)
  have dA : aux_sym_4818 w δ ((P - P' - 1) * P') ((P - P' - 1) * h_step_15231 + P' * ((aux_sym_2935 - h_step_15231) - δ 1)) (w 2 * μ ^ 2) :=
    aux_lem_21298 ap h_step_54864 hP' (mul_le_mul_right ((mul_le_of_le_one_left' h_step_10017).trans h_step_34200) _)
      (mul_le_of_le_one_left' h_step_10017) (by rw [mul_comm]; exact e1 h_step_34200)
  have aux_sym_7478 : aux_sym_4818 w δ (b * b) (b * δ b + b * δ b) (w 2) :=
    aux_lem_21298 ap (aux_lem_16797 _ 0) (aux_lem_16797 _ 0) (mul_le_of_le_one_right' (mul_le_one' hb hb))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have aux_sym_1749 : w (b * b) ≤ 1 := by rw [w.map_mul]; exact mul_le_one' hb hb
  have aux_sym_9858 := aux_lem_21298 ap aux_sym_7478 aux_sym_7478 (mul_le_of_le_one_right' (mul_le_one' aux_sym_1749 aux_sym_1749))
    (mul_le_of_le_one_left' aux_sym_1749) (mul_le_of_le_one_left' aux_sym_1749)
  have aux_sym_5663 : aux_sym_4818 w δ (b ^ 4) (4 * b ^ 3 * δ b) (w 2) := aux_lem_13434 aux_sym_9858 (by ring) (by ring)
  have h_step_47816 : w (b ^ 4) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hb 4
  have h_step_10505 : aux_sym_4818 w δ (P * b ^ 4) (P * (4 * b ^ 3 * δ b) + b ^ 4 * aux_sym_2935) (w 2 * μ ^ 2) :=
    aux_lem_21298 ap hP aux_sym_5663 (mul_le_mul_right ((mul_le_of_le_one_right' h_step_47816).trans aux_sym_9583) _)
      (by rw [mul_comm]; exact e1 aux_sym_9583) (mul_le_of_le_one_left' h_step_47816)
  have aux_sym_5053 : w ((P - P' - 1) * P') ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_left' h_step_10017).trans h_step_34200
  have aux_sym_5718 : w (P * b ^ 4) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_right' h_step_47816).trans aux_sym_9583
  have aux_sym_3888 := aux_lem_15392 ap dA h_step_10505 (e1 aux_sym_5053) (e1 aux_sym_5718)
  have bG : w ((P - P' - 1) * P' + P * b ^ 4) ≤ μ ^ 2 := (w.map_add _ _).trans (max_le aux_sym_5053 aux_sym_5718)
  have h_step_2376 : (P - P') * (P - P') = -(2 * ((P - P' - 1) * P' + P * b ^ 4)) := by linear_combination key
  have h_step_43064 : w ((P - P') * (P - P')) = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := by
    rw [h_step_2376, Valuation.map_neg, w.map_mul]
  have h_step_8212 : aux_sym_4818 w δ ((P - P') * (P - P')) ((P - P') * δ (P - P') + (P - P') * δ (P - P'))
      (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) :=
    aux_lem_21298 ap (aux_lem_16797 _ 0) (aux_lem_16797 _ 0) (by rw [← w.map_mul, h_step_43064])
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have d2 : aux_sym_4818 w δ 2 2 (w 2 * w 2) := by have := ap.prime; rw [Nat.cast_ofNat] at this; exact this
  have h_step_47283 := aux_lem_21298 ap d2 (aux_lem_16797 ((P - P' - 1) * P' + P * b ^ 4) 0)
    (r := w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) le_rfl
    (by rw [mul_zero]; exact zero_le') (le_of_eq (by rw [mul_comm, mul_assoc]))
  have aux_sym_8429 := aux_lem_15392 ap h_step_8212 h_step_47283 (le_of_eq (by rw [h_step_43064])) (le_of_eq (by rw [w.map_mul]))
  unfold aux_sym_4818 at aux_sym_8429
  rw [key, aux_lem_28423 ap, zero_sub, Valuation.map_neg] at aux_sym_8429
  have hc : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_step_41701
  have hY : w ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) ≤
      w 2 * μ ^ 2 := by
    have e : (P - P') * δ (P - P') + (P - P') * δ (P - P') +
        (2 * δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4) * 2) =
        2 * ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) := by ring
    rw [e, w.map_mul] at aux_sym_8429
    calc _ = (w 2)⁻¹ * (w 2 * _) := (inv_mul_cancel_left₀ hc _).symm
      _ ≤ (w 2)⁻¹ * (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) := mul_le_mul_right aux_sym_8429 _
      _ = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := inv_mul_cancel_left₀ hc _
      _ ≤ w 2 * μ ^ 2 := e1 bG
  have e : (P - P') * (aux_sym_2935 - h_step_15231) + ((P - P' - 1) * h_step_15231 + P' * ((aux_sym_2935 - h_step_15231) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * aux_sym_2935)) +
      ((P - P' - 1) * P' + P * b ^ 4) =
      ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) -
      (P - P') * (δ (P - P') - (aux_sym_2935 - h_step_15231)) -
      (δ ((P - P' - 1) * P' + P * b ^ 4) - ((P - P' - 1) * h_step_15231 + P' * ((aux_sym_2935 - h_step_15231) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * aux_sym_2935))) := by
    ring
  rw [e]
  refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le hY ?_)) aux_sym_3888)
  rw [w.map_mul]; exact (mul_le_of_le_one_left' (aux_sym_2622.trans one)).trans aux_sym_6275
end core

theorem aux_sym_2163 (q : ℝ) (n m : ℕ) (h : q * n = m) : aux_sym_5167.AuxNs1900.aux_sym_326 q ^ n = (1 / 2) ^ m := by
  rw [aux_sym_5167.AuxNs1900.aux_sym_326, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem aux_lt_lem_1028 (q : ℝ) : 0 < aux_sym_5167.AuxNs1900.aux_sym_326 q := Real.rpow_pos_of_pos two_pos _

section star
open aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.AuxNs2214
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem aux_le_lem_9447 (ap : aux_sym_49 2 w δ) (h_step_41701 : (2 : F) ≠ 0) {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1) {a : Fin 4 → F}
    (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (one : a 3 = 1) (ne : ∀ i, a i ≠ 0) (le : ∀ i, w (a i) ≤ 1)
    (h1 : w (aux_sym_2891 a) ≤ μ) (h_step_48525 : w (auxDef_11174 a) ≤ μ) : w (aux_sym_2758 a ^ 2 / 2 - aux_sym_260 δ a) ≤ w 2 * μ ^ 2 := by
  have aux_sym_8291 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by rw [one] at eq; simpa using eq
  obtain ⟨aux_sym_9583, aux_sym_2935⟩ := aux_le_lem_1418 hε hμ ap (le 0) (le 1) h_step_48525
  obtain ⟨h_step_34200, h_step_15231⟩ := aux_le_lem_1418 hε hμ ap (le 2) w.map_one.le h1
  have core := aux_le_lem_10510 hε hμ ap h_step_41701 (le 1) aux_sym_9583 h_step_34200 aux_sym_2935 h_step_15231 (by linear_combination aux_sym_8291)
  have hh' : aux_sym_260 δ a = 4 * (a 0 ^ 7 * δ (a 0) + 1 ^ 7 * δ 1 - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
    have n0 := ne 0; have n1 := ne 1; have aux_sym_6544 := ne 2
    simp only [AuxNs2214.aux_sym_260, AuxNs2214.aux_sym_2, one]
    field_simp
  have h_step_31956 : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h_step_41701
  set P := a 0 ^ 4 - a 1 ^ 4
  set P' := a 2 ^ 4 - 1 ^ 4
  have e : aux_sym_2758 a ^ 2 / 2 - aux_sym_260 δ a = -(((P - P') * ((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) -
      (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) + ((P - P' - 1) * (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1) +
      P' * (((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) - (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) - δ 1) +
      (P * (4 * a 1 ^ 3 * δ (a 1)) + a 1 ^ 4 * (4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)))) +
      ((P - P' - 1) * P' + P * a 1 ^ 4)) - 3 * δ 1 * P') := by
    rw [hh', aux_sym_2758]
    simp only [P, P']
    linear_combination (2 : F)⁻¹ * aux_sym_8291 - ((a 0 ^ 4 - a 1 ^ 4 - (a 2 ^ 4 - 1 ^ 4) - 1) * (a 2 ^ 4 - 1 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4) * h_step_31956
  rw [e, Valuation.map_neg]
  refine (w.map_sub _ _).trans (max_le core ?_)
  have aux_sym_9490 : w (3 : F) ≤ 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]
    exact (w.map_add _ _).trans (max_le w.map_one.le ((hε.trans (aux_le_lem_4007 hε hμ))))
  rw [w.map_mul, w.map_mul]
  calc w 3 * w (δ 1) * w P' ≤ 1 * w 2 * μ ^ 2 := mul_le_mul' (mul_le_mul' aux_sym_9490 (aux_lem_26123 ap)) h_step_34200
    _ = w 2 * μ ^ 2 := by rw [one_mul]

theorem le_of_derivation_norm_lem {D : Derivation K F F} {a : Fin 4 → F} {la : K} (S : aux_sym_348 2 K F D) (hw : S.aux_sym_6643 ∈ AuxNs417 K (a 1))
    (hs : AuxStruct10 D a la) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (hμ : aux_sym_326 (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (aux_sym_2891 a) μ) (h_step_48525 : Le K (a 1) (auxDef_11174 a) μ)
    (c : K) (hc : μ ≤ ‖c‖) :
    S.aux_sym_6643 (aux_sym_2758 a ^ 2 / 2 - aux_sym_260 S.δ0 a) ≤ S.aux_sym_6643 (ι (2 * c ^ 2)) := by
  have nm := hw.1
  have aux_sym_4725 : ι 2 = (2 : F) := map_ofNat ι 2
  have h_step_41701 : (2 : F) ≠ 0 := by
    rw [← aux_sym_4725]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have le : ∀ i, S.aux_sym_6643 (a i) ≤ 1 := fun i => by
    have := (hs.le i i).1 _ hw 1 (by rw [norm_one])
    rwa [map_one, Valuation.map_one] at this
  have aux_sym_3490 : (1 / 2 : ℝ) ≤ μ ^ 4 := by
    have := pow_le_pow_left₀ (aux_lt_lem_1028 _).le hμ 4
    rwa [aux_sym_2163 _ 4 1 (by norm_num), pow_one] at this
  have m0 : 0 ≤ μ := (aux_lt_lem_1028 _).le.trans hμ
  rcases le_or_gt ‖c‖ 1 with c1 | c1
  ·
    have h_step_49644 : S.aux_sym_6643 (ι c) ≤ 1 := by
      have := (nm c 1).2 (by rw [norm_one]; exact c1); rwa [map_one, Valuation.map_one] at this
    have h_step_44676 : S.aux_sym_6643 2 ≤ S.aux_sym_6643 (ι c) ^ 2 := by
      rw [← aux_sym_4725, ← Valuation.map_pow, ← map_pow]
      refine (nm 2 (c ^ 2)).2 ?_
      rw [h2, norm_pow]
      have : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) c1 (by norm_num)
      have : μ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ m0 hc 4
      linarith
    have := aux_le_lem_9447 S.aux_sym_1668 h_step_41701 h_step_44676 h_step_49644 hs.aux_sym_3958.eq hs.one hs.aux_sym_3958.ne le (h1 _ hw c hc) (h_step_48525 _ hw c hc)
    rwa [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow, aux_sym_4725]
  ·
    have h_step_39529 : S.aux_sym_6643 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← aux_sym_4725]
      have := (nm 2 1).2 (by rw [h2, norm_one]; norm_num)
      rwa [map_one, Valuation.map_one] at this
    have s1 : S.aux_sym_6643 (aux_sym_2891 a) ≤ 1 := (S.aux_sym_6643.map_sub _ _).trans (max_le (le 2) S.aux_sym_6643.map_one.le)
    have s1' : S.aux_sym_6643 (auxDef_11174 a) ≤ 1 := (S.aux_sym_6643.map_sub _ _).trans (max_le (le 0) (le 1))
    have := aux_le_lem_9447 S.aux_sym_1668 h_step_41701 h_step_39529 le_rfl hs.aux_sym_3958.eq hs.one hs.aux_sym_3958.ne le s1 s1'
    refine this.trans ?_
    rw [one_pow, mul_one, map_mul, Valuation.map_mul, aux_sym_4725]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow, Valuation.map_pow]
    refine one_le_pow_of_one_le' ?_ 2
    have := (nm 1 c).2 (by rw [norm_one]; exact c1.le)
    rwa [map_one, Valuation.map_one] at this
end star

section aux_sym_8526
open aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.AuxNs2214
variable {K : Type} [NormedField K] [Algebra K F]

theorem eq_of_derivation_lem_524 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    AuxNs2214.aux_sym_3 D δ a 3 = 4 * a 3 * (-D (a 0) * δ (a 1) * a 2 + D (a 0) * δ (a 2) * a 1 + D (a 1) * δ (a 0) * a 2 -
      D (a 1) * δ (a 2) * a 0 - D (a 2) * δ (a 0) * a 1 + D (a 2) * δ (a 1) * a 0) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2
  show a 0 * a 1 * a 2 * a 3 * (4 * AuxNs2214.aux_sym_2134 D δ a 0 2 1 2) = _
  simp only [AuxNs2214.aux_sym_2134, AuxNs2214.aux_sym_2, AuxNs2214.aux_decl_102]
  field_simp
  ring

theorem eq_of_derivation_lem_736 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    AuxNs2214.aux_sym_3 D δ a 1 = -4 * a 1 * (-D (a 0) * δ (a 2) * a 3 + D (a 0) * δ (a 3) * a 2 + D (a 2) * δ (a 0) * a 3 -
      D (a 2) * δ (a 3) * a 0 - D (a 3) * δ (a 0) * a 2 + D (a 3) * δ (a 2) * a 0) := by
  have h0 := n 0; have h2 := n 2; have h3 := n 3
  show a 0 * a 1 * a 2 * a 3 * (4 * AuxNs2214.aux_sym_2134 D δ a 2 3 0 3) = _
  simp only [AuxNs2214.aux_sym_2134, AuxNs2214.aux_sym_2, AuxNs2214.aux_decl_102]
  field_simp
  ring

theorem aux_eq_lem_16543 (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    AuxNs2214.aux_sym_260 δ a = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  simp only [AuxNs2214.aux_sym_260, AuxNs2214.aux_sym_2]
  field_simp

theorem eq_of_derivation_lem_482 {D : Derivation K F F} {a : Fin 4 → F} (hs : aux_sym_4461.aux_sym_9970 D a) (δ : F → F) :
    AuxNs2214.aux_sym_260 δ a * aux_sym_68 D a 2 0 = a 1 ^ 7 * AuxNs2214.aux_sym_3 D δ a 3 / a 3 - a 3 ^ 7 * AuxNs2214.aux_sym_3 D δ a 1 / a 1 := by
  have n := hs.ne
  have h1 := n 1; have h3 := n 3
  by_cases c2 : (2 : F) = 0
  · have aux_sym_10046 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [eq_of_derivation_lem_524 D δ n, eq_of_derivation_lem_736 D δ    n, aux_eq_lem_16543 δ n, aux_sym_10046]; simp
  have aux_sym_3261 := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at aux_sym_3261
  have aux_sym_4986 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  have S : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ aux_sym_4986; linear_combination aux_sym_3261
  rw [div_sub_div _ _ h3 h1, eq_div_iff (mul_ne_zero h3 h1), eq_of_derivation_lem_524 D δ n, eq_of_derivation_lem_736 D δ n, aux_eq_lem_16543 δ n, aux_sym_68]
  linear_combination (4 * a 1 * a 3 * (D (a 0) * δ (a 2) - D (a 2) * δ (a 0))) * hs.eq +
    (4 * a 1 * a 3 * (δ (a 0) * a 2 - δ (a 2) * a 0)) * S
end aux_sym_8526

section prodDef_49
open aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.AuxNs2214
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem eq_of_derivation_lem_585 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) (i : Fin 4) :
    AuxNs2214.aux_sym_3 D δ a i = 4 * a i * ![
      δ (a 1) * aux_sym_68 D a 2 3 + δ (a 2) * aux_sym_68 D a 3 1 + δ (a 3) * aux_sym_68 D a 1 2,
      δ (a 0) * aux_sym_68 D a 2 3 + δ (a 2) * aux_sym_68 D a 3 0 + δ (a 3) * aux_sym_68 D a 0 2,
      δ (a 0) * aux_sym_68 D a 3 1 + δ (a 1) * aux_sym_68 D a 0 3 + δ (a 3) * aux_sym_68 D a 1 0,
      δ (a 0) * aux_sym_68 D a 2 1 + δ (a 1) * aux_sym_68 D a 0 2 + δ (a 2) * aux_sym_68 D a 1 0] i := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  fin_cases i
  · show a 0 * a 1 * a 2 * a 3 * (4 * AuxNs2214.aux_sym_2134 D δ a 2 3 1 3) = _
    simp only [AuxNs2214.aux_sym_2134, AuxNs2214.aux_sym_2, AuxNs2214.aux_decl_102, aux_sym_68]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * AuxNs2214.aux_sym_2134 D δ a 2 3 0 3) = _
    simp only [AuxNs2214.aux_sym_2134, AuxNs2214.aux_sym_2, AuxNs2214.aux_decl_102, aux_sym_68]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * AuxNs2214.aux_sym_2134 D δ a 0 1 1 3) = _
    simp only [AuxNs2214.aux_sym_2134, AuxNs2214.aux_sym_2, AuxNs2214.aux_decl_102, aux_sym_68]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * AuxNs2214.aux_sym_2134 D δ a 0 2 1 2) = _
    simp only [AuxNs2214.aux_sym_2134, AuxNs2214.aux_sym_2, AuxNs2214.aux_decl_102, aux_sym_68]; field_simp; simp; ring

theorem aux_sym_3396 {x e1 e2 aux_sym_7858 p1 p2 aux_sym_838 : F} {r s : Γ} (hx : w x ≤ 1) (h1 : w e1 ≤ r) (h2 : w e2 ≤ r) (h3 : w aux_sym_7858 ≤ r)
    (aux_sym_1323 : w p1 ≤ s) (aux_sym_1492 : w p2 ≤ s) (aux_sym_4257 : w aux_sym_838 ≤ s) :
    w (4 * x * (e1 * p1 + e2 * p2 + aux_sym_7858 * aux_sym_838)) ≤ w 4 * (r * s) := by
  have t : ∀ {e p : F}, w e ≤ r → w p ≤ s → w (e * p) ≤ r * s := fun he hp => by
    rw [w.map_mul]; exact mul_le_mul' he hp
  rw [w.map_mul, w.map_mul]
  refine mul_le_mul' (mul_le_of_le_one_right' hx) ?_
  exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (t h1 aux_sym_1323) (t h2 aux_sym_1492))) (t h3 aux_sym_4257))

theorem aux_sym_3244 {D : Derivation K F F} {a : Fin 4 → F} (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (c2 : (2 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have aux_sym_3261 := congrArg D eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at aux_sym_3261
  have aux_sym_4986 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  apply mul_left_cancel₀ aux_sym_4986; linear_combination aux_sym_3261

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem aux_le_lem_3573 (S : aux_sym_348 2 K F D) (hw : S.aux_sym_6643 ∈ AuxNs417 K (a 1)) (hs : AuxStruct10 D a la) (i : Fin 4) :
    S.aux_sym_6643 (a i) ≤ 1 := by
  have := (hs.le i i).1 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem aux_eq_lem_9843 (hs : AuxStruct10 D a la) (i j : Fin 4) : aux_sym_68 D a i j = ι la * aux_sym_9366 D a la j i := by
  have : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  rw [aux_sym_9366]; field_simp

theorem aux_le_lem_3497 (S : aux_sym_348 2 K F D) (hw : S.aux_sym_6643 ∈ AuxNs417 K (a 1)) (hs : AuxStruct10 D a la) (i j : Fin 4) :
    S.aux_sym_6643 (aux_sym_68 D a i j) ≤ S.aux_sym_6643 (ι la) := by
  rw [aux_eq_lem_9843 hs, S.aux_sym_6643.map_mul]
  refine mul_le_of_le_one_right' ?_
  have := (hs.le j i).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem aux_le_lem_6046 (S : aux_sym_348 2 K F D) (hw : S.aux_sym_6643 ∈ AuxNs417 K (a 1)) (hs : AuxStruct10 D a la) (d : S.Dir) :
    S.aux_sym_6643 (AuxNs2214.aux_sym_260 (S.δ d) a - AuxNs2214.aux_sym_260 S.δ0 a) ≤ S.aux_sym_6643 (ι 8) := by
  have n := hs.aux_sym_3958.ne
  rw [aux_eq_lem_16543 _ n, aux_eq_lem_16543 _ n, map_ofNat]
  by_cases c2 : (2 : F) = 0
  · have aux_sym_10046 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [aux_sym_10046]; simp
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have aux_sym_2788 := aux_sym_3244 (D := D) hs.aux_sym_3958.eq c2
  set E : Fin 4 → F := fun k => S.δ d (a k) - S.δ0 (a k) - φ * D (a k)
  have e : 4 * (a 0 ^ 7 * S.δ d (a 0) + a 3 ^ 7 * S.δ d (a 3) - a 1 ^ 7 * S.δ d (a 1) - a 2 ^ 7 * S.δ d (a 2)) -
      4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) - a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) =
      4 * (a 0 ^ 7 * E 0 + a 3 ^ 7 * E 3 - a 1 ^ 7 * E 1 - a 2 ^ 7 * E 2) := by
    simp only [E]; linear_combination (4 * φ) * aux_sym_2788
  rw [e]
  have le := aux_le_lem_3573 S hw hs
  have t : ∀ k, S.aux_sym_6643 (a k ^ 7 * E k) ≤ S.aux_sym_6643 2 := fun k => by
    rw [S.aux_sym_6643.map_mul, Valuation.map_pow]
    calc S.aux_sym_6643 (a k) ^ 7 * S.aux_sym_6643 (E k) ≤ 1 * S.aux_sym_6643 2 :=
          mul_le_mul' (pow_le_one' (le k) 7) ((hφ _).trans (mul_le_of_le_one_right' (le k)))
      _ = S.aux_sym_6643 2 := one_mul _
  rw [show (8 : F) = 4 * 2 by norm_num, S.aux_sym_6643.map_mul, S.aux_sym_6643.map_mul]
  refine mul_le_mul_right ?_ _
  exact (S.aux_sym_6643.map_sub _ _).trans (max_le ((S.aux_sym_6643.map_sub _ _).trans (max_le ((S.aux_sym_6643.map_add _ _).trans
    (max_le (t 0) (t 3))) (t 1))) (t 2))

theorem aux_le_lem_2813 (S : aux_sym_348 2 K F D) (hw : S.aux_sym_6643 ∈ AuxNs417 K (a 1)) (hs : AuxStruct10 D a la) (d : S.Dir) (i : Fin 4) :
    S.aux_sym_6643 (AuxNs2214.aux_sym_3 D (S.δ d) a i - AuxNs2214.aux_sym_3 D S.δ0 a i) ≤ S.aux_sym_6643 (ι (8 * la)) := by
  have n := hs.aux_sym_3958.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have le := aux_le_lem_3573 S hw hs
  have hE : ∀ k, S.aux_sym_6643 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.aux_sym_6643 2 := fun k =>
    (hφ _).trans (mul_le_of_le_one_right' (le k))
  have P := aux_le_lem_3497 S hw hs
  rw [eq_of_derivation_lem_585 D _ n, eq_of_derivation_lem_585 D _ n, map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, S.aux_sym_6643.map_mul,
    S.aux_sym_6643.map_mul]
  fin_cases i
  · have e : 4 * a 0 * (S.δ d (a 1) * aux_sym_68 D a 2 3 + S.δ d (a 2) * aux_sym_68 D a 3 1 + S.δ d (a 3) * aux_sym_68 D a 1 2) -
        4 * a 0 * (S.δ0 (a 1) * aux_sym_68 D a 2 3 + S.δ0 (a 2) * aux_sym_68 D a 3 1 + S.δ0 (a 3) * aux_sym_68 D a 1 2) =
        4 * a 0 * ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * aux_sym_68 D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * aux_sym_68 D a 3 1 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * aux_sym_68 D a 1 2) := by
      simp only [aux_sym_68]; ring
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [e]
    exact (aux_sym_3396 (le 0) (hE 1) (hE 2) (hE 3) (P 2 3) (P 3 1) (P 1 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 1 * (S.δ d (a 0) * aux_sym_68 D a 2 3 + S.δ d (a 2) * aux_sym_68 D a 3 0 + S.δ d (a 3) * aux_sym_68 D a 0 2) -
        4 * a 1 * (S.δ0 (a 0) * aux_sym_68 D a 2 3 + S.δ0 (a 2) * aux_sym_68 D a 3 0 + S.δ0 (a 3) * aux_sym_68 D a 0 2) =
        4 * a 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * aux_sym_68 D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * aux_sym_68 D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * aux_sym_68 D a 0 2) := by
      simp only [aux_sym_68]; ring
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; rw [e]
    exact (aux_sym_3396 (le 1) (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 2 * (S.δ d (a 0) * aux_sym_68 D a 3 1 + S.δ d (a 1) * aux_sym_68 D a 0 3 + S.δ d (a 3) * aux_sym_68 D a 1 0) -
        4 * a 2 * (S.δ0 (a 0) * aux_sym_68 D a 3 1 + S.δ0 (a 1) * aux_sym_68 D a 0 3 + S.δ0 (a 3) * aux_sym_68 D a 1 0) =
        4 * a 2 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * aux_sym_68 D a 3 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * aux_sym_68 D a 0 3 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * aux_sym_68 D a 1 0) := by
      simp only [aux_sym_68]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (aux_sym_3396 (le 2) (hE 0) (hE 1) (hE 3) (P 3 1) (P 0 3) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 3 * (S.δ d (a 0) * aux_sym_68 D a 2 1 + S.δ d (a 1) * aux_sym_68 D a 0 2 + S.δ d (a 2) * aux_sym_68 D a 1 0) -
        4 * a 3 * (S.δ0 (a 0) * aux_sym_68 D a 2 1 + S.δ0 (a 1) * aux_sym_68 D a 0 2 + S.δ0 (a 2) * aux_sym_68 D a 1 0) =
        4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * aux_sym_68 D a 2 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * aux_sym_68 D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * aux_sym_68 D a 1 0) := by
      simp only [aux_sym_68]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (aux_sym_3396 (le 3) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
end prodDef_49

section ring
open aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.AuxNs2214 aux_sym_5167.AuxNs899
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem aux_mem_lem_550 (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R)
    (ha : ∀ i, a i ∈ R ∧ (a i)⁻¹ ∈ R) (i : Fin 4) : AuxNs2214.aux_sym_3 D δ a i ∈ R ∧ AuxNs2214.aux_sym_260 δ a ∈ R := by
  have hep : ∀ i, AuxNs2214.aux_sym_2 δ a i ∈ R := fun i => by
    rw [AuxNs2214.aux_sym_2, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).2 (ha i).2
  have hdl : ∀ i, AuxNs2214.aux_decl_102 D a i ∈ R := fun i => by
    rw [AuxNs2214.aux_decl_102, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).1 (ha i).2
  have hb : ∀ i j k l, AuxNs2214.aux_sym_2134 D δ a i j k l ∈ R := fun i j k l =>
    R.sub_mem (R.mul_mem (R.sub_mem (hep i) (hep j)) (R.sub_mem (hdl k) (hdl l)))
      (R.mul_mem (R.sub_mem (hep k) (hep l)) (R.sub_mem (hdl i) (hdl j)))
  have h4 : (4 : F) ∈ R := by have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this
  have hX : a 0 * a 1 * a 2 * a 3 ∈ R :=
    R.mul_mem (R.mul_mem (R.mul_mem (ha 0).1 (ha 1).1) (ha 2).1) (ha 3).1
  refine ⟨R.mul_mem hX (R.mul_mem h4 ?_), ?_⟩
  · fin_cases i
    · exact hb 2 3 1 3
    · exact hb 2 3 0 3
    · exact hb 0 1 1 3
    · exact hb 0 2 1 2
  · have t : ∀ k, a k ^ 8 * AuxNs2214.aux_sym_2 δ a k ∈ R := fun k => R.mul_mem (R.pow_mem (ha k).1 8) (hep k)
    exact R.mul_mem h4 (R.sub_mem (R.sub_mem (R.add_mem (t 0) (t 3)) (t 1)) (t 2))

theorem aux_sym_4305 (h : AuxStruct10 D a la) (i : Fin 4) : a i ∈ AuxNs1678 K (a 1) 1 := fun u hu => by
  have := h.aux_sym_8767 u hu 3 1 (by decide)
  rw [h.one, Valuation.map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)

theorem aux_sym_3426 (h : AuxStruct10 D a la) (i j : Fin 4) : aux_sym_9366 D a la i j ∈ AuxNs1678 K (a 1) 2 := AuxNs1678.aux_decl_448 (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.aux_sym_3958.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using aux_sym_4305 h i u hu
  have e : aux_sym_68 D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [aux_sym_68, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la

theorem le_of_valuation_lem_351 (hs : AuxStruct10 D a la) (δ : F → F) (u : Valuation F Γ) (hu : aux_sym_9762 K u) (hδ : ∀ g, u (δ g) ≤ u g) :
    u (AuxNs2214.aux_sym_3 D δ a 3) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 ∧
      u (AuxNs2214.aux_sym_3 D δ a 1 / a 1) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
  have n := hs.aux_sym_3958.ne
  have aux_sym_692 : ∀ k, u (a k) ≤ max 1 (u (a 1)) := fun k => by simpa using aux_sym_4305 hs k u hu
  have aux_sym_1904 : ∀ k, u (δ (a k)) ≤ max 1 (u (a 1)) := fun k => (hδ _).trans (aux_sym_692 k)
  have up : ∀ i j, u (aux_sym_68 D a i j) ≤ u (ι la) * max 1 (u (a 1)) ^ 2 := fun i j => by
    rw [aux_eq_lem_9843 hs, u.map_mul]; exact mul_le_mul_right (aux_sym_3426 hs j i u hu) _
  have u4 : u 4 ≤ 1 := by
    have := AuxNs1678.c (K := K) (t := a 1) (4 : K) u hu; rwa [map_ofNat, pow_zero] at this
  have fin : u 4 * (max 1 (u (a 1)) * (u (ι la) * max 1 (u (a 1)) ^ 2)) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
    refine (mul_le_of_le_one_left' u4).trans (le_of_eq ?_)
    rw [mul_left_comm, ← pow_succ']
  constructor
  · have aux_sym_9946 : AuxNs2214.aux_sym_3 D δ a 3 = 4 * a 3 * (δ (a 0) * aux_sym_68 D a 2 1 + δ (a 1) * aux_sym_68 D a 0 2 + δ (a 2) * aux_sym_68 D a 1 0) :=
      eq_of_derivation_lem_585 D δ n 3
    rw [aux_sym_9946]
    refine (aux_sym_3396 (by rw [hs.one, u.map_one]) (aux_sym_1904 0) (aux_sym_1904 1) (aux_sym_1904 2) (up 2 1) (up 0 2) (up 1 0)).trans fin
  · have m1 : AuxNs2214.aux_sym_3 D δ a 1 = 4 * a 1 * (δ (a 0) * aux_sym_68 D a 2 3 + δ (a 2) * aux_sym_68 D a 3 0 + δ (a 3) * aux_sym_68 D a 0 2) :=
      eq_of_derivation_lem_585 D δ n 1
    have e : AuxNs2214.aux_sym_3 D δ a 1 / a 1 = 4 * 1 * (δ (a 0) * aux_sym_68 D a 2 3 + δ (a 2) * aux_sym_68 D a 3 0 + δ (a 3) * aux_sym_68 D a 0 2) := by
      rw [m1, eq_comm, eq_div_iff (n 1)]; ring
    rw [e]
    exact (aux_sym_3396 u.map_one.le (aux_sym_1904 0) (aux_sym_1904 2) (aux_sym_1904 3) (up 2 3) (up 3 0) (up 0 2)).trans fin
end ring

section lastc
open aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.AuxNs2214
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem lt_of_valuation_norm_lem {w : Valuation F Γ} (nm : norm_aux K w) {c c' : K} (h : ‖c‖ < ‖c'‖) : w (ι c) < w (ι c') :=
  (lt_iff_lt_of_le_iff_le (nm c' c)).2 h

theorem aux_le_lem_2402 [IsAlgClosed K] (S : aux_sym_348 2 K F D) (hw : S.aux_sym_6643 ∈ AuxNs417 K (a 1)) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (m0 : 0 ≤ μ) {g : F} (hg : Le K (a 1) g μ) : ∃ c : K, S.aux_sym_6643 g ≤ S.aux_sym_6643 (ι c) ∧ ‖c‖ ≤ μ := by
  obtain ⟨c, hc⟩ := S.scale g
  refine ⟨c, hc.le, ?_⟩
  by_contra b
  rw [not_le] at b
  have c0 : 0 < ‖c‖ := m0.trans_lt b
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_lem_33421 h2 ((div_lt_one c0).2 b)
  have := hg _ hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ c0).1 u1)
  rw [hc] at this
  have := (hw.1 _ _).1 this
  rw [norm_mul] at this
  nlinarith [norm_nonneg u]

theorem aux_sym_357 (c1 c2 : K) : ∃ c : K, ‖c1‖ ≤ ‖c‖ ∧ ‖c2‖ ≤ ‖c‖ ∧ (c = c1 ∨ c = c2) := by
  rcases le_total ‖c1‖ ‖c2‖ with h | h
  · exact ⟨c2, h, le_rfl, Or.inr rfl⟩
  · exact ⟨c1, le_rfl, h, Or.inl rfl⟩

theorem aux_decl_348 [IsAlgClosed K] (S : aux_sym_348 2 K F D) (hw : S.aux_sym_6643 ∈ AuxNs417 K (a 1)) (hs : AuxStruct10 D a la)
    (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : aux_sym_326 (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (aux_sym_2891 a) μ)
    (h_step_48525 : Le K (a 1) (auxDef_11174 a) μ) {κ π : K} (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) (aux_sym_3129 aux_sym_2778 : F) :
    S.aux_sym_6643 ((ι κ * aux_sym_2758 a ^ 2 * aux_sym_9366 D a la 0 2 / 2 - a 1 ^ 7 * aux_sym_3129 - aux_sym_2778) / ι π -
      a 1 ^ 7 * ((ι κ * AuxNs2214.aux_sym_3 D S.δ0 a 3 / ι la - aux_sym_3129) / ι π) -
      (-(ι κ * AuxNs2214.aux_sym_3 D S.δ0 a 1) / (a 1 * ι la) - aux_sym_2778) / ι π) < 1 := by
  have nm := hw.1
  have n := hs.aux_sym_3958.ne
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have m0 : 0 ≤ μ := (aux_lt_lem_1028 _).le.trans hμ
  have aux_sym_8526 := eq_of_derivation_lem_482 hs.aux_sym_3958 S.δ0
  have h_step_34077 : AuxNs2214.aux_sym_260 S.δ0 a * aux_sym_9366 D a la 0 2 =
      a 1 ^ 7 * AuxNs2214.aux_sym_3 D S.δ0 a 3 / ι la - AuxNs2214.aux_sym_3 D S.δ0 a 1 / (a 1 * ι la) := by
    calc AuxNs2214.aux_sym_260 S.δ0 a * aux_sym_9366 D a la 0 2 = AuxNs2214.aux_sym_260 S.δ0 a * aux_sym_68 D a 2 0 / ι la := by rw [aux_sym_9366, mul_div_assoc]
      _ = (a 1 ^ 7 * AuxNs2214.aux_sym_3 D S.δ0 a 3 / a 3 - a 3 ^ 7 * AuxNs2214.aux_sym_3 D S.δ0 a 1 / a 1)           / ι la := by rw [aux_sym_8526]
      _ = _ := by rw [hs.one]; ring
  have e : (ι κ * aux_sym_2758 a ^ 2 * aux_sym_9366 D a la 0 2 / 2 - a 1 ^ 7 * aux_sym_3129 - aux_sym_2778) / ι π -
      a 1 ^ 7 * ((ι κ * AuxNs2214.aux_sym_3 D S.δ0 a 3 / ι la - aux_sym_3129) / ι π) -
      (-(ι κ * AuxNs2214.aux_sym_3 D S.δ0 a 1) / (a 1 * ι la) - aux_sym_2778) / ι π =
      ι κ * aux_sym_9366 D a la 0 2 * (aux_sym_2758 a ^ 2 / 2 - AuxNs2214.aux_sym_260 S.δ0 a) / ι π := by
    linear_combination (ι κ / ι π) * h_step_34077
  rw [e]
  obtain ⟨c1, s1, n1⟩ := aux_le_lem_2402 S hw h2 m0 h1
  obtain ⟨c2, s2, aux_sym_6544⟩ := aux_le_lem_2402 S hw h2 m0 h_step_48525
  obtain ⟨aux_sym_10146, hc3⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 4)
  have aux_sym_1186 : ‖aux_sym_10146‖ ^ 4 = 1 / 2 := by rw [← norm_pow, hc3, h2]
  obtain ⟨aux_sym_10046, l1, aux_sym_1247, aux_sym_4882⟩ := aux_sym_357 c1 c2
  obtain ⟨c, aux_sym_2187, aux_sym_3490, o⟩ := aux_sym_357 aux_sym_10046 aux_sym_10146
  have aux_sym_1713 : ‖c‖ ≤ μ := by
    rcases o with rfl | rfl
    · rcases aux_sym_4882 with rfl | rfl <;> assumption
    · have : aux_sym_326 (1 / 4) = ‖c‖ := by
        refine (pow_left_inj₀ (aux_lt_lem_1028 _).le (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
        rw [aux_sym_2163 _ 4 1 (by norm_num), aux_sym_1186, pow_one]
      exact this ▸ hμ
  have h_step_17152 : ‖c‖ ≤ 1 := aux_sym_1713.trans hμ1
  have aux_sym_3055 : S.aux_sym_6643 (ι c) ≤ 1 := by
    have := (nm c 1).2 (by rw [norm_one]; exact h_step_17152); rwa [map_one, Valuation.map_one] at this
  have aux_sym_4725 : ι 2 = (2 : F) := map_ofNat ι 2
  have h_step_41701 : (2 : F) ≠ 0 := by
    rw [← aux_sym_4725]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have h_step_44676 : S.aux_sym_6643 2 ≤ S.aux_sym_6643 (ι c) ^ 2 := by
    rw [← aux_sym_4725, ← Valuation.map_pow, ← map_pow]
    refine (nm 2 (c ^ 2)).2 ?_
    rw [h2, norm_pow, ← aux_sym_1186]
    have a1 : ‖aux_sym_10146‖ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) aux_sym_3490 4
    have a2 : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) h_step_17152 (by norm_num)
    linarith
  have aux_sym_6198 : S.aux_sym_6643 (aux_sym_2891 a) ≤ S.aux_sym_6643 (ι c) := s1.trans ((nm _ _).2 (l1.trans aux_sym_2187))
  have aux_sym_6682 : S.aux_sym_6643 (auxDef_11174 a) ≤ S.aux_sym_6643 (ι c) := s2.trans ((nm _ _).2 (aux_sym_1247.trans aux_sym_2187))
  have H := aux_le_lem_9447 S.aux_sym_1668 h_step_41701 h_step_44676 aux_sym_3055 hs.aux_sym_3958.eq hs.one n (aux_le_lem_3573 S hw hs) aux_sym_6198 aux_sym_6682
  have aux_sym_1323 : S.aux_sym_6643 (aux_sym_9366 D a la 0 2) ≤ 1 := by
    have := (hs.le 0 2).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have lt : S.aux_sym_6643 (ι (κ * (2 * c ^ 2))) < S.aux_sym_6643 (ι π) := by
    refine lt_of_valuation_norm_lem nm (lt_of_le_of_lt ?_ hκ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, ← mul_assoc, mul_comm ‖κ‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) aux_sym_1713 2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((S.aux_sym_6643.ne_zero_iff).2 hpi))]
  refine lt_of_le_of_lt ?_ lt
  rw [S.aux_sym_6643.map_mul, S.aux_sym_6643.map_mul, map_mul, S.aux_sym_6643.map_mul, map_mul, map_pow, S.aux_sym_6643.map_mul, S.aux_sym_6643.map_pow, aux_sym_4725]
  exact mul_le_mul' (mul_le_of_le_one_right' aux_sym_1323) H
end lastc

section h_step_19488
open aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.AuxNs2214
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem aux_le_lem_9583 (S : aux_sym_348 2 K F D) (hs : AuxStruct10 D a la) (W : Γ) (hW : 1 ≤ W) (ha : ∀ i, S.aux_sym_6643 (a i) ≤ W)
    (hp : ∀ i j, S.aux_sym_6643 (aux_sym_9366 D a la i j) ≤ W ^ 2) (d : S.Dir) :
    S.aux_sym_6643 (AuxNs2214.aux_sym_3 D (S.δ d) a 3 - AuxNs2214.aux_sym_3 D S.δ0 a 3) ≤ S.aux_sym_6643 (ι (8 * la)) * W ^ 3 ∧
      S.aux_sym_6643 (AuxNs2214.aux_sym_3 D (S.δ d) a 1 / a 1 - AuxNs2214.aux_sym_3 D S.δ0 a 1 / a 1) ≤ S.aux_sym_6643 (ι (8 * la)) * W ^ 3 := by
  have n := hs.aux_sym_3958.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hE : ∀ k, S.aux_sym_6643 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.aux_sym_6643 2 * W := fun k =>
    (hφ _).trans (mul_le_mul_right (ha k) _)
  have P : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ S.aux_sym_6643 (ι la) * W ^ 2 := fun i j => by
    rw [aux_eq_lem_9843 hs, S.aux_sym_6643.map_mul]; exact mul_le_mul_right (hp j i) _
  have fin : S.aux_sym_6643 4 * (S.aux_sym_6643 2 * W * (S.aux_sym_6643 (ι la) * W ^ 2)) = S.aux_sym_6643 (ι (8 * la)) * W ^ 3 := by
    rw [map_mul ι, map_ofNat ι 8, show (8 : F) = 4 * 2 by norm_num, S.aux_sym_6643.map_mul, S.aux_sym_6643.map_mul, pow_succ' W 2]
    ac_rfl
  constructor
  · have h_step_11098 : AuxNs2214.aux_sym_3 D (S.δ d) a 3 = 4 * a 3 * (S.δ d (a 0) * aux_sym_68 D a 2 1 + S.δ d (a 1) * aux_sym_68 D a 0 2 +
        S.δ d (a 2) * aux_sym_68 D a 1 0) := eq_of_derivation_lem_585 D _ n 3
    have h_step_18172 : AuxNs2214.aux_sym_3 D S.δ0 a 3 = 4 * a 3 * (S.δ0 (a 0) * aux_sym_68 D a 2 1 + S.δ0 (a 1) * aux_sym_68 D a 0 2 +
        S.δ0 (a 2) * aux_sym_68 D a 1 0) := eq_of_derivation_lem_585 D _ n 3
    have e : AuxNs2214.aux_sym_3 D (S.δ d) a 3 - AuxNs2214.aux_sym_3 D S.δ0 a 3 = 4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * aux_sym_68 D a 2 1 +
        (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * aux_sym_68 D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * aux_sym_68 D a 1 0) := by
      rw [h_step_11098, h_step_18172]; simp only [aux_sym_68]; ring
    rw [e, ← fin]
    exact aux_sym_3396 (by rw [hs.one, Valuation.map_one]) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)
  · have aux_sym_4520 : AuxNs2214.aux_sym_3 D (S.δ d) a 1 = 4 * a 1 * (S.δ d (a 0) * aux_sym_68 D a 2 3 + S.δ d (a 2) * aux_sym_68 D a 3 0 +
        S.δ d (a 3) * aux_sym_68 D a 0 2) := eq_of_derivation_lem_585 D _ n 1
    have aux_sym_8388 : AuxNs2214.aux_sym_3 D S.δ0 a 1 = 4 * a 1 * (S.δ0 (a 0) * aux_sym_68 D a 2 3 + S.δ0 (a 2) * aux_sym_68 D a 3 0 +
        S.δ0 (a 3) * aux_sym_68 D a 0 2) := eq_of_derivation_lem_585 D _ n 1
    have e : AuxNs2214.aux_sym_3 D (S.δ d) a 1 / a 1 - AuxNs2214.aux_sym_3 D S.δ0 a 1 / a 1 = 4 * 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * aux_sym_68 D a 2 3 +
        (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * aux_sym_68 D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * aux_sym_68 D a 0 2) := by
      rw [aux_sym_4520, aux_sym_8388, ← sub_div, div_eq_iff (n 1)]; simp only [aux_sym_68]; ring
    rw [e, ← fin]
    exact aux_sym_3396 S.aux_sym_6643.map_one.le (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)
end h_step_19488

end aux_sym_5167.AuxNs1900.ValuationDerivationNs10

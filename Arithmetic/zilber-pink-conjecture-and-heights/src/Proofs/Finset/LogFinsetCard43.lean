module

public import Proofs.Finset.LogFinsetCardLe22

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1489

variable {V : Val} {aux_sym_2504 : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def aux_sym_10069 (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def AuxNs345 (V : Val) (aux_sym_2504 : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ aux_sym_10069 W k → D * aux_sym_10069 W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ aux_sym_10069 W k ≤ aux_sym_10069 W' (k / μ) ∧ 2 * aux_sym_10069 W' (k / μ) ≤ A * aux_sym_10069 W k ∧
      ∀ p : AuxNs6451, i + (p.aux_sym_2 + E) ≤ i₁ → aux_sym_5273 aux_sym_2504 T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        aux_sym_5273 aux_sym_2504 T h i (p + aux_sym_6869 K E (D * aux_sym_10069 W k)) W (2 ^ (2 * k)) (b * k)

lemma aux_lem_31902 {γ L k k' : ℕ} (h_step_18614 : 0 < γ) (h_step_43083 : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧
      G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧ 4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧
      G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have hM : γ ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left γ h_step_43083).trans
    (h.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 2 * (k - k') + 3 + 2 * k' = 2 * k + 3 by omega, pow_add]; ring
  have hb : γ ≤ γ * (2 ^ (2 * k') / γ) := Nat.le_mul_of_pos_right γ (Nat.div_pos hM h_step_18614)
  have hm := Nat.div_add_mod (2 ^ (2 * k')) γ
  have hl := Nat.mod_lt (2 ^ (2 * k')) h_step_18614
  have hd := Nat.mul_div_le (2 ^ (2 * k')) γ
  refine ⟨2 ^ (2 * k') / γ, 2 ^ (2 * (k - k') + 3), Nat.div_pos hM h_step_18614, by positivity,
    (Nat.le_div_iff_mul_le h_step_18614).2 ?_, hd, e, ?_, ?_⟩
  · rw [two_mul, pow_add]; linarith [Nat.mul_le_mul_left (2 ^ k') h]
  · nlinarith [Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3))
      (show 2 ^ (2 * k') ≤ 2 * (γ * (2 ^ (2 * k') / γ)) by linarith)]
  · rw [← e]; exact Nat.mul_le_mul_left _ hd

def auxDef_13907 (C μ : ℕ) : ℕ := 2 * μ * aux_sym_4544 C + 1

lemma aux_sym_8350 {μ X k k' : ℕ} (aux_sym_3731 : 0 < μ) (aux_sym_5270 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * aux_sym_4544 C + 2) * μ ≤ X) : aux_sym_4544 C * k + 1 ≤ auxDef_13907 C μ * k' ∧
      auxDef_13907 C μ * k' + aux_sym_4544 C * k + 1 ≤ X * k' ∧
      auxDef_13907 C μ * (k' + 1) ≤ 2 * (2 * aux_sym_4544 C + 1) * (k + 1) := by
  unfold auxDef_13907
  generalize aux_sym_4544 C = c at *
  have aux_sym_6438 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ aux_sym_5270
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left c h2,
    Nat.mul_le_mul_right k' hX, Nat.mul_le_mul_left c (aux_sym_6438.trans h1)]

set_option maxHeartbeats 1000000 in
lemma aux_sym_217 (H : aux_sym_2901 x c c₂ C) (H' : AuxNs5263 x C C') (E : auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n)
    (c1 : 1 ≤ c) (aux_sym_822 : c ≤ x) (xC : x ≤ C) (h_step_13096 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (aux_sym_6612 : 0 < r)
    (aux_sym_3731 : 0 < μ) (hX : (4 * aux_sym_4544 C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀)
    (hw₀ : C' * (7 * T) ^ 5 ≤ w₀) (hT₀ : T ≤ w₀) (hΛ : aux_sym_6360 (x ^ l * w₀ * (x ^ r * (aux_sym_4544 C * T))) ≤ Λ)
    (hκ : κ * μ ≤ k₀) (h_step_9480 : n ≤ κ) (h_step_38926 : r * C + 1 ≤ κ)
    (h_step_28503 : auxDef_13907 C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    AuxNs345 V aux_sym_2504 T h i₀ i₁ K (aux_sym_4544 C) μ (3 * r) (32 * (2 * aux_sym_4544 C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * auxDef_13907 C μ * x ^ r * aux_sym_4544 C)) k₀ W₀ v₁ := by
  intro i W k hi hk h_step_33949 hW aux_sym_6589 hD
  have n0 := E.2.2.2.1
  have K0 := E.2.2.2.2.2.1
  have h_step_44833 := E.2.2.1
  have x0 : 0 < x := by omega
  have aux_sym_2857 := Nat.pow_le_pow_left aux_sym_822 r
  have h_step_21407 : 0 < c ^ r := pow_pos (by omega) r
  have aux_sym_10725 : 0 < c₂ ^ r := pow_pos (by omega) r
  have h_step_1995 : 60 ≤ aux_sym_4544 C := by unfold aux_sym_4544; omega
  have h_step_51036 : 0 < Λ := (aux_le_lem_3930 _).trans hΛ
  obtain ⟨k', hk'⟩ : ∃ k', k / μ = k' := ⟨_, rfl⟩
  rw [hk']
  have h_step_49709 : μ * k' ≤ k := hk' ▸ Nat.mul_div_le k μ
  have aux_sym_969 : k < μ * (k' + 1) := hk' ▸ Nat.lt_mul_div_succ k aux_sym_3731
  have h_step_50489 : κ ≤ k' := hk' ▸ (Nat.le_div_iff_mul_le aux_sym_3731).2 (by omega)
  have h_step_3248 : k' ≤ k := hk' ▸ Nat.div_le_self k μ
  have aux_sym_5270 : 0 < k' := by omega
  have hμ1 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ aux_sym_5270
  obtain ⟨L1, L2, aux_sym_6390⟩ := aux_sym_8350 (C := C) (X := x ^ r) aux_sym_3731 aux_sym_5270 h_step_49709 (by linarith) hX
  obtain ⟨w, h_step_36821, h_step_17377, h_step_52511, h_step_20801, hwc⟩ :=
    aux_le_lem_6463 (C := C) (r := r) n0 (by omega : n ≤ k') (by omega)
  set L := auxDef_13907 C μ with hL
  have h_step_43083 : 0 < L := by rw [hL]; unfold auxDef_13907; omega
  have h_step_31829 : 0 < x ^ l * w₀ := by have := Nat.le_mul_of_pos_left w₀ (pow_pos x0 l); omega
  obtain ⟨B, G, aux_sym_9577, aux_sym_4746, h_step_27821, h_step_43724, hG, aux_sym_4939, aux_sym_7803⟩ := aux_lem_31902 (γ := 4 * (x ^ l * w₀) * c₂ ^ r)
    (L := L) (Nat.mul_pos (by omega) aux_sym_10725) h_step_43083 (h_step_28503.trans (Nat.pow_le_pow_right (by norm_num) h_step_50489)) h_step_3248
  obtain ⟨R, hR⟩ : ∃ R, 8 * L * x ^ r * aux_sym_4544 C * aux_sym_10069 W k = R := ⟨_, rfl⟩
  rw [mul_assoc _ (8 * L * x ^ r * aux_sym_4544 C), hR] at hD ⊢
  have h_step_48636 : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k h_step_1995; omega
  have h_step_41654 : w ≤ aux_sym_4544 C * T := by have := Nat.mul_le_mul_left (aux_sym_4544 C) (h_step_3248.trans h_step_33949); omega
  have hv₀ : (C' + 1) * v₀ ≤ aux_sym_10069 W k := hv₁.trans aux_sym_6589
  have hvol : aux_sym_10069 W k ≤ W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) := by
    have := Nat.mul_le_mul_left W (Nat.mul_le_mul (h_step_48636.trans (Nat.mul_le_mul_left L h_step_20801))
      (show 2 ^ (2 * k) ≤ G * (4 * (x ^ l * w₀) * c₂ ^ r * B) by omega))
    unfold aux_sym_10069; linarith
  have h_step_22316 : W * L * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) * (x ^ r * w) ≤ R := by
    have := Nat.mul_le_mul_left (aux_sym_4544 C) (show k' ≤ k + 1 by omega)
    have := Nat.mul_le_mul_left (W * L * x ^ r)
      (Nat.mul_le_mul (show w ≤ aux_sym_4544 C * (k + 1) by omega) aux_sym_7803)
    rw [← hR]; unfold aux_sym_10069; linarith
  have aux_sym_4074 : x ^ r * w + 4 * k' + (2 * k + 3) ≤ 2 * (x ^ r * w) := by
    have := Nat.mul_le_mul_left (x ^ r) h_step_20801; have := Nat.mul_le_mul_right k h_step_1995; omega
  have aux_sym_5944 : c₂ ^ r * G * (2 * B) ≤ 4 * 2 ^ (2 * k) := by
    linarith [Nat.mul_le_mul_left (c₂ ^ r * G * B) (show 1 ≤ x ^ l * w₀ by omega)]
  have h_step_21241 : 2 ^ (2 * k + 3) = 8 * 2 ^ (2 * k) := by rw [pow_add]; ring
  have h_step_33834 := Nat.le_mul_of_pos_right (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) h_step_51036
  have hXC : C ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_left C aux_sym_6612; omega
  have h_step_9888 : 2 * C' ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_right (2 * C') (show 0 < l by omega); omega
  have h_step_31245 := Nat.mul_le_mul_right v₀ (show C' ≤ C' + 1 by omega)
  have hxv := Nat.le_mul_of_pos_left (W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)))
    (pow_pos x0 r)
  have h_step_45356 := Nat.mul_le_mul_left (8 * (W * L * aux_sym_4544 C * 2 ^ (2 * k)))
    (Nat.mul_le_mul aux_sym_2857 (show k' ≤ k + 1 by omega))
  have h_step_20334 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k' ≤ 4 * k' by omega)
  have h_step_20833 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k + 3 ≤ 3 * T by omega)
  have hsA := Nat.mul_le_mul_left (10 ^ 8 * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀)))
    (Nat.mul_le_mul (show L + 1 ≤ 2 * L by omega) aux_sym_4074)
  have h_step_43564 := Nat.mul_le_mul_left (10 * L * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀))) aux_sym_4074
  have e1 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (k' + 1) =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (k' + 1)) := by rw [← hG]; ring
  have e2 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (aux_sym_4544 C * k') =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (aux_sym_4544 C * k')) := by rw [← hG]; ring
  have hle (q : AuxNs6451) : q.Le q := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨c ^ r * (W * L * G), ?_, ?_, ?_, fun p hp aux_sym_8115 => ?_⟩
  · linarith [Nat.le_mul_of_pos_left (W * L * G) h_step_21407,
      Nat.le_mul_of_pos_right W (Nat.mul_pos h_step_43083 aux_sym_4746)]
  · have := Nat.le_mul_of_pos_left (L * (k' + 1)) h_step_21407
    have := Nat.mul_le_mul_left L (show k' ≤ k' + 1 by omega)
    have := Nat.mul_le_mul_left (W * 2 ^ (2 * k))
      (show k + 1 ≤ 8 * (c ^ r * (L * (k' + 1))) by omega)
    unfold aux_sym_10069; rw [e1]; linarith
  · have := Nat.mul_le_mul_left (16 * c ^ r * (W * 2 ^ (2 * k))) aux_sym_6390
    unfold aux_sym_10069; rw [e1]; linarith
  have S := aux_lem_27404 H E c1 aux_sym_822 xC h_step_13096 (U := W * L * G) (N := 2 * (2 * B * (x ^ l * w₀))) h_step_36821 h_step_17377
    h_step_52511 hwc hi (by omega) (by linarith)
    (by linarith [Nat.le_mul_of_pos_right W (Nat.mul_pos h_step_43083 aux_sym_4746)])
    (by linarith [Nat.mul_le_mul aux_sym_9577 (hT₀.trans (Nat.le_mul_of_pos_left w₀ (pow_pos x0 l)))])
    (by have := Nat.le_mul_of_pos_left v₀ (Nat.succ_pos C'); linarith)
    (by linarith) (by rw [e2, ← hR]; unfold aux_sym_10069; linarith)
    ((Nat.mul_le_mul_right R hXC).trans hD)
    ((aux_le_lem_1915 ((Nat.mul_le_mul_left _ h_step_41654).trans (Nat.le_mul_of_pos_left _ h_step_31829))).trans hΛ) aux_sym_8115
  have aux_sym_5701 := of_log_lem_4 H' E (i := i + (p.aux_sym_2 + 3 * r)) (W := W * L)
    (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * (x ^ r * w)) (R := R) (by omega) (by omega) hl (by positivity)
    (by omega) (by omega) x0 (hn.mul_right _)
    (hw₀.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos x0 r) (by omega))))
    (hW₂.trans (hW.trans (Nat.le_mul_of_pos_right W h_step_43083))) (by linarith) (by linarith)
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right R h_step_9888).trans hD))
    ((aux_le_lem_1915 ((mul_assoc _ _ _).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_step_41654)))).trans hΛ)
  have Rx := aux_lem_7050 (G := c₂ ^ r * G) (β := x ^ l * w₀) (L := L) (B := B) (n := 2 * B) (d := k')
    (τ₁ := 4 * k') (τ₂ := 2 * k + 3) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (b := x ^ r * w)
    (b' := aux_sym_4544 C * k) (N := 2 ^ (2 * k)) (W := W) (p := p + aux_sym_6869 K (3 * r) ((r * C + 2) * Λ * R))
    (q := aux_sym_6869 K (3 * l) (2 * C' * l * Λ * R)) (Nat.mul_pos aux_sym_10725 aux_sym_4746) h_step_31829 aux_sym_9577 (by linarith) L1
    (L2.trans (Nat.mul_le_mul_left _ h_step_20801)) (by omega)
    (by linarith [Nat.mul_le_mul_left (4 * B * (x ^ l * w₀)) aux_sym_10725, Nat.zero_le (B * (x ^ l * w₀))])
    (aux_sym_5944.trans (by rw [h_step_21241]; omega))
    (by linarith) (by linarith)
    (aux_sym_207.mono S (hle _) (aux_lem_27978 E.1 hi (by simp only [aux_eq_lem_4027, aux_sym_6869]; omega))
      (le_of_eq (by ring)) le_rfl le_rfl le_rfl)
    (aux_sym_207.mono aux_sym_5701 (hle _) (aux_lem_27978 E.1 (by simp only [aux_eq_lem_4027, aux_sym_6869]; omega)
      (by simp only [aux_eq_lem_4027, aux_sym_6869]; omega))
      le_rfl (le_of_eq (by ring)) le_rfl (mul_assoc _ _ _).le)
    (aux_lem_27978 E.1 hi (by simp only [aux_eq_lem_4027, aux_sym_6869]; omega))
  refine aux_sym_5273.mono Rx ?_ (aux_lem_27978 E.1 hi (by simp only [aux_eq_lem_4027, aux_sym_6869]; omega)) le_rfl le_rfl le_rfl
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos K0 h_step_51036)
  simp only [AuxNs6451.Le, aux_eq_lem_4027, aux_eq_lem_7509, aux_eq_lem_9949, aux_eq_lem_12692, aux_eq_lem_14578, aux_sym_6869]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [Nat.zero_le (Λ * R)]

end AuxNs1489
end
end aux_sym_4249.AuxNs385

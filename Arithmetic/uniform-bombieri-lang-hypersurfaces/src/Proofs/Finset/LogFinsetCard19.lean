module

public import Proofs.Finset.LogFinsetCardLe10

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
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧ G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧
      4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧ G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 8 = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
  have h1 : L * 2 ^ k' ≤ 2 ^ (2 * k') / γ := by
    rw [Nat.le_div_iff_mul_le h_step_18614, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2 ^ (2 * k')) γ
  have h3 := Nat.lt_mul_div_succ (2 ^ (2 * k')) h_step_18614
  have aux_sym_9577 : 0 < 2 ^ (2 * k') / γ := lt_of_lt_of_le (by positivity) h1
  generalize 2 ^ (2 * k') / γ = B at *
  have h4 : 2 ^ (2 * k') ≤ 2 * (γ * B) := by nlinarith
  refine ⟨B, _, aux_sym_9577, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3)) h4
  rw [e, mul_left_comm] at this
  omega

def auxDef_13907 (C μ : ℕ) : ℕ := 2 * μ * aux_sym_4544 C + 1

lemma aux_sym_8350 {μ X k k' : ℕ} (aux_sym_3731 : 0 < μ) (aux_sym_5270 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * aux_sym_4544 C + 2) * μ ≤ X) : aux_sym_4544 C * k + 1 ≤ auxDef_13907 C μ * k' ∧ auxDef_13907 C μ * k' + aux_sym_4544 C * k + 1 ≤ X * k' ∧
      auxDef_13907 C μ * (k' + 1) ≤ 2 * (2 * aux_sym_4544 C + 1) * (k + 1) := by
  have a1 := Nat.mul_le_mul_left (aux_sym_4544 C) h2
  have a2 := Nat.mul_le_mul_left (aux_sym_4544 C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have aux_sym_6438 : k' ≤ μ * k' := Nat.le_mul_of_pos_left _ aux_sym_3731
  have aux_sym_6135 : auxDef_13907 C μ * (k' + 1) ≤ auxDef_13907 C μ * (2 * k') := Nat.mul_le_mul_left _ (by omega)
  rw [auxDef_13907] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma aux_sym_217 (H : aux_sym_2901 x c c₂ C) (H' : AuxNs5263 x C C') (E : auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (aux_sym_822 : c ≤ x)
    (xC : x ≤ C) (h_step_13096 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (aux_sym_6612 : 0 < r) (aux_sym_3731 : 0 < μ)
    (hX : (4 * aux_sym_4544 C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀) (hw₀ : C' * (7 * T) ^ 5 ≤ w₀)
    (hT₀ : T ≤ w₀) (hΛ : aux_sym_6360 (x ^ l * w₀ * (x ^ r * (aux_sym_4544 C * T))) ≤ Λ) (hκ : κ * μ ≤ k₀) (h_step_9480 : n ≤ κ)
    (h_step_38926 : r * C + 1 ≤ κ) (h_step_28503 : auxDef_13907 C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    AuxNs345 V aux_sym_2504 T h i₀ i₁ K (aux_sym_4544 C) μ (3 * r) (32 * (2 * aux_sym_4544 C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * auxDef_13907 C μ * x ^ r * aux_sym_4544 C)) k₀ W₀ v₁ := by
  intro i W k hi hk h_step_33949 hW aux_sym_6589 hD
  have aux_sym_7725 : 10 ^ 8 ≤ T := E.2.2.1
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have x1 : 1 ≤ x := c1.trans aux_sym_822
  have h_step_51036 : 1 ≤ Λ := (aux_le_lem_3930 _).trans hΛ
  have h_step_1995 : 60 ≤ aux_sym_4544 C := Nat.le_add_left _ _
  have h_step_46194 : κ ≤ k / μ := (Nat.le_div_iff_mul_le aux_sym_3731).2 (by omega)
  have aux_sym_5336 := Nat.mul_div_le k μ
  have aux_sym_1630 := Nat.lt_mul_div_succ k aux_sym_3731
  generalize k / μ = k' at *
  have aux_sym_5270 : 0 < k' := by omega
  have aux_sym_5555 : k ≤ 2 * μ * k' := by linarith [Nat.mul_le_mul_left μ aux_sym_5270]
  have aux_sym_3657 : k' ≤ k := (Nat.le_mul_of_pos_left _ aux_sym_3731).trans aux_sym_5336
  obtain ⟨l1, aux_sym_1247, aux_sym_2187⟩ := aux_sym_8350 aux_sym_3731 aux_sym_5270 aux_sym_5336 aux_sym_5555 hX
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩ := aux_le_lem_6463 (C := C) (r := r) E.2.2.2.1 (h_step_9480.trans h_step_46194) (h_step_38926.trans h_step_46194)
  have h_step_43083 : 0 < auxDef_13907 C μ := Nat.succ_pos _
  generalize auxDef_13907 C μ = L at *
  have h_step_39644 : 0 < w₀ := by omega
  have h_step_22512 : T ≤ x ^ l * w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩ : ∃ β, β = x ^ l * w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ h_step_28503 h_step_22512
  have h_step_31829 : 0 < β := by omega
  obtain ⟨B, G, aux_sym_9577, aux_sym_4746, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := aux_lem_31902 (by positivity) h_step_43083
    (h_step_28503.trans (Nat.pow_le_pow_right two_pos h_step_46194)) aux_sym_3657
  obtain ⟨g, hg⟩ : ∃ g, g = c₂ ^ r * G * (2 * B) * β := ⟨_, rfl⟩
  rw [show G * (4 * β * c₂ ^ r * B) = 2 * g by rw [hg]; ring] at aux_sym_10718 aux_sym_1654
  obtain ⟨b, hb⟩ : ∃ b, b = x ^ r * w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * L * x ^ r * aux_sym_4544 C * aux_sym_10069 W k := ⟨_, rfl⟩
  rw [mul_assoc (_ * Λ) _ (aux_sym_10069 W k), ← hR] at hD ⊢
  have aux_sym_2875 : w ≤ aux_sym_4544 C * k := le_trans (by omega) (Nat.mul_le_mul_left _ aux_sym_3657)
  have aux_sym_8407 : L * k' + aux_sym_4544 C * k + 1 ≤ b := aux_sym_1247.trans (hb ▸ Nat.mul_le_mul_left _ aux_sym_4648)
  have aux_sym_6691 : w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have aux_sym_5404 : b ≤ x ^ r * (aux_sym_4544 C * T) := by rw [hb]; gcongr; exact aux_sym_2875.trans (by gcongr)
  have aux_sym_9087 : b + 4 * k' + (2 * k + 3) ≤ 2 * b := by have := Nat.mul_le_mul_right k h_step_1995; omega
  have aux_sym_3490 : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k h_step_1995; omega
  have aux_sym_6736 : W * L * (2 * g) * b ≤ R :=
    calc W * L * (2 * g) * b ≤ W * L * (8 * 2 ^ (2 * k)) * (x ^ r * (aux_sym_4544 C * (k + 1))) := by
          rw [hb]; gcongr; exact aux_sym_2875.trans (by gcongr; omega)
      _ = R := by rw [hR, aux_sym_10069]; ring
  have aux_sym_7689 : aux_sym_10069 W k ≤ W * L * (2 * g) * w :=
    calc aux_sym_10069 W k = W * 2 ^ (2 * k) * (k + 1) := rfl
      _ ≤ W * (2 * g) * (L * w) := by
          gcongr
          · omega
          · exact aux_sym_3490.trans (Nat.mul_le_mul_left _ aux_sym_4648)
      _ = _ := by ring
  have e0 : c ^ r * (W * L * G) * 2 ^ (2 * k') = c ^ r * (W * L) * (8 * 2 ^ (2 * k)) := by rw [← aux_sym_8244]; ring
  have aux_sym_4211 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (aux_sym_4544 C * k') ≤ R :=
    calc _ ≤ x ^ r * (W * L) * (8 * 2 ^ (2 * k)) * (aux_sym_4544 C * (k + 1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, aux_sym_10069]; ring
  have h_step_17236 : R ≤ Λ * R := Nat.le_mul_of_pos_left _ h_step_51036
  have aux_sym_2901 : W ≤ W * L := Nat.le_mul_of_pos_right _ h_step_43083
  have h_step_891 : W ≤ W * L * G := aux_sym_2901.trans (Nat.le_mul_of_pos_right _ aux_sym_4746)
  refine ⟨c ^ r * (W * L * G), h_step_891.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp aux_sym_8115 => ?_⟩
  · calc aux_sym_10069 W k = 1 * W * (1 * 2 ^ (2 * k)) * (k + 1) := by rw [aux_sym_10069]; ring
      _ ≤ c ^ r * W * (8 * 2 ^ (2 * k)) * (L * (k' + 1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact aux_sym_3490.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [aux_sym_10069, e0]; ring
  · calc 2 * aux_sym_10069 (c ^ r * (W * L * G)) k' = 16 * c ^ r * (W * 2 ^ (2 * k)) * (L * (k' + 1)) := by rw [aux_sym_10069, e0]; ring
      _ ≤ 16 * c ^ r * (W * 2 ^ (2 * k)) * (2 * (2 * aux_sym_4544 C + 1) * (k + 1)) := by gcongr
      _ = _ := by rw [aux_sym_10069]; ring
  have aux_sym_1682 : (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * R =
      (r * C + 2) * Λ * R + 2 * C' * l * Λ * R + 3 * 10 ^ 8 * (Λ * R) := by ring
  have e1 : c₂ ^ r * (W * L * G) * (2 * (2 * B * β)) = W * L * (2 * g) := by rw [hg]; ring
  have e2 : W * L * (2 * (c₂ ^ r * G * (2 * B))) * (x ^ l * (w₀ * b)) = W * L * (2 * g) * b := by rw [hg, hβ]; ring
  have aux_sym_7858 : x ^ l * (w₀ * b) = β * b := by rw [hβ]; ring
  have aux_sym_755 : c₂ ^ r * (2 * (2 * B * β)) = 4 * β * c₂ ^ r * B := by ring
  have aux_sym_4651 : c₂ ^ r * G * (2 * B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ h_step_31829
  have aux_sym_421 : 2 * g ≤ 2 ^ (2 * k + 3) := by rw [pow_add]; omega
  have aux_sym_9160 : 2 * (2 * B * β) ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (aux_sym_755 ▸ g2)
  have v1 : (C' + 1) * v₀ ≤ W * L * (2 * g) * w := hv₁.trans (aux_sym_6589.trans aux_sym_7689)
  have aux_sym_3389 : 0 < b := by omega
  have h_step_5298 : aux_sym_6360 (β * b) ≤ Λ := (aux_le_lem_1915 (Nat.mul_le_mul_left _ aux_sym_5404)).trans hΛ
  have v2 : v₀ ≤ (C' + 1) * v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3 : C' * v₀ ≤ (C' + 1) * v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1 : C * R ≤ (r * C + 2) * Λ * R :=
    calc C * R = (1 * C + 0) * 1 * R := by ring
      _ ≤ _ := by gcongr <;> omega
  have aux_sym_1183 : C' * (2 * R) ≤ 2 * C' * l * Λ * R :=
    calc C' * (2 * R) = 2 * C' * 1 * 1 * R := by ring
      _ ≤ _ := by gcongr; omega
  have aux_sym_6445 : β ≤ 2 * B * β := Nat.le_mul_of_pos_left _ (by omega)
  have AuxStruct50 := aux_lem_27404 H E c1 aux_sym_822 xC h_step_13096 (U := W * L * G) (N := 2 * (2 * B * β)) (R := R) (Λ := Λ) aux_sym_3055 aux_sym_2416 aux_sym_9490 h_step_39768 hi
    (by omega) (aux_sym_755 ▸ g2) (hW₁.trans (hW.trans h_step_891)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact aux_sym_6736)
    aux_sym_4211 (by omega)
    (hb ▸ (aux_le_lem_1915 (Nat.le_mul_of_pos_left _ h_step_31829)).trans h_step_5298) aux_sym_8115
  have aux_sym_9070 := of_log_lem_4 H' E (i := i + (p.aux_sym_2 + 3 * r)) (W := W * L) (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ aux_sym_3389)) (hW₂.trans (hW.trans aux_sym_2901))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ aux_sym_6691))) (e2 ▸ aux_sym_6736) (by omega) (aux_sym_7858 ▸ h_step_5298)
  rw [aux_sym_7858] at aux_sym_9070
  rw [← hb, show c₂ ^ r * (W * L * G) = W * (L * (c₂ ^ r * G)) by ring] at AuxStruct50
  have aux_sym_10325 := aux_lem_7050 (N := 2 ^ (2 * k)) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (by positivity) h_step_31829 aux_sym_9577
    (by have : 2 * (c₂ ^ r * G * B * β) = g := by rw [hg]; ring
        omega) l1 aux_sym_8407 (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)))
    (by omega)
    (calc _ ≤ 10 ^ 8 * (2 * L) * W * g * (2 * b) := by rw [← hg]; gcongr; omega
      _ = 2 * 10 ^ 8 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10 * L * W * g * (2 * b) := by rw [← hg]; gcongr
      _ = 10 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr) AuxStruct50 aux_sym_9070 (aux_lem_27978 E.1 hi (by simp only [aux_eq_lem_4027, aux_sym_6869]; omega))
  refine aux_sym_5273.mono aux_sym_10325 ?_ (aux_lem_27978 E.1 hi (by simp only [aux_eq_lem_4027, aux_sym_6869]; omega)) le_rfl le_rfl le_rfl
  have aux_sym_8642 : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  simp only [AuxNs6451.Le, aux_eq_lem_4027, aux_eq_lem_7509, aux_eq_lem_9949, aux_eq_lem_12692, aux_eq_lem_14578, aux_sym_6869, aux_sym_1682, mul_add K, mul_left_comm K (3 * 10 ^ 8)]
  omega

end AuxNs1489
end
end aux_sym_4249.AuxNs385

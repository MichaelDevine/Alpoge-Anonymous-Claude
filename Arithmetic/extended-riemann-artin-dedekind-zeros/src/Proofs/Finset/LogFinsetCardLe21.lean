module
public import Proofs.Finset.FinsetCard35
public import Proofs.Finset.LogFinsetCardLt4

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5106
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
noncomputable section

lemma aux_le_lem_3291 {x c c₂ C η k W G w v : ℕ} (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂) (hC : c₂ ≤ 2 ^ C)
    (hG : c₂ ≤ G) (hw : 0 < w) (hη : 2 * η ≤ k + 1) (hW : W * 2 ^ k * (x * w) ≤ v) (aux_sym_6589 : G * 2 ^ η * (x * w) ≤ v) :
    ∃ W₁ W' k', W * (2 * 2 ^ η) ≤ W₁ ∧ G ≤ W₁ ∧ x * (W₁ * (3 * 2 ^ η) * w) ≤ 12 * v ∧
      v ≤ x * (W₁ * (3 * 2 ^ η) * w) ∧ c * W₁ ≤ c₂ * W' ∧ c₂ * (3 * 2 ^ η) ≤ 2 ^ k' ∧ k' ≤ η + 2 + C ∧
      W' * 2 ^ k' * w ≤ v := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ η * (x * w) := ⟨_, rfl⟩
  have hx0 : 0 < x := by omega
  have hD0 : 0 < D := by rw [hD]; positivity
  have h1 : 4 * v / D * D ≤ 4 * v := Nat.div_mul_le_self _ _
  have h2 : 4 * v < 4 * v / D * D + D := Nat.lt_div_mul_add hD0
  have h_step_22868 : G * D ≤ v := by rw [hD]; calc G * (2 ^ η * (x * w)) = G * 2 ^ η * (x * w) := by ring
    _ ≤ v := aux_sym_6589
  have h_step_18235 : G ≤ 4 * v / D := (Nat.le_div_iff_mul_le hD0).2 (by linarith)
  have h_step_22869 : c₂ ≤ c * (4 * v / D) := by nlinarith
  have aux_sym_446 : c₂ ≤ 2 ^ Nat.clog 2 c₂ := Nat.le_pow_clog (by norm_num) c₂
  have h_step_8237 : 2 ^ Nat.clog 2 c₂ ≤ 2 * c₂ := log_le_lem_329 h0
  have hW' : (c * (4 * v / D) / c₂ + 1) * c₂ ≤ 2 * (c * (4 * v / D)) := by
    have := Nat.div_mul_le_self (c * (4 * v / D)) c₂
    rw [add_mul, one_mul]; linarith
  have aux_sym_7858 : ∀ W₁, x * (W₁ * (3 * 2 ^ η) * w) = 3 * (W₁ * D) := fun W₁ => by rw [hD]; ring
  refine ⟨4 * v / D, c * (4 * v / D) / c₂ + 1, η + 2 + Nat.clog 2 c₂, ?_, h_step_18235, ?_, ?_,
    (Nat.lt_mul_div_succ _ h0).le, ?_, ?_, ?_⟩
  · refine (Nat.le_div_iff_mul_le hD0).2 ?_
    have hk : 2 ^ η * 2 ^ η ≤ 2 * 2 ^ k := by
      rw [← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc W * (2 * 2 ^ η) * D = 2 * (2 ^ η * 2 ^ η) * (W * (x * w)) := by rw [hD]; ring
      _ ≤ 2 * (2 * 2 ^ k) * (W * (x * w)) := by gcongr
      _ = 4 * (W * 2 ^ k * (x * w)) := by ring
      _ ≤ 4 * v := by linarith
  · rw [aux_sym_7858]; linarith
  · have h_step_38058 : D ≤ v := le_trans (Nat.le_mul_of_pos_left D (by omega)) h_step_22868
    rw [aux_sym_7858]; linarith
  · calc c₂ * (3 * 2 ^ η) ≤ 2 ^ Nat.clog 2 c₂ * (4 * 2 ^ η) := Nat.mul_le_mul aux_sym_446 (by omega)
      _ = 2 ^ (η + 2 + Nat.clog 2 c₂) := by rw [pow_add, pow_add]; ring
  · have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 hC; omega
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < x by omega)
    calc x * ((c * (4 * v / D) / c₂ + 1) * 2 ^ (η + 2 + Nat.clog 2 c₂) * w)
        = 4 * ((c * (4 * v / D) / c₂ + 1) * 2 ^ Nat.clog 2 c₂) * D := by rw [hD, pow_add, pow_add]; ring
      _ ≤ 4 * ((c * (4 * v / D) / c₂ + 1) * (2 * c₂)) * D := by gcongr
      _ = 8 * ((c * (4 * v / D) / c₂ + 1) * c₂) * D := by ring
      _ ≤ 8 * (2 * (c * (4 * v / D))) * D := by gcongr
      _ = 16 * c * (4 * v / D * D) := by ring
      _ ≤ 16 * c * (4 * v) := by gcongr
      _ = 64 * c * v := by ring
      _ ≤ x * v := by gcongr

variable {x c c₂ C : ℕ} {V : Val} {aux_sym_2504 : Frame} {T h i₀ i₁ v₀ K n v M : ℕ}

lemma aux_sym_217 (H : aux_sym_2901 x c c₂ C) (E : auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂)
    (hC : c₂ ≤ 2 ^ C) (hv₀ : x * v₀ ≤ v) (hT : C * v ≤ 2 ^ T) {i W N k η τ w : ℕ} {p : AuxNs6451} (hi : i₀ ≤ i)
    (hi' : i + (3 + p.aux_sym_2) ≤ i₁) (hN : N ≤ 2 ^ k) (hk : k ≤ 2 * η) (hη : 2 * η ≤ k + 1) (hτ : (τ + η + 1) ^ 5 ≤ w)
    (hτ' : C * (2 * (η + 2) + 1) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w) (hW : W * 2 ^ k * (x * w) ≤ v)
    (aux_sym_6589 : 2 ^ (T / 2 + C) * 2 ^ η * (x * w) ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * aux_sym_6360 w) ≤ M)
    (next : ∀ W' k', k' ≤ η + 2 + C → W' * 2 ^ k' * w ≤ v → aux_sym_207 aux_sym_2504 T h (i + 3) p W' (2 ^ k') (2 * (η + 2) + C) w) :
    aux_sym_207 aux_sym_2504 T h i (⟨3, M, M, 0, 12 * v⟩ + p) W N τ (x * w) := by
  have ⟨hF, _, h_step_44833, _, h_step_29166, hK, _⟩ := E
  have hw0 : 0 < w := by omega
  have hx0 : 0 < x := by omega
  have hlg := aux_lt_lem_1002 w
  obtain ⟨W₁, W', k', h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ :=
    aux_le_lem_3291 (G := 2 ^ (T / 2 + C)) hx hc h0 hC
      (le_trans hC (Nat.pow_le_pow_right (by norm_num) (by omega))) hw0 hη hW aux_sym_6589
  have hv₁ : W₁ * (3 * 2 ^ η) * w ≤ v := by
    have : 64 * (W₁ * (3 * 2 ^ η) * w) ≤ x * (W₁ * (3 * 2 ^ η) * w) := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hS := H V aux_sym_2504 T h i₀ i₁ v₀ K n E i W₁ W' (3 * 2 ^ η) (η + 2) (2 * (η + 2)) w p hi (by omega)
    (by rw [pow_add]; omega) le_rfl hτ' hn (by omega) h2
    (calc C * (W₁ * (3 * 2 ^ η)) ≤ C * (W₁ * (3 * 2 ^ η) * w) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hw0)
      _ ≤ C * v := Nat.mul_le_mul_left _ hv₁
      _ ≤ 2 ^ T := hT)
    (le_trans (by omega) (Nat.le_mul_of_pos_left w (by positivity)))
    (Nat.le_of_mul_le_mul_left (le_trans hv₀ h4) hx0) h5 (aux_lem_1040 (next W' k' h7 h_step_21241) le_rfl aux_sym_10106 le_rfl le_rfl)
  have aux_sym_5406 : 2 ^ (2 * η) ≤ 2 * 2 ^ k := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hη
  have hC' := aux_lem_17872 (m := 2 * v) (le_trans hN (Nat.pow_le_pow_right (by norm_num) hk))
    (le_trans hτ (Nat.le_mul_of_pos_left w hx0))
    (calc W * 2 ^ (2 * η) * (x * w) ≤ W * (2 * 2 ^ k) * (x * w) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ aux_sym_5406)
      _ = 2 * (W * 2 ^ k * (x * w)) := by ring
      _ ≤ 2 * v := by omega)
    (aux_lem_1040 hS h1 le_rfl (by omega) le_rfl)
  refine aux_lem_25252 hC' ?_ (hF.aux_sym_60 hi (by omega) hi')
  have hA : C * K * (W₁ * (3 * 2 ^ η) * w) * aux_sym_6360 w ≤ C * (K * v * aux_sym_6360 w) := by
    calc C * K * (W₁ * (3 * 2 ^ η) * w) * aux_sym_6360 w = C * (K * (W₁ * (3 * 2 ^ η) * w) * aux_sym_6360 w) := by ring
      _ ≤ C * (K * v * aux_sym_6360 w) := by gcongr
  have hB : v ≤ K * v * aux_sym_6360 w := by
    calc v = 1 * v * 1 := by ring
      _ ≤ K * v * aux_sym_6360 w := by gcongr <;> omega
  rw [add_mul] at hM
  refine ⟨by show 3 + p.aux_sym_2 + 0 ≤ 3 + p.aux_sym_2; omega, ?_, ?_, by show 0 + p.α + 0 ≤ 0 + p.α; omega, ?_⟩
  · show C * K * (W₁ * (3 * 2 ^ η) * w) * aux_sym_6360 w + p.cm + 40 * (2 * v) ≤ M + p.cm
    linarith
  · show C * K * (W₁ * (3 * 2 ^ η) * w) * aux_sym_6360 w + p.s + (2 * 10 ^ 15 * (2 * v) + 40 * (2 * v)) ≤ M + p.s
    linarith
  · show x * (W₁ * (3 * 2 ^ η) * w) + p.S + 0 ≤ 12 * v + p.S
    linarith

lemma aux_lem_11 (H : aux_sym_2901 x c c₂ C) (E : auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂)
    (hC : c₂ ≤ 2 ^ C) (hv₀ : x * v₀ ≤ v) (hT : C * v ≤ 2 ^ T) {B R w u : ℕ} (hB : 2 * C + 5 ≤ B) (hR : 2 * B ≤ R)
    (h_step_38055 : (R + 2 * B + 4) ^ 5 ≤ w) (h_step_32377 : C * (B + 6) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w)
    (aux_sym_6589 : 2 ^ (T / 2 + C) * 2 ^ B * u ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * aux_sym_6360 u) ≤ M)
    (hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ M) (l : ℕ) :
    ∀ i W N k τ, i₀ ≤ i → i + 3 * l ≤ i₁ → N ≤ 2 ^ k → k ≤ 2 ^ l + 2 * C + 5 → k ≤ B → τ ≤ R → x ^ l * w ≤ u →
      W * 2 ^ k * (x ^ l * w) ≤ v → aux_sym_207 aux_sym_2504 T h i ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ W N τ (x ^ l * w) := by
  have hF := E.1
  have hx0 : 0 < x := by omega
  have h_step_45356 : R + 2 * B + 4 ≤ w := le_trans (Nat.le_self_pow (by norm_num) _) h_step_38055
  induction l with
  | zero =>
    intro i W N k τ hi hi' hN hk h_step_50299 hτ hu h_step_7449
    simp only [pow_zero, one_mul] at hu h_step_7449 hk ⊢
    have h_step_31419 : W * N * w ≤ v := le_trans (by gcongr) h_step_7449
    have aux_sym_6640 : k + 1 ≤ 2 * C + 7 := by omega
    refine aux_lem_25252 (aux_lem_21600 (k := k) (b := 2 * w) hN (by omega)) ?_
      (hF.aux_sym_60 hi (by omega) (by show i + 3 * 0 ≤ i₁; omega))
    refine ⟨by show 0 ≤ 3 * 0; omega, by show 0 ≤ (0 + 1) * M; omega, ?_, le_rfl, by show 0 ≤ 12 * 0 * v; omega⟩
    show W * (1002 * (N * (2 * w) * (k + 1) ^ 2)) ≤ (0 + 1) * M
    calc W * (1002 * (N * (2 * w) * (k + 1) ^ 2)) = 2004 * ((W * N * w) * (k + 1) ^ 2) := by ring
      _ ≤ 2004 * (v * (2 * C + 7) ^ 2) := by gcongr
      _ = 2004 * (2 * C + 7) ^ 2 * v := by ring
      _ ≤ M := hM'
      _ = (0 + 1) * M := by ring
  | succ l ih =>
    intro i W N k τ hi hi' hN hk h_step_50299 hτ hu h_step_7449
    have hw1 : w ≤ x ^ l * w := Nat.le_mul_of_pos_left w (by positivity)
    have hxl : x ^ l * w ≤ x ^ (l + 1) * w :=
      Nat.mul_le_mul_right w (Nat.pow_le_pow_right hx0 (Nat.le_succ l))
    have hxu : x * (x ^ l * w) ≤ u := by rw [← mul_assoc, ← pow_succ']; exact hu
    have aux_sym_7039 : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
    have e : (⟨3 * (l + 1), (l + 1 + 1) * M, (l + 1 + 1) * M, 0, 12 * (l + 1) * v⟩ : AuxNs6451) =
        ⟨3, M, M, 0, 12 * v⟩ + ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ := by
      show _ = AuxNs6451.mk (3 + 3 * l) (M + (l + 1) * M) (M + (l + 1) * M) (0 + 0) (12 * v + 12 * l * v)
      congr 1 <;> ring
    rw [e, show x ^ (l + 1) * w = x * (x ^ l * w) by ring]
    refine aux_sym_217 (η := (k + 1) / 2) H E hx hc h0 hC hv₀ hT hi (by show i + (3 + 3 * l) ≤ i₁; omega) hN
      (by omega) (by omega) ?_ ?_ (Dvd.dvd.mul_left hn _) (le_trans hw hw1)
      (by rw [← mul_assoc x, ← pow_succ']; exact h_step_7449) ?_
      (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (aux_le_lem_1915 (le_trans hxl hu)))) hM) ?_
    · calc (τ + (k + 1) / 2 + 1) ^ 5 ≤ (R + 2 * B + 4) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ ≤ w := h_step_38055
        _ ≤ x ^ l * w := hw1
    · exact le_trans (Nat.mul_le_mul_left C (by omega)) (le_trans h_step_32377 hw1)
    · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) hxu) aux_sym_6589
    · intro W' k' hk' hW'
      exact ih (i + 3) W' (2 ^ k') k' (2 * ((k + 1) / 2 + 2) + C) (by omega) (by omega) le_rfl (by omega)
        (by omega) (by omega) (le_trans hxl hu) hW'

end
end aux_sym_4249.AuxNs385.AuxNs5106

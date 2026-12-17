module

public import Proofs.Finset.LogFinsetCard16
public import Proofs.Finset.FinsetCard14
import Proofs.Finset.LogFinsetCardLe13

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def AuxNs397 (e x C C' : ℕ) : Prop := ∀ (V : Val) (aux_sym_2504 : Frame) (T h i₀ i₁ v₀ K n : ℕ), auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z → (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v → 2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    aux_sym_5273 aux_sym_2504 T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩ W (2 ^ (2 * k)) k

open AuxNs1489 in
theorem aux_decl_403 {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C)
    (h5 : 2 ≤ c₂) (H : aux_sym_2901 x c c₂ C) (H' : AuxNs5263 x C C') : ∃ C'', AuxNs397 e x C C'' := by
  have aux_sym_822 : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  have h_step_1995 : 60 ≤ aux_sym_4544 C := Nat.le_add_left _ _
  obtain ⟨r, μ, aux_sym_6612, μ2, hX, hA⟩ := aux_lem_4793 (32 * (2 * aux_sym_4544 C + 1)) (4 * aux_sym_4544 C + 2) (by omega) (by omega)
    (h1.trans aux_sym_822) h2
  obtain ⟨A, eA⟩ : ∃ A, A = 32 * (2 * aux_sym_4544 C + 1) * c ^ r := ⟨_, rfl⟩
  obtain ⟨aux_sym_8111, eβ⟩ : ∃ g, g = 2 * x + (C' + 1) + 11 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = r * C + 1 + (auxDef_13907 C μ * 4 * c₂ ^ r + aux_sym_8111) := ⟨_, rfl⟩
  obtain ⟨D₁, h_step_47488⟩ : ∃ D₁, D₁ = 8 * auxDef_13907 C μ * x ^ r * aux_sym_4544 C := ⟨_, rfl⟩
  obtain ⟨δ, h_step_18751⟩ : ∃ δ, δ = (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * (aux_sym_8111 + (x ^ r * aux_sym_4544 C + 1) + 1) ^ 3 * D₁ := ⟨_, rfl⟩
  obtain ⟨C'', aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ : ∃ C'', γ * μ ≤ C'' ∧ A ≤ C'' ∧ δ + 4 ≤ C'' ∧ 3 * r + 6 + 2 ≤ C'' ∧
      2 * (C' + 1) ≤ C'' ∧ C ≤ C'' := ⟨γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C, by omega⟩
  refine ⟨C'', fun V aux_sym_2504 T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hi' hk hz h_step_30659 aux_sym_6910 hk₀ hv1 aux_sym_3543 h_step_38136 h_step_4784 => ?_⟩
  have aux_sym_7725 : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have A2 : 2 ≤ A := eA ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨l, el⟩ : ∃ l, l = Nat.log 2 T + 2 := ⟨_, rfl⟩
  rw [← el] at aux_sym_6910 hk₀
  have aux_sym_2187 : 3 ≤ l := by have := Nat.log_pos one_lt_two (show 2 ≤ T by omega); omega
  have hT : T ≤ 2 ^ l := (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have aux_sym_5243 : ∀ a, a ≤ C'' → l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans aux_sym_6910
  have hβ := aux_le_lem_8959 (x := x) (a := C' + 1) aux_sym_2187 hT E.2.2.2.2.1
  rw [← eβ] at hβ
  have aux_sym_3055 : (C' + 1) * (7 * T) ^ 5 ≤ n * ((C' + 1) * (7 * T) ^ 5) := Nat.le_mul_of_pos_left _ n0
  have aux_sym_2416 : T ≤ (C' + 1) * (7 * T) ^ 5 :=
    (le_trans (by omega) (Nat.le_self_pow (by omega) (7 * T))).trans (Nat.le_mul_of_pos_left _ C'.succ_pos)
  have aux_sym_9490 : n ∣ n * ((C' + 1) * (7 * T) ^ 5) := dvd_mul_right _ _
  generalize n * ((C' + 1) * (7 * T) ^ 5) = w₀ at *
  have hΛ : aux_sym_6360 (x ^ (l + 1) * w₀ * (x ^ r * (aux_sym_4544 C * T))) ≤ (aux_sym_8111 + (x ^ r * aux_sym_4544 C + 1) + 1) ^ 3 * l ^ 3 := by
    refine aux_sym_5371 (by omega) ?_
    rw [add_mul, add_one_mul, pow_add 2, pow_add 2, ← mul_assoc (x ^ r)]
    gcongr
    exact aux_le_lem_470 (by omega) _
  have h_step_29649 : n + l ^ 2 ≤ γ * (n + l ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
  have h_step_34223 : γ * l ≤ γ * (n + l ^ 2) := Nat.mul_le_mul_left _ (le_add_left (Nat.le_self_pow two_ne_zero l))
  have h_step_965 : γ ≤ γ * l := Nat.le_mul_of_pos_right _ (by omega)
  have h_step_40104 : auxDef_13907 C μ * (4 * (x ^ (l + 1) * w₀) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = auxDef_13907 C μ * 4 * c₂ ^ r * (x ^ (l + 1) * w₀) := by ring
      _ ≤ 2 ^ (auxDef_13907 C μ * 4 * c₂ ^ r * l) * 2 ^ (aux_sym_8111 * l) := Nat.mul_le_mul (aux_le_lem_470 (by omega) _) hβ
      _ ≤ 2 ^ (γ * l) := by rw [← pow_add, ← add_mul]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos h_step_34223
  have h_step_47371 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ (by omega)).trans hk₀
  have Lv := aux_sym_217 H H' E (by omega) aux_sym_822 h4 (by omega) (l := l + 1) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) aux_sym_6612 (by omega) hX (by omega) aux_sym_9490 (le_trans (by gcongr; omega) aux_sym_3055) (aux_sym_2416.trans aux_sym_3055) le_rfl
    (le_trans (by rw [mul_right_comm]; gcongr) hk₀) (by omega) (by omega) h_step_40104
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← eA, ← h_step_47488] at Lv
  have h_step_51036 := aux_le_lem_3930 (x ^ (l + 1) * w₀ * (x ^ r * (aux_sym_4544 C * T)))
  generalize aux_sym_6360 (x ^ (l + 1) * w₀ * (x ^ r * (aux_sym_4544 C * T))) = Λ at *
  obtain ⟨D, aux_sym_1682⟩ : ∃ D, D = (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * Λ * D₁ := ⟨_, rfl⟩
  rw [← aux_sym_1682] at Lv
  have D1 : 4000 * (aux_sym_4544 C + 1) ≤ D :=
    calc 4000 * (aux_sym_4544 C + 1) ≤ (0 + 3 * 10 ^ 8) * 1 * (8 * 1 * 1 * aux_sym_4544 C) := by omega
      _ ≤ D := by
          rw [aux_sym_1682, h_step_47488]
          gcongr
          exacts [Nat.zero_le _, Nat.succ_pos _, Nat.one_le_pow _ _ (by omega)]
  have D2 : D ≤ lam :=
    calc D ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * ((aux_sym_8111 + (x ^ r * aux_sym_4544 C + 1) + 1) ^ 3 * l ^ 3) * D₁ := by
          rw [aux_sym_1682]
          gcongr
          have a1 : r * C + 2 + 3 * 10 ^ 8 ≤ (r * C + 2 + 3 * 10 ^ 8) * l := Nat.le_mul_of_pos_right _ (by omega)
          have a2 : C' * (l + 1) ≤ C' * (2 * l) := Nat.mul_le_mul_left _ (by omega)
          linarith
      _ = δ * l ^ 4 := by rw [h_step_18751]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (aux_le_lem_15 (by omega) δ)
      _ ≤ lam := by rw [← pow_add]; exact aux_sym_5243 _ aux_sym_4257
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam :=
    calc _ ≤ l * ((3 * r + 6) * l) := by
          have a1 := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right hk)
          have a2 : r ≤ r * l := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) (by linarith)
      _ = (3 * r + 6) * l ^ 2 := by ring
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (aux_le_lem_15 (by omega) _)
      _ ≤ lam := by rw [← pow_add]; exact aux_sym_5243 _ aux_sym_9620
  have hg := aux_le_lem_6072 (μ := μ) h0 (eA ▸ hA) hz (by omega) (aux_sym_1492.trans h_step_30659)
  have P0 : 0 < 2 ^ (2 * k) * (k + 1) := by positivity
  have aux_sym_4170 : W ≤ v / (2 ^ (2 * k) * (k + 1)) := (Nat.le_div_iff_mul_le P0).2 (mul_assoc W _ _ ▸ hv1)
  have aux_sym_10278 : 2 ^ (T / 2 + k₀) ≤ v / (2 ^ (2 * k) * (k + 1)) := by
    refine (Nat.le_div_iff_mul_le P0).2 (le_trans ?_ aux_sym_3543)
    rw [← mul_assoc, ← pow_add, add_right_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C'' by omega)))
    have := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
    rw [sq]; omega
  have aux_sym_6529 := Nat.div_mul_le_self v (2 ^ (2 * k) * (k + 1))
  have aux_sym_7188 := Nat.lt_mul_div_succ v P0
  generalize v / (2 ^ (2 * k) * (k + 1)) = W' at *
  have aux_sym_9815 : 2 ^ (2 * k) * (k + 1) ≤ W' * (2 ^ (2 * k) * (k + 1)) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) aux_sym_10278)
  rw [mul_add_one, mul_comm _ W'] at aux_sym_7188
  rw [← mul_assoc W'] at aux_sym_6529 aux_sym_7188 aux_sym_9815
  change aux_sym_10069 W' k ≤ v at aux_sym_6529
  have aux_sym_5247 : v ≤ 2 * aux_sym_10069 W' k := by rw [aux_sym_10069]; omega
  have y : A ^ (Nat.log μ k + 1) * D * aux_sym_10069 W' k ≤ z ^ 2 * lam * v := by gcongr
  have aux_sym_5154 : K * (A ^ (Nat.log μ k + 1) * D * aux_sym_10069 W' k) ≤ z ^ 2 * lam * K * v :=
    (Nat.mul_le_mul_left K y).trans (le_of_eq (by ring))
  have B := aux_lem_11 Lv E.1 E.2.2.2.2.2.1 (by omega) (by omega) A2 D1 (Nat.log μ k + 1) i W' k hi (by omega)
    (Nat.lt_pow_succ_log_self μ2 k) hk aux_sym_10278 (by have := Nat.mul_le_mul_right v₀ aux_sym_4065; linarith) (y.trans h_step_4784)
  exact aux_sym_5273.mono B ⟨hj, aux_sym_5154, Nat.mul_le_mul_right _ aux_sym_5154, le_rfl, y⟩ (aux_lem_27978 E.1 hi hi') aux_sym_4170 le_rfl
    (Nat.le_mul_of_pos_left _ (by omega))

end
end aux_sym_4249.AuxNs385

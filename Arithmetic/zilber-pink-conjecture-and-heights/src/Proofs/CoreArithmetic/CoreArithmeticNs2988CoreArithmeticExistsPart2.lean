module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2612Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs2988CoreArithmeticLePart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2988
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
noncomputable section

lemma core_arithmetic_exists_lem_440 {x c c₂ C η k W G w v : ℕ} (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂) (hC : c₂ ≤ 2 ^ C)
    (hG : c₂ ≤ G) (hw : 0 < w) (hη : 2 * η ≤ k + 1) (hW : W * 2 ^ k * (x * w) ≤ v) (core_arithmetic_eq_lem_15176 : G * 2 ^ η * (x * w) ≤ v) :
    ∃ W₁ W' k', W * (2 * 2 ^ η) ≤ W₁ ∧ G ≤ W₁ ∧ x * (W₁ * (3 * 2 ^ η) * w) ≤ 12 * v ∧
      v ≤ x * (W₁ * (3 * 2 ^ η) * w) ∧ c * W₁ ≤ c₂ * W' ∧ c₂ * (3 * 2 ^ η) ≤ 2 ^ k' ∧ k' ≤ η + 2 + C ∧
      W' * 2 ^ k' * w ≤ v := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ η * (x * w) := ⟨_, rfl⟩
  have hx0 : 0 < x := by omega
  have hD0 : 0 < D := by rw [hD]; positivity
  have h1 : 4 * v / D * D ≤ 4 * v := Nat.div_mul_le_self _ _
  have h2 : 4 * v < 4 * v / D * D + D := Nat.lt_div_mul_add hD0
  have h_step_hyp_25874 : G * D ≤ v := by rw [hD]; calc G * (2 ^ η * (x * w)) = G * 2 ^ η * (x * w) := by ring
    _ ≤ v := core_arithmetic_eq_lem_15176
  have h_eq_hyp_3202 : G ≤ 4 * v / D := (Nat.le_div_iff_mul_le hD0).2 (by linarith)
  have h_le_hyp_6362 : c₂ ≤ c * (4 * v / D) := by nlinarith
  have polynomial_rings_eq_lem_148 : c₂ ≤ 2 ^ Nat.clog 2 c₂ := Nat.le_pow_clog (by norm_num) c₂
  have h_closed_hyp_28 : 2 ^ Nat.clog 2 c₂ ≤ 2 * c₂ := abs_le_lem_928 h0
  have hW' : (c * (4 * v / D) / c₂ + 1) * c₂ ≤ 2 * (c * (4 * v / D)) := by
    have := Nat.div_mul_le_self (c * (4 * v / D)) c₂
    rw [add_mul, one_mul]; linarith
  have matrix_linear_eq_lem_9940 : ∀ W₁, x * (W₁ * (3 * 2 ^ η) * w) = 3 * (W₁ * D) := fun W₁ => by rw [hD]; ring
  refine ⟨4 * v / D, c * (4 * v / D) / c₂ + 1, η + 2 + Nat.clog 2 c₂, ?_, h_eq_hyp_3202, ?_, ?_,
    (Nat.lt_mul_div_succ _ h0).le, ?_, ?_, ?_⟩
  · refine (Nat.le_div_iff_mul_le hD0).2 ?_
    have hk : 2 ^ η * 2 ^ η ≤ 2 * 2 ^ k := by
      rw [← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc W * (2 * 2 ^ η) * D = 2 * (2 ^ η * 2 ^ η) * (W * (x * w)) := by rw [hD]; ring
      _ ≤ 2 * (2 * 2 ^ k) * (W * (x * w)) := by gcongr
      _ = 4 * (W * 2 ^ k * (x * w)) := by ring
      _ ≤ 4 * v := by linarith
  · rw [matrix_linear_eq_lem_9940]; linarith
  · have h_step_hyp_43102 : D ≤ v := le_trans (Nat.le_mul_of_pos_left D (by omega)) h_step_hyp_25874
    rw [matrix_linear_eq_lem_9940]; linarith
  · calc c₂ * (3 * 2 ^ η) ≤ 2 ^ Nat.clog 2 c₂ * (4 * 2 ^ η) := Nat.mul_le_mul polynomial_rings_eq_lem_148 (by omega)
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

variable {x c c₂ C : ℕ} {V : Val} {MatrixLinearNs718 : Frame} {T h i₀ i₁ v₀ K n v M : ℕ}

lemma artinGaloisDef_40 (H : IsCoreArithmeticLePred120 x c c₂ C) (E : IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂)
    (hC : c₂ ≤ 2 ^ C) (hv₀ : x * v₀ ≤ v) (hT : C * v ≤ 2 ^ T) {i W N k η τ w : ℕ} {p : CoreArithmeticNs3738} (hi : i₀ ≤ i)
    (hi' : i + (3 + p.tensor_liouville_eq_lem) ≤ i₁) (hN : N ≤ 2 ^ k) (hk : k ≤ 2 * η) (hη : 2 * η ≤ k + 1) (hτ : (τ + η + 1) ^ 5 ≤ w)
    (hτ' : C * (2 * (η + 2) + 1) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w) (hW : W * 2 ^ k * (x * w) ≤ v)
    (core_arithmetic_eq_lem_15176 : 2 ^ (T / 2 + C) * 2 ^ η * (x * w) ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * matrixLinearDef_900 w) ≤ M)
    (next : ∀ W' k', k' ≤ η + 2 + C → W' * 2 ^ k' * w ≤ v → ArtinGaloisNs42 MatrixLinearNs718 T h (i + 3) p W' (2 ^ k') (2 * (η + 2) + C) w) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i (⟨3, M, M, 0, 12 * v⟩ + p) W N τ (x * w) := by
  have ⟨hF, _, h_eq_hyp_7790, _, h_le_hyp_8126, hK, _⟩ := E
  have hw0 : 0 < w := by omega
  have hx0 : 0 < x := by omega
  have hlg := core_arithmetic_le_lem_5174 w
  obtain ⟨W₁, W', k', h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ :=
    core_arithmetic_exists_lem_440 (G := 2 ^ (T / 2 + C)) hx hc h0 hC
      (le_trans hC (Nat.pow_le_pow_right (by norm_num) (by omega))) hw0 hη hW core_arithmetic_eq_lem_15176
  have hv₁ : W₁ * (3 * 2 ^ η) * w ≤ v := by
    have : 64 * (W₁ * (3 * 2 ^ η) * w) ≤ x * (W₁ * (3 * 2 ^ η) * w) := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hS := H V MatrixLinearNs718 T h i₀ i₁ v₀ K n E i W₁ W' (3 * 2 ^ η) (η + 2) (2 * (η + 2)) w p hi (by omega)
    (by rw [pow_add]; omega) le_rfl hτ' hn (by omega) h2
    (calc C * (W₁ * (3 * 2 ^ η)) ≤ C * (W₁ * (3 * 2 ^ η) * w) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hw0)
      _ ≤ C * v := Nat.mul_le_mul_left _ hv₁
      _ ≤ 2 ^ T := hT)
    (le_trans (by omega) (Nat.le_mul_of_pos_left w (by positivity)))
    (Nat.le_of_mul_le_mul_left (le_trans hv₀ h4) hx0) h5 (core_arithmetic_prop_lem_114 (next W' k' h7 h_dvd_hyp_98) le_rfl core_arithmetic_eq_lem_23628 le_rfl le_rfl)
  have deriv_coeff_nat_deg_le_lem_6 : 2 ^ (2 * η) ≤ 2 * 2 ^ k := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hη
  have hC' := core_arithmetic_prop_lem_2138 (m := 2 * v) (le_trans hN (Nat.pow_le_pow_right (by norm_num) hk))
    (le_trans hτ (Nat.le_mul_of_pos_left w hx0))
    (calc W * 2 ^ (2 * η) * (x * w) ≤ W * (2 * 2 ^ k) * (x * w) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ deriv_coeff_nat_deg_le_lem_6)
      _ = 2 * (W * 2 ^ k * (x * w)) := by ring
      _ ≤ 2 * v := by omega)
    (core_arithmetic_prop_lem_114 hS h1 le_rfl (by omega) le_rfl)
  refine core_arithmetic_eq_lem_19438 hC' ?_ (hF.core_arithmetic_prop_lem_12 hi (by omega) hi')
  have hA : C * K * (W₁ * (3 * 2 ^ η) * w) * matrixLinearDef_900 w ≤ C * (K * v * matrixLinearDef_900 w) := by
    calc C * K * (W₁ * (3 * 2 ^ η) * w) * matrixLinearDef_900 w = C * (K * (W₁ * (3 * 2 ^ η) * w) * matrixLinearDef_900 w) := by ring
      _ ≤ C * (K * v * matrixLinearDef_900 w) := by gcongr
  have hB : v ≤ K * v * matrixLinearDef_900 w := by
    calc v = 1 * v * 1 := by ring
      _ ≤ K * v * matrixLinearDef_900 w := by gcongr <;> omega
  rw [add_mul] at hM
  refine ⟨by show 3 + p.tensor_liouville_eq_lem + 0 ≤ 3 + p.tensor_liouville_eq_lem; omega, ?_, ?_, by show 0 + p.α + 0 ≤ 0 + p.α; omega, ?_⟩
  · show C * K * (W₁ * (3 * 2 ^ η) * w) * matrixLinearDef_900 w + p.cm + 40 * (2 * v) ≤ M + p.cm
    linarith
  · show C * K * (W₁ * (3 * 2 ^ η) * w) * matrixLinearDef_900 w + p.s + (2 * 10 ^ 15 * (2 * v) + 40 * (2 * v)) ≤ M + p.s
    linarith
  · show x * (W₁ * (3 * 2 ^ η) * w) + p.S + 0 ≤ 12 * v + p.S
    linarith

lemma prime_exists_lem (H : IsCoreArithmeticLePred120 x c c₂ C) (E : IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂)
    (hC : c₂ ≤ 2 ^ C) (hv₀ : x * v₀ ≤ v) (hT : C * v ≤ 2 ^ T) {B R w u : ℕ} (hB : 2 * C + 5 ≤ B) (hR : 2 * B ≤ R)
    (h_weighted_homog_hyp_12 : (R + 2 * B + 4) ^ 5 ≤ w) (h_mem_hyp_2510 : C * (B + 6) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w)
    (core_arithmetic_eq_lem_15176 : 2 ^ (T / 2 + C) * 2 ^ B * u ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * matrixLinearDef_900 u) ≤ M)
    (hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ M) (l : ℕ) :
    ∀ i W N k τ, i₀ ≤ i → i + 3 * l ≤ i₁ → N ≤ 2 ^ k → k ≤ 2 ^ l + 2 * C + 5 → k ≤ B → τ ≤ R → x ^ l * w ≤ u →
      W * 2 ^ k * (x ^ l * w) ≤ v → ArtinGaloisNs42 MatrixLinearNs718 T h i ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ W N τ (x ^ l * w) := by
  have hF := E.1
  have hx0 : 0 < x := by omega
  have h_step_hyp_51218 : R + 2 * B + 4 ≤ w := le_trans (Nat.le_self_pow (by norm_num) _) h_weighted_homog_hyp_12
  induction l with
  | zero =>
    intro i W N k τ hi hi' hN hk h_zmod_hyp_30 hτ hu h_step_hyp_8462
    simp only [pow_zero, one_mul] at hu h_step_hyp_8462 hk ⊢
    have h_le_hyp_8788 : W * N * w ≤ v := le_trans (by gcongr) h_step_hyp_8462
    have schemes_curves_mem_lem_272 : k + 1 ≤ 2 * C + 7 := by omega
    refine core_arithmetic_eq_lem_19438 (core_arithmetic_prop_lem_2542 (k := k) (b := 2 * w) hN (by omega)) ?_
      (hF.core_arithmetic_prop_lem_12 hi (by omega) (by show i + 3 * 0 ≤ i₁; omega))
    refine ⟨by show 0 ≤ 3 * 0; omega, by show 0 ≤ (0 + 1) * M; omega, ?_, le_rfl, by show 0 ≤ 12 * 0 * v; omega⟩
    show W * (1002 * (N * (2 * w) * (k + 1) ^ 2)) ≤ (0 + 1) * M
    calc W * (1002 * (N * (2 * w) * (k + 1) ^ 2)) = 2004 * ((W * N * w) * (k + 1) ^ 2) := by ring
      _ ≤ 2004 * (v * (2 * C + 7) ^ 2) := by gcongr
      _ = 2004 * (2 * C + 7) ^ 2 * v := by ring
      _ ≤ M := hM'
      _ = (0 + 1) * M := by ring
  | succ l ih =>
    intro i W N k τ hi hi' hN hk h_zmod_hyp_30 hτ hu h_step_hyp_8462
    have hw1 : w ≤ x ^ l * w := Nat.le_mul_of_pos_left w (by positivity)
    have hxl : x ^ l * w ≤ x ^ (l + 1) * w :=
      Nat.mul_le_mul_right w (Nat.pow_le_pow_right hx0 (Nat.le_succ l))
    have hxu : x * (x ^ l * w) ≤ u := by rw [← mul_assoc, ← pow_succ']; exact hu
    have matrix_linear_eq_lem_8968 : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
    have e : (⟨3 * (l + 1), (l + 1 + 1) * M, (l + 1 + 1) * M, 0, 12 * (l + 1) * v⟩ : CoreArithmeticNs3738) =
        ⟨3, M, M, 0, 12 * v⟩ + ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ := by
      show _ = CoreArithmeticNs3738.mk (3 + 3 * l) (M + (l + 1) * M) (M + (l + 1) * M) (0 + 0) (12 * v + 12 * l * v)
      congr 1 <;> ring
    rw [e, show x ^ (l + 1) * w = x * (x ^ l * w) by ring]
    refine artinGaloisDef_40 (η := (k + 1) / 2) H E hx hc h0 hC hv₀ hT hi (by show i + (3 + 3 * l) ≤ i₁; omega) hN
      (by omega) (by omega) ?_ ?_ (Dvd.dvd.mul_left hn _) (le_trans hw hw1)
      (by rw [← mul_assoc x, ← pow_succ']; exact h_step_hyp_8462) ?_
      (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (core_arithmetic_le_lem_1328 (le_trans hxl hu)))) hM) ?_
    · calc (τ + (k + 1) / 2 + 1) ^ 5 ≤ (R + 2 * B + 4) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ ≤ w := h_weighted_homog_hyp_12
        _ ≤ x ^ l * w := hw1
    · exact le_trans (Nat.mul_le_mul_left C (by omega)) (le_trans h_mem_hyp_2510 hw1)
    · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) hxu) core_arithmetic_eq_lem_15176
    · intro W' k' hk' hW'
      exact ih (i + 3) W' (2 ^ k') k' (2 * ((k + 1) / 2 + 2) + C) (by omega) (by omega) le_rfl (by omega)
        (by omega) (by omega) (le_trans hxl hu) hW'

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2988

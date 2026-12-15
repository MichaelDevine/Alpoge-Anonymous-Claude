module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinear962

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CoreArithmeticNs796

variable {V : Val} {MatrixLinearNs718 : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

lemma abs_le_lem_10 (H : IsCoreArithmeticLePred120 x c c₂ C) (E : IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (artinGaloisDef_132 : c ≤ x) (h_le_hyp_3610 : 1 ≤ c₂)
    {k w Λ R : ℕ} {p : CoreArithmeticNs3738} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) : ∀ i U N τ, i₀ ≤ i → i + (3 * r + p.tensor_liouville_eq_lem) ≤ i₁ →
    c₂ ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c₂ ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v₀ ≤ c₂ ^ r * U * N * w → c₂ ^ r * U * N * (x ^ r * w) ≤ R →
    matrixLinearDef_900 (x ^ r * w) ≤ Λ → ArtinGaloisNs42 MatrixLinearNs718 T h (i + 3 * r) p (c ^ r * U) (c₂ ^ r * N) (τ + r * C) w →
    ArtinGaloisNs42 MatrixLinearNs718 T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p) (c₂ ^ r * U) N τ
      (x ^ r * w) := by
  have x1 : 1 ≤ x := c1.trans artinGaloisDef_132
  have abelianHeightsDef_260 : 1 ≤ w := le_trans (by have := E.2.2.2.1; omega) hn'
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    exact ArtinGaloisNs42.mono B (by simp [CoreArithmeticNs3738.Le]) (core_arithmetic_prop_lem_3280 E.1 hi (by simpa using hi')) (by simp) (by simp) (by simp) (by simp)
  | succ r ih =>
    intro i U N τ hi hi' hN hτ hw hU hT h_le_hyp_10528 core_arithmetic_eq_lem_15176 hR hΛ B
    have core_arithmetic_eq_lem_9530 : w ≤ x ^ r * w := Nat.le_mul_of_pos_left _ (by positivity)
    have h_le_hyp_12498 : x ^ r * w ≤ x ^ (r + 1) * w := by gcongr; omega
    have PolynomialRingsNs1822 : N ≤ c₂ * N := Nat.le_mul_of_pos_left _ h_le_hyp_3610
    have e1 : c₂ ^ r * (c₂ * N) = c₂ ^ (r + 1) * N := by ring
    have e2 : c₂ ^ r * (c * U) * (c₂ * N) = c * (c₂ ^ (r + 1) * U * N) := by ring
    have h_eq_hyp_8132 := (core_arithmetic_le_lem_1328 h_le_hyp_12498).trans hΛ
    have B' := ih (i + 3) (c * U) (c₂ * N) (τ + C) (by omega) (by omega) (e1 ▸ hN) (by omega)
      (le_of_eq_of_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left _ c1)) (le_of_eq_of_le (by ring) hT)
      (h_le_hyp_10528.trans PolynomialRingsNs1822) (by rw [e2, mul_assoc c]; exact core_arithmetic_eq_lem_15176.trans (Nat.le_mul_of_pos_left _ c1))
      (by
        calc c₂ ^ r * (c * U) * (c₂ * N) * (x ^ r * w) = c * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) := by ring
          _ ≤ x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) := by gcongr
          _ = c₂ ^ (r + 1) * U * N * (x ^ (r + 1) * w) := by ring
          _ ≤ R := hR)
      h_eq_hyp_8132 (by convert B using 1 <;> ring)
    have hR' : c₂ ^ (r + 1) * U * N * (x ^ r * w) ≤ R := le_trans (by gcongr) hR
    have S := H V MatrixLinearNs718 T h i₀ i₁ v₀ K n E i (c₂ ^ (r + 1) * U) (c₂ ^ r * (c * U)) N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hN) hτ
      (le_trans (Nat.mul_le_mul_left C (by omega)) (hw.trans core_arithmetic_eq_lem_9530)) (hn.mul_left _) (hn'.trans core_arithmetic_eq_lem_9530)
      (hU.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (le_trans (Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (by positivity))) hT)
      (h_le_hyp_10528.trans (Nat.le_mul_of_pos_right _ (abelianHeightsDef_260.trans core_arithmetic_eq_lem_9530))) (core_arithmetic_eq_lem_15176.trans (by gcongr)) (le_of_eq (by ring)) B'
    have a1 : C * K * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) * matrixLinearDef_900 (x ^ r * w) ≤ C * K * R * Λ := by gcongr
    have a2 : x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) ≤ x * R := by gcongr
    refine ArtinGaloisNs42.mono S ?_ (core_arithmetic_prop_lem_3280 E.1 hi (by simpa using hi')) le_rfl le_rfl le_rfl (le_of_eq (by ring))
    simp only [CoreArithmeticNs3738.Le, core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_eq_lem_19692, core_arithmetic_le_lem_5968, coreArithmeticDef_2612, add_one_mul]
    omega

def combinatoricsGraphDef_290 (C : ℕ) : ℕ := 5 * C + 60

lemma core_arithmetic_exists_lem_854 {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧ 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ combinatoricsGraphDef_290 C * k := by
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_, ?_, ?_, ?_⟩
  · nlinarith [(C * k).zero_le]
  · nlinarith [(C * k).zero_le]
  · nlinarith [(C * k).zero_le]
  · rw [combinatoricsGraphDef_290]; nlinarith [(C * k).zero_le]

lemma core_arithmetic_prop_lem_3204 (H : IsCoreArithmeticLePred120 x c c₂ C) (E : IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (artinGaloisDef_132 : c ≤ x) (xC : x ≤ C)
    (h_le_hyp_3610 : 1 ≤ c₂) {i U N k r w Λ R : ℕ} {p : CoreArithmeticNs3738} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ combinatoricsGraphDef_290 C * k) (hi : i₀ ≤ i)
    (hi' : i + (3 * r + p.tensor_liouville_eq_lem) ≤ i₁) (hN : c₂ ^ r * N ≤ 2 ^ (2 * k)) (hU : 2 ^ (T / 2 + C) ≤ U) (h_le_hyp_10528 : T ≤ N)
    (core_arithmetic_eq_lem_15176 : v₀ ≤ c₂ ^ r * U * N * w) (hR : c₂ ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (combinatoricsGraphDef_290 C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hΛ : matrixLinearDef_900 (x ^ r * w) ≤ Λ)
    (B : CoreArithmeticNs2008 MatrixLinearNs718 T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (combinatoricsGraphDef_290 C * k)) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i (p + matrixLinearDef_962 K (3 * r) ((r * C + 2) * Λ * R)) (c₂ ^ r * U) N (4 * k) (x ^ r * w) := by
  have abelianHeightsDef_260 : 1 ≤ w := le_trans (by have := E.2.2.2.1; omega) hn'
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have h_eq_hyp_8910 : 1 ≤ Λ := (tensor_liouville_le_lem_110 _).trans hΛ
  have WittSubspaceNs1172 := CoreArithmeticNs2008.polynomialRingsDef_2 B le_rfl hw'
  have SchemesCurvesNs650 := ArtinGaloisNs42.mono WittSubspaceNs1172 (q := p + ⟨0, R, R + R, 0, 0⟩)
    (by simp only [CoreArithmeticNs3738.Le, core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_eq_lem_19692, core_arithmetic_le_lem_5968]; omega)
    (core_arithmetic_prop_lem_3280 E.1 (by omega) (by simp only [core_arithmetic_eq_lem_6138]; omega)) le_rfl hN le_rfl le_rfl
  have a0 : c ^ r * (c₂ ^ r * U * N) ≤ R :=
    calc c ^ r * (c₂ ^ r * U * N) = c₂ ^ r * U * N * (c ^ r * 1) := by ring
      _ ≤ c₂ ^ r * U * N * (x ^ r * w) := by gcongr
      _ ≤ R := hR
  have CoreArithmeticNs626 := abs_le_lem_10 H E c1 artinGaloisDef_132 h_le_hyp_3610 hn hn' r i U N (4 * k) hi (by simp only [core_arithmetic_eq_lem_6138]; omega) hN (by omega) hw hU
    ((Nat.mul_le_mul_left C a0).trans hT) h_le_hyp_10528 core_arithmetic_eq_lem_15176 hR hΛ SchemesCurvesNs650
  have a1 : R ≤ Λ * R := Nat.le_mul_of_pos_left _ h_eq_hyp_8910
  have a2 : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  have a3 : r * (x * R) ≤ r * (C * (Λ * R)) := by gcongr
  have e1 : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * (Λ * R)) := by ring
  have e2 : (r * C + 2) * Λ * R = r * (C * (Λ * R)) + 2 * (Λ * R) := by ring
  refine ArtinGaloisNs42.mono CoreArithmeticNs626 ?_ (core_arithmetic_prop_lem_3280 E.1 hi (by simp only [core_arithmetic_eq_lem_6138, matrixLinearDef_962]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [CoreArithmeticNs3738.Le, core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_eq_lem_19692, core_arithmetic_le_lem_5968, matrixLinearDef_962]
  omega

lemma core_arithmetic_prop_lem_186 (H : MatrixLinearReductionNs x C C') (E : IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R : ℕ} (hi : i₀ ≤ i)
    (hi' : i + 3 * l ≤ i₁) (hl : Nat.log 2 T + 3 ≤ l) (MatrixLinearNs996 : 0 < N) (hN : N ≤ 2 ^ (3 * T)) (hτ : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (core_arithmetic_eq_lem_15176 : C' * v₀ ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hΛ : matrixLinearDef_900 (x ^ l * w) ≤ Λ) : ArtinGaloisNs42 MatrixLinearNs718 T h i (matrixLinearDef_962 K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ : ∃ k, N ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * N ∧ k ≤ 3 * T := by
    refine ⟨Nat.clog 2 N, Nat.le_pow_clog one_lt_two N, ?_, (Nat.clog_le_iff_le_pow one_lt_two).2 hN⟩
    rcases Nat.eq_or_lt_of_le (show 1 ≤ N from MatrixLinearNs996) with rfl | WittSubspaceWeightNs10
    · simp
    · have := Nat.pow_pred_clog_lt_self one_lt_two WittSubspaceWeightNs10
      have e : Nat.clog 2 N = (Nat.clog 2 N).pred + 1 := (Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two WittSubspaceWeightNs10)).symm
      rw [e, pow_succ]; omega
  have MatrixLinearNs2180 : T ≠ 0 := by have := E.2.2.1; omega
  have Ll : Nat.log 2 k + 1 ≤ l := by
    have h1 : Nat.log 2 k ≤ Nat.log 2 (T * 2 * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base one_lt_two (by omega), Nat.log_mul_base one_lt_two MatrixLinearNs2180] at h1
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le Ll
  have norm_sum_le_lem_4 : x ^ (Nat.log 2 k + 1) * (x ^ d * w) = x ^ l * w := by rw [hd]; ring
  have B := H V MatrixLinearNs718 T h i₀ i₁ v₀ K n E i W N k τ (x ^ d * w) _ (W * 2 ^ k * (x ^ l * w)) hi (by omega) rfl linear_recurrence_eq_lem_486
    (le_trans (by gcongr; omega) (hw.trans (Nat.le_mul_of_pos_left _ (by positivity)))) (hn.mul_left _) (by rw [norm_sum_le_lem_4])
    (by rw [norm_sum_le_lem_4]; gcongr) (core_arithmetic_eq_lem_15176.trans (by gcongr))
  have a0 : W * 2 ^ k * (x ^ l * w) ≤ 2 * R :=
    calc W * 2 ^ k * (x ^ l * w) ≤ W * (2 * N) * (x ^ l * w) := by gcongr
      _ = 2 * (W * N * (x ^ l * w)) := by ring
      _ ≤ 2 * R := by gcongr
  have B' := B ((Nat.mul_le_mul_left _ a0).trans hT)
  rw [norm_sum_le_lem_4] at B'
  have h_eq_hyp_8910 : 1 ≤ Λ := (tensor_liouville_le_lem_110 _).trans hΛ
  have a1 : C' * K * (Nat.log 2 k + 1) * (W * 2 ^ k * (x ^ l * w)) * matrixLinearDef_900 (x ^ l * w) ≤ K * (2 * C' * l * Λ * R) :=
    calc _ ≤ C' * K * l * (2 * R) * Λ := by gcongr
      _ = _ := by ring
  have a2 : C' * (Nat.log 2 k + 1) * (W * 2 ^ k * (x ^ l * w)) ≤ 2 * C' * l * Λ * R :=
    calc _ ≤ C' * l * (2 * R) := by gcongr
      _ = 2 * C' * l * 1 * R := by ring
      _ ≤ _ := by gcongr
  exact ArtinGaloisNs42.mono B' ⟨Nat.mul_le_mul_left 3 Ll, a1, a1, le_rfl, a2⟩ (core_arithmetic_prop_lem_3280 E.1 hi hi') le_rfl le_rfl le_rfl le_rfl

end CoreArithmeticNs796
end
end PlacedTensorLiouville.PlaquetteModels

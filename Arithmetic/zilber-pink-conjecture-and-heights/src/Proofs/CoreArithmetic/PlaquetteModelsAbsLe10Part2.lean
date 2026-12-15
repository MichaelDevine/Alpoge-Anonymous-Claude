module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinear962
import Proofs.CoreArithmetic.CoreArithmeticNs2988CoreArithmeticLePart2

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

lemma abs_le_lem_10 (H : IsCoreArithmeticLePred120 x c c₂ C) (E : IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (artinGaloisDef_132 : c ≤ x)
    (h_le_hyp_3610 : 1 ≤ c₂) {k w Λ R : ℕ} {p : CoreArithmeticNs3738} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) :
    ∀ i U N τ, i₀ ≤ i → i + (3 * r + p.tensor_liouville_eq_lem) ≤ i₁ →
    c₂ ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c₂ ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v₀ ≤ c₂ ^ r * U * N * w →
    c₂ ^ r * U * N * (x ^ r * w) ≤ R →
    matrixLinearDef_900 (x ^ r * w) ≤ Λ → ArtinGaloisNs42 MatrixLinearNs718 T h (i + 3 * r) p (c ^ r * U) (c₂ ^ r * N) (τ + r * C) w →
    ArtinGaloisNs42 MatrixLinearNs718 T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p)
      (c₂ ^ r * U) N τ (x ^ r * w) := by
  have n0 : 0 < n := E.2.2.2.1
  have x1 : 1 ≤ x := c1.trans artinGaloisDef_132
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    have constantZero : ArtinGaloisNs42 MatrixLinearNs718 T h i p U N τ w := by simpa using B
    refine ArtinGaloisNs42.mono constantZero ?_ (core_arithmetic_prop_lem_3280 E.1 hi (by simp only [core_arithmetic_eq_lem_6138]; omega)) (by simp) le_rfl le_rfl
      (by simp)
    simp only [CoreArithmeticNs3738.Le, core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_eq_lem_19692, core_arithmetic_le_lem_5968]; omega
  | succ r ih =>
    intro i U N τ hi hi' hN hk hw hU hV hT core_arithmetic_eq_lem_15176 hR hΛ B
    have h_ideal_mem_hyp_12 := Nat.le_mul_of_pos_left w (Nat.one_le_pow r x x1)
    have h_poly_hyp_12 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right x1 (Nat.le_succ r))
    have hlg := (core_arithmetic_le_lem_1328 h_poly_hyp_12).trans hΛ
    have norm_le_lem_26 : 0 < c₂ ^ (r + 1) := Nat.one_le_pow _ _ h_le_hyp_3610
    have h_le_hyp_668 : x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) ≤ R := Eq.trans_le (by ring) hR
    have h_mem_hyp_3984 := (Nat.le_mul_of_pos_left _ x1).trans h_le_hyp_668
    have I := ih (i + 3) (c * U) (c₂ * N) (τ + C) (by omega) (by omega) (Eq.trans_le (by ring) hN)
      (by omega) (Eq.trans_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left U c1))
      (Eq.trans_le (by ring) hV) (hT.trans (Nat.le_mul_of_pos_left N h_le_hyp_3610))
      (core_arithmetic_eq_lem_15176.trans ((Nat.le_mul_of_pos_left _ c1).trans_eq (by ring)))
      (Eq.trans_le (by ring) ((Nat.mul_le_mul_right _ artinGaloisDef_132).trans h_le_hyp_668)) hlg
      (by convert B using 1 <;> ring)
    have J := H V MatrixLinearNs718 T h i₀ i₁ v₀ K n E i (c₂ ^ (r + 1) * U) _ N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left N norm_le_lem_26).trans hN) hk
      ((Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.le_add_right _ _) 1)).trans (hw.trans h_ideal_mem_hyp_12))
      (hn.mul_left _) (hn'.trans h_ideal_mem_hyp_12) (hU.trans (Nat.le_mul_of_pos_left U norm_le_lem_26))
      ((Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ c1))).trans hV)
      (hT.trans (Nat.le_mul_of_pos_right N (by omega))) (core_arithmetic_eq_lem_15176.trans (Nat.mul_le_mul_left _ h_ideal_mem_hyp_12))
      (le_of_eq (by ring)) I
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (C * K) h_mem_hyp_3984) hlg
    have := Nat.mul_le_mul_left x h_mem_hyp_3984
    refine ArtinGaloisNs42.mono J ?_ (core_arithmetic_prop_lem_3280 E.1 hi (by simp only [core_arithmetic_eq_lem_6138]; omega)) le_rfl le_rfl le_rfl
      (le_of_eq (by ring))
    simp only [CoreArithmeticNs3738.Le, core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_eq_lem_19692, core_arithmetic_le_lem_5968, coreArithmeticDef_2612, add_one_mul]; omega

def combinatoricsGraphDef_290 (C : ℕ) : ℕ := 5 * C + 60

lemma core_arithmetic_exists_lem_854 {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧
      4 * k + r * C + w + 2 * (2 * k) + 3 ≤ combinatoricsGraphDef_290 C * k := by
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_⟩
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  unfold combinatoricsGraphDef_290
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [(C * k).zero_le]

lemma core_arithmetic_prop_lem_3204 (H : IsCoreArithmeticLePred120 x c c₂ C) (E : IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (artinGaloisDef_132 : c ≤ x)
    (xC : x ≤ C)
    (h_le_hyp_3610 : 1 ≤ c₂) {i U N k r w Λ R : ℕ} {p : CoreArithmeticNs3738} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ combinatoricsGraphDef_290 C * k)
    (hi : i₀ ≤ i) (hi' : i + (3 * r + p.tensor_liouville_eq_lem) ≤ i₁) (hN : c₂ ^ r * N ≤ 2 ^ (2 * k))
    (hU : 2 ^ (T / 2 + C) ≤ U) (h_le_hyp_10528 : T ≤ N)
    (core_arithmetic_eq_lem_15176 : v₀ ≤ c₂ ^ r * U * N * w) (hR : c₂ ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (combinatoricsGraphDef_290 C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hΛ : matrixLinearDef_900 (x ^ r * w) ≤ Λ)
    (B : CoreArithmeticNs2008 MatrixLinearNs718 T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (combinatoricsGraphDef_290 C * k)) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i (p + matrixLinearDef_962 K (3 * r) ((r * C + 2) * Λ * R)) (c₂ ^ r * U) N (4 * k) (x ^ r * w) := by
  have polynomial_rings_lt_lem_158 : 0 < w := by have := E.2.2.2.1; omega
  have h_eq_hyp_4494 : 0 < Λ := (tensor_liouville_le_lem_110 _).trans hΛ
  have WittSubspaceNs1172 := ArtinGaloisNs42.mono (q := p + ⟨0, R, R + R, 0, 0⟩) (CoreArithmeticNs2008.polynomialRingsDef_2 (k := 2 * k) B le_rfl hw')
    (by simp only [CoreArithmeticNs3738.Le, core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_eq_lem_19692, core_arithmetic_le_lem_5968]; omega)
    (core_arithmetic_prop_lem_3280 E.1 (by omega) (by simp only [core_arithmetic_eq_lem_6138]; omega)) le_rfl hN le_rfl le_rfl
  have hV := (Nat.mul_le_mul_right (c₂ ^ r * U * N) (Nat.pow_le_pow_left artinGaloisDef_132 r)).trans
    ((Nat.le_mul_of_pos_right _ polynomial_rings_lt_lem_158).trans (Eq.trans_le (by ring) hR))
  have I := abs_le_lem_10 H E c1 artinGaloisDef_132 h_le_hyp_3610 (k := 2 * k) hn hn' r i U N (4 * k) hi (by simp only [core_arithmetic_eq_lem_6138]; omega)
    hN (by omega) hw hU ((Nat.mul_le_mul_left C hV).trans hT) h_le_hyp_10528 core_arithmetic_eq_lem_15176 hR hΛ WittSubspaceNs1172
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos E.2.2.2.2.2.1 h_eq_hyp_4494)
  have := Nat.le_mul_of_pos_left R h_eq_hyp_4494
  have := Nat.mul_le_mul_left r (Nat.mul_le_mul_right R (xC.trans (Nat.le_mul_of_pos_right C h_eq_hyp_4494)))
  have : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * Λ * R) := by ring
  have : (r * C + 2) * Λ * R = r * (C * Λ * R) + 2 * (Λ * R) := by ring
  refine ArtinGaloisNs42.mono I ?_ (core_arithmetic_prop_lem_3280 E.1 hi (by simp only [core_arithmetic_eq_lem_6138, matrixLinearDef_962]; omega)) le_rfl le_rfl le_rfl
    le_rfl
  simp only [CoreArithmeticNs3738.Le, core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_eq_lem_19692, core_arithmetic_le_lem_5968, matrixLinearDef_962]; omega

lemma core_arithmetic_prop_lem_186 (H : MatrixLinearReductionNs x C C') (E : IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R : ℕ}
    (hi : i₀ ≤ i) (hi' : i + 3 * l ≤ i₁) (hl : Nat.log 2 T + 3 ≤ l) (MatrixLinearNs996 : 0 < N)
    (hN : N ≤ 2 ^ (3 * T)) (hτ : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (core_arithmetic_eq_lem_15176 : C' * v₀ ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hΛ : matrixLinearDef_900 (x ^ l * w) ≤ Λ) :
    ArtinGaloisNs42 MatrixLinearNs718 T h i (matrixLinearDef_962 K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  have CoreArithmeticNs2858 : 10 ^ 8 ≤ T := E.2.2.1
  have h_le_hyp_9864 := Nat.le_pow_clog one_lt_two N
  have h_le_hyp_13218 := CoreArithmeticNs2988.abs_le_lem_928 MatrixLinearNs996
  have prop_fld_1940 := (Nat.clog_le_iff_le_pow one_lt_two).2 hN
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (Nat.clog 2 N) + 1 := ⟨_, rfl⟩
  have := Nat.log_mul_base (n := T * 2) one_lt_two (by omega)
  have := Nat.log_mul_base (n := T) one_lt_two (by omega)
  have := Nat.log_mono_right (b := 2) (by omega : Nat.clog 2 N ≤ T * 2 * 2)
  obtain ⟨d, rfl⟩ : ∃ d, l = L + d := ⟨l - L, by omega⟩
  have hX : x ^ (L + d) * w = x ^ L * (x ^ d * w) := by ring
  have matrix_linear_eq_lem_4296 := (Nat.mul_le_mul_right (x ^ (L + d) * w) (Nat.mul_le_mul_left W h_le_hyp_13218)).trans
    (Eq.trans_le (by ring) (Nat.mul_le_mul_left 2 hR))
  have J := H V MatrixLinearNs718 T h i₀ i₁ v₀ K n E i W N _ τ (x ^ d * w) L
    (W * 2 ^ Nat.clog 2 N * (x ^ (L + d) * w)) hi (by omega) hL h_le_hyp_9864
    ((Nat.mul_le_mul_left C' (Nat.pow_le_pow_left (by omega) 5)).trans
      (hw.trans (Nat.le_mul_of_pos_left w (Nat.one_le_pow d x x1))))
    (hn.mul_left _) (le_of_eq (by rw [hX])) (by rw [hX]; gcongr) (core_arithmetic_eq_lem_15176.trans (by gcongr))
    ((Nat.mul_le_mul_left C' matrix_linear_eq_lem_4296).trans hT)
  rw [← hX] at J
  have h_eq_hyp_4494 : 0 < Λ := (tensor_liouville_le_lem_110 _).trans hΛ
  have :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C' * K) (Nat.le_add_right L d)) matrix_linear_eq_lem_4296) hΛ
  have := (Nat.mul_le_mul (Nat.mul_le_mul_left C' (Nat.le_add_right L d)) matrix_linear_eq_lem_4296).trans
    (Nat.le_mul_of_pos_right _ h_eq_hyp_4494)
  have : C' * K * (L + d) * (2 * R) * Λ = K * (2 * C' * (L + d) * Λ * R) := by ring
  have : C' * (L + d) * (2 * R) * Λ = 2 * C' * (L + d) * Λ * R := by ring
  refine ArtinGaloisNs42.mono J ?_ (core_arithmetic_prop_lem_3280 E.1 hi (by simp only [matrixLinearDef_962]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [CoreArithmeticNs3738.Le, coreArithmeticDef_2342, matrixLinearDef_962]; omega

end CoreArithmeticNs796
end
end PlacedTensorLiouville.PlaquetteModels

module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe10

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

def convex_measure_eq_lem_7024 (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def CoreArithmeticNs172 (V : Val) (MatrixLinearNs718 : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ convex_measure_eq_lem_7024 W k → D * convex_measure_eq_lem_7024 W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ convex_measure_eq_lem_7024 W k ≤ convex_measure_eq_lem_7024 W' (k / μ) ∧ 2 * convex_measure_eq_lem_7024 W' (k / μ) ≤ A * convex_measure_eq_lem_7024 W k ∧
      ∀ p : CoreArithmeticNs3738, i + (p.tensor_liouville_eq_lem + E) ≤ i₁ → CoreArithmeticNs2008 MatrixLinearNs718 T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        CoreArithmeticNs2008 MatrixLinearNs718 T h i (p + matrixLinearDef_962 K E (D * convex_measure_eq_lem_7024 W k)) W (2 ^ (2 * k)) (b * k)

lemma convex_measure_mem_of_tendsto_log_lem {γ L k k' : ℕ} (h_det_ne_zero_hyp_26 : 0 < γ) (h_eq_hyp_7516 : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧ G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧
      4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧ G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 8 = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
  have h1 : L * 2 ^ k' ≤ 2 ^ (2 * k') / γ := by
    rw [Nat.le_div_iff_mul_le h_det_ne_zero_hyp_26, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2 ^ (2 * k')) γ
  have h3 := Nat.lt_mul_div_succ (2 ^ (2 * k')) h_det_ne_zero_hyp_26
  have constantZero : 0 < 2 ^ (2 * k') / γ := lt_of_lt_of_le (by positivity) h1
  generalize 2 ^ (2 * k') / γ = B at *
  have h4 : 2 ^ (2 * k') ≤ 2 * (γ * B) := by nlinarith
  refine ⟨B, _, constantZero, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3)) h4
  rw [e, mul_left_comm] at this
  omega

def IsCoreArithmeticLePred500 (C μ : ℕ) : ℕ := 2 * μ * combinatoricsGraphDef_290 C + 1

lemma core_arithmetic_le_lem_5164 {μ X k k' : ℕ} (core_arithmetic_ne_zero_lem_264 : 0 < μ) (linear_recurrence_eq_lem_476 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * combinatoricsGraphDef_290 C + 2) * μ ≤ X) : combinatoricsGraphDef_290 C * k + 1 ≤ IsCoreArithmeticLePred500 C μ * k' ∧ IsCoreArithmeticLePred500 C μ * k' + combinatoricsGraphDef_290 C * k + 1 ≤ X * k' ∧
      IsCoreArithmeticLePred500 C μ * (k' + 1) ≤ 2 * (2 * combinatoricsGraphDef_290 C + 1) * (k + 1) := by
  have a1 := Nat.mul_le_mul_left (combinatoricsGraphDef_290 C) h2
  have a2 := Nat.mul_le_mul_left (combinatoricsGraphDef_290 C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have polynomial_rings_le_lem_1128 : k' ≤ μ * k' := Nat.le_mul_of_pos_left _ core_arithmetic_ne_zero_lem_264
  have polynomial_rings_le_lem_1056 : IsCoreArithmeticLePred500 C μ * (k' + 1) ≤ IsCoreArithmeticLePred500 C μ * (2 * k') := Nat.mul_le_mul_left _ (by omega)
  rw [IsCoreArithmeticLePred500] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma artinGaloisDef_40 (H : IsCoreArithmeticLePred120 x c c₂ C) (H' : MatrixLinearReductionNs x C C') (E : IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (artinGaloisDef_132 : c ≤ x)
    (xC : x ≤ C) (h_le_hyp_3610 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (abelianHeightsDef_526 : 0 < r) (core_arithmetic_ne_zero_lem_264 : 0 < μ)
    (hX : (4 * combinatoricsGraphDef_290 C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀) (hw₀ : C' * (7 * T) ^ 5 ≤ w₀)
    (hT₀ : T ≤ w₀) (hΛ : matrixLinearDef_900 (x ^ l * w₀ * (x ^ r * (combinatoricsGraphDef_290 C * T))) ≤ Λ) (hκ : κ * μ ≤ k₀) (h_le_hyp_2576 : n ≤ κ)
    (h_step_hyp_44066 : r * C + 1 ≤ κ) (h_step_hyp_32334 : IsCoreArithmeticLePred500 C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    CoreArithmeticNs172 V MatrixLinearNs718 T h i₀ i₁ K (combinatoricsGraphDef_290 C) μ (3 * r) (32 * (2 * combinatoricsGraphDef_290 C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * IsCoreArithmeticLePred500 C μ * x ^ r * combinatoricsGraphDef_290 C)) k₀ W₀ v₁ := by
  intro i W k hi hk h_mem_hyp_2636 hW core_arithmetic_eq_lem_15176 hD
  have CoreArithmeticNs2858 : 10 ^ 8 ≤ T := E.2.2.1
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have x1 : 1 ≤ x := c1.trans artinGaloisDef_132
  have h_eq_hyp_8910 : 1 ≤ Λ := (tensor_liouville_le_lem_110 _).trans hΛ
  have h_le_hyp_548 : 60 ≤ combinatoricsGraphDef_290 C := Nat.le_add_left _ _
  have h_le_hyp_12858 : κ ≤ k / μ := (Nat.le_div_iff_mul_le core_arithmetic_ne_zero_lem_264).2 (by omega)
  have linear_recurrence_eq_lem_486 := Nat.mul_div_le k μ
  have matrix_linear_eq_lem_1882 := Nat.lt_mul_div_succ k core_arithmetic_ne_zero_lem_264
  generalize k / μ = k' at *
  have linear_recurrence_eq_lem_476 : 0 < k' := by omega
  have linear_recurrence_eq_lem_500 : k ≤ 2 * μ * k' := by linarith [Nat.mul_le_mul_left μ linear_recurrence_eq_lem_476]
  have linear_recurrence_eq_lem_320 : k' ≤ k := (Nat.le_mul_of_pos_left _ core_arithmetic_ne_zero_lem_264).trans linear_recurrence_eq_lem_486
  obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := core_arithmetic_le_lem_5164 core_arithmetic_ne_zero_lem_264 linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 hX
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩ := core_arithmetic_exists_lem_854 (C := C) (r := r) E.2.2.2.1 (h_le_hyp_2576.trans h_le_hyp_12858) (h_step_hyp_44066.trans h_le_hyp_12858)
  have h_eq_hyp_7516 : 0 < IsCoreArithmeticLePred500 C μ := Nat.succ_pos _
  generalize IsCoreArithmeticLePred500 C μ = L at *
  have h_lt_hyp_1638 : 0 < w₀ := by omega
  have h_le_hyp_6254 : T ≤ x ^ l * w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩ : ∃ β, β = x ^ l * w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ h_step_hyp_32334 h_le_hyp_6254
  have h_ne_zero_hyp_1158 : 0 < β := by omega
  obtain ⟨B, G, constantZero, MatrixLinearNs1222, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := convex_measure_mem_of_tendsto_log_lem (by positivity) h_eq_hyp_7516
    (h_step_hyp_32334.trans (Nat.pow_le_pow_right two_pos h_le_hyp_12858)) linear_recurrence_eq_lem_320
  obtain ⟨g, hg⟩ : ∃ g, g = c₂ ^ r * G * (2 * B) * β := ⟨_, rfl⟩
  rw [show G * (4 * β * c₂ ^ r * B) = 2 * g by rw [hg]; ring] at artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
  obtain ⟨b, hb⟩ : ∃ b, b = x ^ r * w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * L * x ^ r * combinatoricsGraphDef_290 C * convex_measure_eq_lem_7024 W k := ⟨_, rfl⟩
  rw [mul_assoc (_ * Λ) _ (convex_measure_eq_lem_7024 W k), ← hR] at hD ⊢
  have mvpolyPolyDef_388 : w ≤ combinatoricsGraphDef_290 C * k := le_trans (by omega) (Nat.mul_le_mul_left _ linear_recurrence_eq_lem_320)
  have mvpoly_poly_eq_lem_1986 : L * k' + combinatoricsGraphDef_290 C * k + 1 ≤ b := sqrtNormIntegralDef.trans (hb ▸ Nat.mul_le_mul_left _ complexAnalyticDef_66)
  have polynomial_rings_eq_lem_4406 : w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have polynomial_rings_eq_lem_3516 : b ≤ x ^ r * (combinatoricsGraphDef_290 C * T) := by rw [hb]; gcongr; exact mvpolyPolyDef_388.trans (by gcongr)
  have polynomial_rings_exists_lem_690 : b + 4 * k' + (2 * k + 3) ≤ 2 * b := by have := Nat.mul_le_mul_right k h_le_hyp_548; omega
  have core_arithmetic_le_lem_2090 : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k h_le_hyp_548; omega
  have ArtinGaloisNs1956 : W * L * (2 * g) * b ≤ R :=
    calc W * L * (2 * g) * b ≤ W * L * (8 * 2 ^ (2 * k)) * (x ^ r * (combinatoricsGraphDef_290 C * (k + 1))) := by
          rw [hb]; gcongr; exact mvpolyPolyDef_388.trans (by gcongr; omega)
      _ = R := by rw [hR, convex_measure_eq_lem_7024]; ring
  have ArtinGaloisNs2232 : convex_measure_eq_lem_7024 W k ≤ W * L * (2 * g) * w :=
    calc convex_measure_eq_lem_7024 W k = W * 2 ^ (2 * k) * (k + 1) := rfl
      _ ≤ W * (2 * g) * (L * w) := by
          gcongr
          · omega
          · exact core_arithmetic_le_lem_2090.trans (Nat.mul_le_mul_left _ complexAnalyticDef_66)
      _ = _ := by ring
  have e0 : c ^ r * (W * L * G) * 2 ^ (2 * k') = c ^ r * (W * L) * (8 * 2 ^ (2 * k)) := by rw [← coreArithmeticDef_2204]; ring
  have ArtinGaloisNs1226 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (combinatoricsGraphDef_290 C * k') ≤ R :=
    calc _ ≤ x ^ r * (W * L) * (8 * 2 ^ (2 * k)) * (combinatoricsGraphDef_290 C * (k + 1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, convex_measure_eq_lem_7024]; ring
  have h_le_hyp_4764 : R ≤ Λ * R := Nat.le_mul_of_pos_left _ h_eq_hyp_8910
  have IsCoreArithmeticLePred120 : W ≤ W * L := Nat.le_mul_of_pos_right _ h_eq_hyp_7516
  have h_le_hyp_228 : W ≤ W * L * G := IsCoreArithmeticLePred120.trans (Nat.le_mul_of_pos_right _ MatrixLinearNs1222)
  refine ⟨c ^ r * (W * L * G), h_le_hyp_228.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp MatrixLinearNs2108 => ?_⟩
  · calc convex_measure_eq_lem_7024 W k = 1 * W * (1 * 2 ^ (2 * k)) * (k + 1) := by rw [convex_measure_eq_lem_7024]; ring
      _ ≤ c ^ r * W * (8 * 2 ^ (2 * k)) * (L * (k' + 1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact core_arithmetic_le_lem_2090.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [convex_measure_eq_lem_7024, e0]; ring
  · calc 2 * convex_measure_eq_lem_7024 (c ^ r * (W * L * G)) k' = 16 * c ^ r * (W * 2 ^ (2 * k)) * (L * (k' + 1)) := by rw [convex_measure_eq_lem_7024, e0]; ring
      _ ≤ 16 * c ^ r * (W * 2 ^ (2 * k)) * (2 * (2 * combinatoricsGraphDef_290 C + 1) * (k + 1)) := by gcongr
      _ = _ := by rw [convex_measure_eq_lem_7024]; ring
  have coreArithmeticDef_430 : (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * R =
      (r * C + 2) * Λ * R + 2 * C' * l * Λ * R + 3 * 10 ^ 8 * (Λ * R) := by ring
  have e1 : c₂ ^ r * (W * L * G) * (2 * (2 * B * β)) = W * L * (2 * g) := by rw [hg]; ring
  have e2 : W * L * (2 * (c₂ ^ r * G * (2 * B))) * (x ^ l * (w₀ * b)) = W * L * (2 * g) * b := by rw [hg, hβ]; ring
  have matrix_linear_eq_lem_9940 : x ^ l * (w₀ * b) = β * b := by rw [hβ]; ring
  have matrix_linear_eq_lem_662 : c₂ ^ r * (2 * (2 * B * β)) = 4 * β * c₂ ^ r * B := by ring
  have artin_galois_eq_lem_4184 : c₂ ^ r * G * (2 * B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ h_ne_zero_hyp_1158
  have matrix_linear_eq_lem_266 : 2 * g ≤ 2 ^ (2 * k + 3) := by rw [pow_add]; omega
  have matrix_linear_eq_lem_11610 : 2 * (2 * B * β) ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (matrix_linear_eq_lem_662 ▸ g2)
  have v1 : (C' + 1) * v₀ ≤ W * L * (2 * g) * w := hv₁.trans (core_arithmetic_eq_lem_15176.trans ArtinGaloisNs2232)
  have matrix_linear_eq_lem_4104 : 0 < b := by omega
  have h_step_hyp_6068 : matrixLinearDef_900 (β * b) ≤ Λ := (core_arithmetic_le_lem_1328 (Nat.mul_le_mul_left _ polynomial_rings_eq_lem_3516)).trans hΛ
  have v2 : v₀ ≤ (C' + 1) * v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3 : C' * v₀ ≤ (C' + 1) * v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1 : C * R ≤ (r * C + 2) * Λ * R :=
    calc C * R = (1 * C + 0) * 1 * R := by ring
      _ ≤ _ := by gcongr <;> omega
  have MatrixLinearNs352 : C' * (2 * R) ≤ 2 * C' * l * Λ * R :=
    calc C' * (2 * R) = 2 * C' * 1 * 1 * R := by ring
      _ ≤ _ := by gcongr; omega
  have PolynomialRingsNs1402 : β ≤ 2 * B * β := Nat.le_mul_of_pos_left _ (by omega)
  have ComplexAnalyticNs18 := core_arithmetic_prop_lem_3204 H E c1 artinGaloisDef_132 xC h_le_hyp_3610 (U := W * L * G) (N := 2 * (2 * B * β)) (R := R) (Λ := Λ) abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 h_le_hyp_11112 hi
    (by omega) (matrix_linear_eq_lem_662 ▸ g2) (hW₁.trans (hW.trans h_le_hyp_228)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact ArtinGaloisNs1956)
    ArtinGaloisNs1226 (by omega)
    (hb ▸ (core_arithmetic_le_lem_1328 (Nat.le_mul_of_pos_left _ h_ne_zero_hyp_1158)).trans h_step_hyp_6068) MatrixLinearNs2108
  have coreArithmeticDef_2398 := core_arithmetic_prop_lem_186 H' E (i := i + (p.tensor_liouville_eq_lem + 3 * r)) (W := W * L) (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ matrix_linear_eq_lem_4104)) (hW₂.trans (hW.trans IsCoreArithmeticLePred120))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ polynomial_rings_eq_lem_4406))) (e2 ▸ ArtinGaloisNs1956) (by omega) (matrix_linear_eq_lem_9940 ▸ h_step_hyp_6068)
  rw [matrix_linear_eq_lem_9940] at coreArithmeticDef_2398
  rw [← hb, show c₂ ^ r * (W * L * G) = W * (L * (c₂ ^ r * G)) by ring] at ComplexAnalyticNs18
  have CoreArithmeticNs3758 := core_arithmetic_prop_lem_830 (N := 2 ^ (2 * k)) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (by positivity) h_ne_zero_hyp_1158 constantZero
    (by have : 2 * (c₂ ^ r * G * B * β) = g := by rw [hg]; ring
        omega) l1 mvpoly_poly_eq_lem_1986 (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)))
    (by omega)
    (calc _ ≤ 10 ^ 8 * (2 * L) * W * g * (2 * b) := by rw [← hg]; gcongr; omega
      _ = 2 * 10 ^ 8 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10 * L * W * g * (2 * b) := by rw [← hg]; gcongr
      _ = 10 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr) ComplexAnalyticNs18 coreArithmeticDef_2398 (core_arithmetic_prop_lem_3280 E.1 hi (by simp only [core_arithmetic_eq_lem_6138, matrixLinearDef_962]; omega))
  refine CoreArithmeticNs2008.mono CoreArithmeticNs3758 ?_ (core_arithmetic_prop_lem_3280 E.1 hi (by simp only [core_arithmetic_eq_lem_6138, matrixLinearDef_962]; omega)) le_rfl le_rfl le_rfl
  have IsFinrankSubmoduleAbsLePred : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  simp only [CoreArithmeticNs3738.Le, core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_eq_lem_19692, core_arithmetic_le_lem_5968, matrixLinearDef_962, coreArithmeticDef_430, mul_add K, mul_left_comm K (3 * 10 ^ 8)]
  omega

end CoreArithmeticNs796
end
end PlacedTensorLiouville.PlaquetteModels

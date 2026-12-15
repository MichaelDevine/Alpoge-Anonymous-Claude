module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe10Part2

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
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧
      G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧ 4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧
      G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have hM : γ ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left γ h_eq_hyp_7516).trans
    (h.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 2 * (k - k') + 3 + 2 * k' = 2 * k + 3 by omega, pow_add]; ring
  have hb : γ ≤ γ * (2 ^ (2 * k') / γ) := Nat.le_mul_of_pos_right γ (Nat.div_pos hM h_det_ne_zero_hyp_26)
  have hm := Nat.div_add_mod (2 ^ (2 * k')) γ
  have hl := Nat.mod_lt (2 ^ (2 * k')) h_det_ne_zero_hyp_26
  have hd := Nat.mul_div_le (2 ^ (2 * k')) γ
  refine ⟨2 ^ (2 * k') / γ, 2 ^ (2 * (k - k') + 3), Nat.div_pos hM h_det_ne_zero_hyp_26, by positivity,
    (Nat.le_div_iff_mul_le h_det_ne_zero_hyp_26).2 ?_, hd, e, ?_, ?_⟩
  · rw [two_mul, pow_add]; linarith [Nat.mul_le_mul_left (2 ^ k') h]
  · nlinarith [Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3))
      (show 2 ^ (2 * k') ≤ 2 * (γ * (2 ^ (2 * k') / γ)) by linarith)]
  · rw [← e]; exact Nat.mul_le_mul_left _ hd

def IsCoreArithmeticLePred500 (C μ : ℕ) : ℕ := 2 * μ * combinatoricsGraphDef_290 C + 1

lemma core_arithmetic_le_lem_5164 {μ X k k' : ℕ} (core_arithmetic_ne_zero_lem_264 : 0 < μ) (linear_recurrence_eq_lem_476 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * combinatoricsGraphDef_290 C + 2) * μ ≤ X) : combinatoricsGraphDef_290 C * k + 1 ≤ IsCoreArithmeticLePred500 C μ * k' ∧
      IsCoreArithmeticLePred500 C μ * k' + combinatoricsGraphDef_290 C * k + 1 ≤ X * k' ∧
      IsCoreArithmeticLePred500 C μ * (k' + 1) ≤ 2 * (2 * combinatoricsGraphDef_290 C + 1) * (k + 1) := by
  unfold IsCoreArithmeticLePred500
  generalize combinatoricsGraphDef_290 C = c at *
  have polynomial_rings_le_lem_1128 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ linear_recurrence_eq_lem_476
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left c h2,
    Nat.mul_le_mul_right k' hX, Nat.mul_le_mul_left c (polynomial_rings_le_lem_1128.trans h1)]

set_option maxHeartbeats 1000000 in
lemma artinGaloisDef_40 (H : IsCoreArithmeticLePred120 x c c₂ C) (H' : MatrixLinearReductionNs x C C') (E : IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n)
    (c1 : 1 ≤ c) (artinGaloisDef_132 : c ≤ x) (xC : x ≤ C) (h_le_hyp_3610 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (abelianHeightsDef_526 : 0 < r)
    (core_arithmetic_ne_zero_lem_264 : 0 < μ) (hX : (4 * combinatoricsGraphDef_290 C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀)
    (hw₀ : C' * (7 * T) ^ 5 ≤ w₀) (hT₀ : T ≤ w₀) (hΛ : matrixLinearDef_900 (x ^ l * w₀ * (x ^ r * (combinatoricsGraphDef_290 C * T))) ≤ Λ)
    (hκ : κ * μ ≤ k₀) (h_le_hyp_2576 : n ≤ κ) (h_step_hyp_44066 : r * C + 1 ≤ κ)
    (h_step_hyp_32334 : IsCoreArithmeticLePred500 C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    CoreArithmeticNs172 V MatrixLinearNs718 T h i₀ i₁ K (combinatoricsGraphDef_290 C) μ (3 * r) (32 * (2 * combinatoricsGraphDef_290 C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * IsCoreArithmeticLePred500 C μ * x ^ r * combinatoricsGraphDef_290 C)) k₀ W₀ v₁ := by
  intro i W k hi hk h_mem_hyp_2636 hW core_arithmetic_eq_lem_15176 hD
  have n0 := E.2.2.2.1
  have K0 := E.2.2.2.2.2.1
  have h_eq_hyp_7790 := E.2.2.1
  have x0 : 0 < x := by omega
  have ArtinGaloisNs842 := Nat.pow_le_pow_left artinGaloisDef_132 r
  have h_lt_hyp_856 : 0 < c ^ r := pow_pos (by omega) r
  have MatrixLinearSysNs : 0 < c₂ ^ r := pow_pos (by omega) r
  have h_le_hyp_548 : 60 ≤ combinatoricsGraphDef_290 C := by unfold combinatoricsGraphDef_290; omega
  have h_eq_hyp_8910 : 0 < Λ := (tensor_liouville_le_lem_110 _).trans hΛ
  obtain ⟨k', hk'⟩ : ∃ k', k / μ = k' := ⟨_, rfl⟩
  rw [hk']
  have h_le_hyp_13728 : μ * k' ≤ k := hk' ▸ Nat.mul_div_le k μ
  have core_arithmetic_eq_lem_1694 : k < μ * (k' + 1) := hk' ▸ Nat.lt_mul_div_succ k core_arithmetic_ne_zero_lem_264
  have h_eq_hyp_8836 : κ ≤ k' := hk' ▸ (Nat.le_div_iff_mul_le core_arithmetic_ne_zero_lem_264).2 (by omega)
  have h_le_hyp_916 : k' ≤ k := hk' ▸ Nat.div_le_self k μ
  have linear_recurrence_eq_lem_476 : 0 < k' := by omega
  have hμ1 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ linear_recurrence_eq_lem_476
  obtain ⟨L1, L2, ArtinGaloisNs1838⟩ := core_arithmetic_le_lem_5164 (C := C) (X := x ^ r) core_arithmetic_ne_zero_lem_264 linear_recurrence_eq_lem_476 h_le_hyp_13728 (by linarith) hX
  obtain ⟨w, h_step_hyp_41738, h_le_hyp_4810, h_step_hyp_59352, h_le_hyp_5788, hwc⟩ :=
    core_arithmetic_exists_lem_854 (C := C) (r := r) n0 (by omega : n ≤ k') (by omega)
  set L := IsCoreArithmeticLePred500 C μ with hL
  have h_eq_hyp_7516 : 0 < L := by rw [hL]; unfold IsCoreArithmeticLePred500; omega
  have h_ne_zero_hyp_1158 : 0 < x ^ l * w₀ := by have := Nat.le_mul_of_pos_left w₀ (pow_pos x0 l); omega
  obtain ⟨B, G, constantZero, MatrixLinearNs1222, h_log_hyp_276, h_mem_hyp_3356, hG, val_fld_2938, val_fld_4718⟩ := convex_measure_mem_of_tendsto_log_lem (γ := 4 * (x ^ l * w₀) * c₂ ^ r)
    (L := L) (Nat.mul_pos (by omega) MatrixLinearSysNs) h_eq_hyp_7516 (h_step_hyp_32334.trans (Nat.pow_le_pow_right (by norm_num) h_eq_hyp_8836)) h_le_hyp_916
  obtain ⟨R, hR⟩ : ∃ R, 8 * L * x ^ r * combinatoricsGraphDef_290 C * convex_measure_eq_lem_7024 W k = R := ⟨_, rfl⟩
  rw [mul_assoc _ (8 * L * x ^ r * combinatoricsGraphDef_290 C), hR] at hD ⊢
  have h_eq_hyp_8506 : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k h_le_hyp_548; omega
  have h_mem_hyp_3222 : w ≤ combinatoricsGraphDef_290 C * T := by have := Nat.mul_le_mul_left (combinatoricsGraphDef_290 C) (h_le_hyp_916.trans h_mem_hyp_2636); omega
  have hv₀ : (C' + 1) * v₀ ≤ convex_measure_eq_lem_7024 W k := hv₁.trans core_arithmetic_eq_lem_15176
  have hvol : convex_measure_eq_lem_7024 W k ≤ W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) := by
    have := Nat.mul_le_mul_left W (Nat.mul_le_mul (h_eq_hyp_8506.trans (Nat.mul_le_mul_left L h_le_hyp_5788))
      (show 2 ^ (2 * k) ≤ G * (4 * (x ^ l * w₀) * c₂ ^ r * B) by omega))
    unfold convex_measure_eq_lem_7024; linarith
  have h_step_hyp_25218 : W * L * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) * (x ^ r * w) ≤ R := by
    have := Nat.mul_le_mul_left (combinatoricsGraphDef_290 C) (show k' ≤ k + 1 by omega)
    have := Nat.mul_le_mul_left (W * L * x ^ r)
      (Nat.mul_le_mul (show w ≤ combinatoricsGraphDef_290 C * (k + 1) by omega) val_fld_4718)
    rw [← hR]; unfold convex_measure_eq_lem_7024; linarith
  have det_eq_lem_132 : x ^ r * w + 4 * k' + (2 * k + 3) ≤ 2 * (x ^ r * w) := by
    have := Nat.mul_le_mul_left (x ^ r) h_le_hyp_5788; have := Nat.mul_le_mul_right k h_le_hyp_548; omega
  have IsConvexMeasureExistsPred82 : c₂ ^ r * G * (2 * B) ≤ 4 * 2 ^ (2 * k) := by
    linarith [Nat.mul_le_mul_left (c₂ ^ r * G * B) (show 1 ≤ x ^ l * w₀ by omega)]
  have h_dvd_hyp_98 : 2 ^ (2 * k + 3) = 8 * 2 ^ (2 * k) := by rw [pow_add]; ring
  have h_le_hyp_9506 := Nat.le_mul_of_pos_right (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) h_eq_hyp_8910
  have hXC : C ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_left C abelianHeightsDef_526; omega
  have h_le_hyp_2674 : 2 * C' ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_right (2 * C') (show 0 < l by omega); omega
  have h_step_hyp_35444 := Nat.mul_le_mul_right v₀ (show C' ≤ C' + 1 by omega)
  have hxv := Nat.le_mul_of_pos_left (W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)))
    (pow_pos x0 r)
  have h_step_hyp_51218 := Nat.mul_le_mul_left (8 * (W * L * combinatoricsGraphDef_290 C * 2 ^ (2 * k)))
    (Nat.mul_le_mul ArtinGaloisNs842 (show k' ≤ k + 1 by omega))
  have h_le_hyp_5664 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k' ≤ 4 * k' by omega)
  have h_le_hyp_5804 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k + 3 ≤ 3 * T by omega)
  have hsA := Nat.mul_le_mul_left (10 ^ 8 * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀)))
    (Nat.mul_le_mul (show L + 1 ≤ 2 * L by omega) det_eq_lem_132)
  have h_le_hyp_12114 := Nat.mul_le_mul_left (10 * L * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀))) det_eq_lem_132
  have e1 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (k' + 1) =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (k' + 1)) := by rw [← hG]; ring
  have e2 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (combinatoricsGraphDef_290 C * k') =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (combinatoricsGraphDef_290 C * k')) := by rw [← hG]; ring
  have hle (q : CoreArithmeticNs3738) : q.Le q := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨c ^ r * (W * L * G), ?_, ?_, ?_, fun p hp MatrixLinearNs2108 => ?_⟩
  · linarith [Nat.le_mul_of_pos_left (W * L * G) h_lt_hyp_856,
      Nat.le_mul_of_pos_right W (Nat.mul_pos h_eq_hyp_7516 MatrixLinearNs1222)]
  · have := Nat.le_mul_of_pos_left (L * (k' + 1)) h_lt_hyp_856
    have := Nat.mul_le_mul_left L (show k' ≤ k' + 1 by omega)
    have := Nat.mul_le_mul_left (W * 2 ^ (2 * k))
      (show k + 1 ≤ 8 * (c ^ r * (L * (k' + 1))) by omega)
    unfold convex_measure_eq_lem_7024; rw [e1]; linarith
  · have := Nat.mul_le_mul_left (16 * c ^ r * (W * 2 ^ (2 * k))) ArtinGaloisNs1838
    unfold convex_measure_eq_lem_7024; rw [e1]; linarith
  have S := core_arithmetic_prop_lem_3204 H E c1 artinGaloisDef_132 xC h_le_hyp_3610 (U := W * L * G) (N := 2 * (2 * B * (x ^ l * w₀))) h_step_hyp_41738 h_le_hyp_4810
    h_step_hyp_59352 hwc hi (by omega) (by linarith)
    (by linarith [Nat.le_mul_of_pos_right W (Nat.mul_pos h_eq_hyp_7516 MatrixLinearNs1222)])
    (by linarith [Nat.mul_le_mul constantZero (hT₀.trans (Nat.le_mul_of_pos_left w₀ (pow_pos x0 l)))])
    (by have := Nat.le_mul_of_pos_left v₀ (Nat.succ_pos C'); linarith)
    (by linarith) (by rw [e2, ← hR]; unfold convex_measure_eq_lem_7024; linarith)
    ((Nat.mul_le_mul_right R hXC).trans hD)
    ((core_arithmetic_le_lem_1328 ((Nat.mul_le_mul_left _ h_mem_hyp_3222).trans (Nat.le_mul_of_pos_left _ h_ne_zero_hyp_1158))).trans hΛ) MatrixLinearNs2108
  have AbelianHeightsNs314 := core_arithmetic_prop_lem_186 H' E (i := i + (p.tensor_liouville_eq_lem + 3 * r)) (W := W * L)
    (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * (x ^ r * w)) (R := R) (by omega) (by omega) hl (by positivity)
    (by omega) (by omega) x0 (hn.mul_right _)
    (hw₀.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos x0 r) (by omega))))
    (hW₂.trans (hW.trans (Nat.le_mul_of_pos_right W h_eq_hyp_7516))) (by linarith) (by linarith)
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right R h_le_hyp_2674).trans hD))
    ((core_arithmetic_le_lem_1328 ((mul_assoc _ _ _).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_mem_hyp_3222)))).trans hΛ)
  have Rx := core_arithmetic_prop_lem_830 (G := c₂ ^ r * G) (β := x ^ l * w₀) (L := L) (B := B) (n := 2 * B) (d := k')
    (τ₁ := 4 * k') (τ₂ := 2 * k + 3) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (b := x ^ r * w)
    (b' := combinatoricsGraphDef_290 C * k) (N := 2 ^ (2 * k)) (W := W) (p := p + matrixLinearDef_962 K (3 * r) ((r * C + 2) * Λ * R))
    (q := matrixLinearDef_962 K (3 * l) (2 * C' * l * Λ * R)) (Nat.mul_pos MatrixLinearSysNs MatrixLinearNs1222) h_ne_zero_hyp_1158 constantZero (by linarith) L1
    (L2.trans (Nat.mul_le_mul_left _ h_le_hyp_5788)) (by omega)
    (by linarith [Nat.mul_le_mul_left (4 * B * (x ^ l * w₀)) MatrixLinearSysNs, Nat.zero_le (B * (x ^ l * w₀))])
    (IsConvexMeasureExistsPred82.trans (by rw [h_dvd_hyp_98]; omega))
    (by linarith) (by linarith)
    (ArtinGaloisNs42.mono S (hle _) (core_arithmetic_prop_lem_3280 E.1 hi (by simp only [core_arithmetic_eq_lem_6138, matrixLinearDef_962]; omega))
      (le_of_eq (by ring)) le_rfl le_rfl le_rfl)
    (ArtinGaloisNs42.mono AbelianHeightsNs314 (hle _) (core_arithmetic_prop_lem_3280 E.1 (by simp only [core_arithmetic_eq_lem_6138, matrixLinearDef_962]; omega)
      (by simp only [core_arithmetic_eq_lem_6138, matrixLinearDef_962]; omega))
      le_rfl (le_of_eq (by ring)) le_rfl (mul_assoc _ _ _).le)
    (core_arithmetic_prop_lem_3280 E.1 hi (by simp only [core_arithmetic_eq_lem_6138, matrixLinearDef_962]; omega))
  refine CoreArithmeticNs2008.mono Rx ?_ (core_arithmetic_prop_lem_3280 E.1 hi (by simp only [core_arithmetic_eq_lem_6138, matrixLinearDef_962]; omega)) le_rfl le_rfl le_rfl
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos K0 h_eq_hyp_8910)
  simp only [CoreArithmeticNs3738.Le, core_arithmetic_eq_lem_6138, core_arithmetic_eq_lem_11680, core_arithmetic_eq_lem_15422, core_arithmetic_eq_lem_19692, core_arithmetic_le_lem_5968, matrixLinearDef_962]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [Nat.zero_le (Λ * R)]

end CoreArithmeticNs796
end
end PlacedTensorLiouville.PlaquetteModels

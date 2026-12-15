module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem abs_le_lem_1040 {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) : Real.binEntropy τ ≤ 3 * τ ^ ((3 : ℝ) / 4) := by
  rcases h₀.eq_or_lt with rfl | hτ
  · simp
  have complex_analytic_lt_lem_12 : τ ^ ((3 : ℝ) / 4) = τ * τ ^ (-(1 : ℝ) / 4) := by
    rw [show (3 : ℝ) / 4 = 1 + (-(1 : ℝ) / 4) by norm_num, Real.rpow_add hτ, Real.rpow_one]
  have hneg : 0 < τ ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hτ _
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have diff_on_diff_exists_lem_8 : -Real.log τ ≤ 2 * τ ^ (-(1 : ℝ) / 4) := by
    have h := Real.log_le_sub_one_of_pos (x := τ ^ (-(1 : ℝ) / 4) / Real.exp 1) (by positivity)
    rw [Real.log_div hneg.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hτ] at h
    have hd : τ ^ (-(1 : ℝ) / 4) / Real.exp 1 ≤ τ ^ (-(1 : ℝ) / 4) / 2 :=
      div_le_div_of_nonneg_left hneg.le (by norm_num) he
    nlinarith
  have hA : -(τ * Real.log τ) ≤ 2 * τ ^ ((3 : ℝ) / 4) := by
    rw [complex_analytic_lt_lem_12]; nlinarith
  have hB : -((1 - τ) * Real.log (1 - τ)) ≤ τ := by
    rcases h₁.eq_or_lt with rfl | hlt
    · simp
    have h1 : 0 < 1 - τ := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : (1 - τ) * (1 - (1 - τ)⁻¹) = -τ := by field_simp; ring
    nlinarith
  have hC : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hτ h₁ (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    simpa using this
  have h_step_hyp_50860 : Real.binEntropy τ = -(τ * Real.log τ) + -((1 - τ) * Real.log (1 - τ)) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]; ring
  rw [h_step_hyp_50860]; linarith

theorem convex_measure_le_lem_1186 {S τ' h : ℝ} (hS : 100 ≤ S) (h_step_hyp_15398 : 0 ≤ τ') (hτ : τ' ≤ 5 * tau_2 S) (hh₀ : 0 ≤ h)
    (hh : h ≤ S) : 4 * S * S * artinGaloisDef_72 τ' h ≤ S⁻¹ ^ 4 := by
  have hSp : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hSp
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have h_mvpoly_poly_hyp_42 : S = u⁻¹ := by rw [hu, inv_inv]
  have h_step_hyp_13324 : τ' ≤ 5 * u ^ 20 := by simpa [tau_2, hu] using hτ
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ 5 * u ^ 15 := by
    calc τ' ^ ((3 : ℝ) / 4) ≤ (5 * u ^ 20) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_step_hyp_15398 h_step_hyp_13324 (by norm_num)
      _ = 5 ^ ((3 : ℝ) / 4) * u ^ 15 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast u 20, ← Real.rpow_mul hu0.le]
        norm_num
      _ ≤ 5 * u ^ 15 := by
        gcongr
        calc (5 : ℝ) ^ ((3 : ℝ) / 4) ≤ 5 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 5 := Real.rpow_one 5
  have h_step_hyp_7972 : τ' * h ≤ 5 * u ^ 19 := by
    calc τ' * h ≤ 5 * u ^ 20 * S := mul_le_mul h_step_hyp_13324 hh hh₀ (by positivity)
      _ = 5 * u ^ 19 := by rw [h_mvpoly_poly_hyp_42]; field_simp
  have h_lt_hyp_562 : u ^ 19 ≤ u ^ 15 / 5 := by
    have : u ^ 4 ≤ 1 / 5 := by
      calc u ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
        _ ≤ 1 / 5 := by norm_num
    have h_norm_lt_hyp_10 : 0 < u ^ 15 := by positivity
    calc u ^ 19 = u ^ 15 * u ^ 4 := by ring
      _ ≤ u ^ 15 * (1 / 5) := by gcongr
      _ = u ^ 15 / 5 := by ring
  have hx : 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := by nlinarith
  have hx0 : 0 ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h := by positivity
  have hk : artinGaloisDef_72 τ' h ≤ u ^ 6 / 4 := by
    rw [artinGaloisDef_72, Real.sqrt_le_left]
    · have h3 : u ^ 3 ≤ 1 / 256 := by
        calc u ^ 3 ≤ (1 / 100) ^ 3 := by gcongr
          _ ≤ 1 / 256 := by norm_num
      calc 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := hx
        _ = 16 * u ^ 3 * u ^ 12 := by ring
        _ ≤ 16 * (1 / 256) * u ^ 12 := by gcongr
        _ = (u ^ 6 / 4) ^ 2 := by ring
    · positivity
  calc 4 * S * S * artinGaloisDef_72 τ' h ≤ 4 * S * S * (u ^ 6 / 4) := by gcongr
    _ = u ^ 4 := by rw [h_mvpoly_poly_hyp_42]; field_simp

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.log_card_le_of_prime_zmod_lem (w : CombinatoricsGraphNs232) (P : Nat.Primes) {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α))
    {ϱ : ℝ} (h_lt_hyp_82 : ∀ α m μ, (a α m μ : ℝ) ≤ ϱ) {E E' : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o)
    (h_exp_le_hyp_114 : MatrixLinearNs1134 fun o α => E' α o) {τ' : ℝ} (h_step_hyp_15398 : 0 ≤ τ') (hτ₁ : τ' ≤ 1) (hτ : ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ E' α o) ≤ τ') :
    dist (w.ideal_mem_of_mvpoly_poly_lem P n a E) (w.ideal_mem_of_mvpoly_poly_lem P n a E') ≤ 4 * ϱ * Fintype.card σ * artinGaloisDef_72 τ' (n * Real.log P) := by
  have hu := (convex_measure_iff_lem_316.1 hE).1
  have hu' := (convex_measure_iff_lem_316.1 h_exp_le_hyp_114).1
  have h_abs_hyp_36 : ∀ α, dist (w.cone_2 P n (a α) (E α)) (w.cone_2 P n (a α) (E' α)) ≤
      4 * ϱ * artinGaloisDef_72 τ' (n * Real.log P) := by
    intro α
    have h_lt_hyp_1714 : 0 ≤ ϱ := le_trans (a α 0 0).2 (h_lt_hyp_82 α 0 0)
    have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 τ' (n * Real.log P) := Real.sqrt_nonneg _
    unfold CombinatoricsGraphNs232.cone_2
    split_ifs with h7
    · rw [(Core.convex_measure_eq_lem_1636 _).dist_eq]
      have hm := AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_106 (S := w.sys P h7) (ha α) (ϱ := ϱ.toNNReal)
        (fun μ _ => (Real.le_toNNReal_iff_coe_le h_lt_hyp_1714).2 (h_lt_hyp_82 α 0 μ)) (hu α) (hu' α)
      rw [Real.coe_toNNReal _ h_lt_hyp_1714] at hm
      refine hm.trans ?_
      gcongr
      have hloc : Loc fun o => E α o - E' α o :=
        ((hu α).1.mvpoly_poly_eq_lem_28 (hu' α).1).comp fun x : ZMod ((P : ℕ) ^ n) × ZMod ((P : ℕ) ^ n) => x.1 - x.2
      have hF := log_card_ne_lem_2 hloc 0
      have hpr : (card_abs_prod_le_lem fun o => E α o - E' α o ≠ 0) = card_abs_prod_le_lem fun o => E α o ≠ E' α o :=
        CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => sub_ne_zero
      rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
      have h0 := CombinatoricsGraphNs104.convex_measure_le_lem_3616 (fun o => E α o ≠ E' α o)
      have h1 := CombinatoricsGraphNs104.convex_measure_le_lem_142 (fun o => E α o ≠ E' α o)
      have hb := abs_le_lem_1040 h0 h1
      have hr : (card_abs_prod_le_lem fun o => E α o ≠ E' α o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow h0 (hτ α) (by norm_num)
      have hl : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
      rw [artinGaloisDef_72]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
    · rw [dist_self]; positivity
  calc dist (w.ideal_mem_of_mvpoly_poly_lem P n a E) (w.ideal_mem_of_mvpoly_poly_lem P n a E')
      ≤ ∑ α ∈ Finset.univ, dist (w.cone_2 P n (a α) (E α)) (w.cone_2 P n (a α) (E' α)) := sum_le_lem_206 _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * artinGaloisDef_72 τ' (n * Real.log P) := Finset.sum_le_sum fun α _ => h_abs_hyp_36 α
    _ = 4 * ϱ * Fintype.card σ * artinGaloisDef_72 τ' (n * Real.log P) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Family

theorem log_le_of_ncard_lem {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ : Type} {Z Z' : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hZ' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) {τ' : ℝ} (h_step_hyp_15398 : 0 ≤ τ')
    (hτ₁ : τ' ≤ 1) (hτ : card_abs_prod_le_lem (fun o => Z o ≠ Z' o) ≤ τ') :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ≤ 2 * artinGaloisDef_72 τ' (Real.log N) := by
  have hq : ∀ {A B : towerBound → Γ}, Loc A → Loc B → (Set.range A).ncard ≤ N → card_abs_prod_le_lem (fun o => A o ≠ B o) ≤ τ' →
      H (mvpoly_poly_eq_lem_28 A B) - H B ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N := by
    intro A B hA hB h_mem_hyp_2742 hAB
    have hf := log_ne_of_ncard_lem hA hB h_mem_hyp_2742
    have h0 := CombinatoricsGraphNs104.convex_measure_le_lem_3616 (fun o => A o ≠ B o)
    have h1 := CombinatoricsGraphNs104.convex_measure_le_lem_142 (fun o => A o ≠ B o)
    have hb := abs_le_lem_1040 h0 h1
    have hr : (card_abs_prod_le_lem fun o => A o ≠ B o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hAB (by norm_num)
    have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_right hAB hl]
  have hswap : H (mvpoly_poly_eq_lem_28 Z' Z) = H (mvpoly_poly_eq_lem_28 Z Z') := by
    apply le_antisymm
    · exact log_card_sum_le_lem_82 (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hZ') fun ω ω' h => by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · exact log_card_sum_le_lem_82 (hZ'.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82) fun ω ω' h => by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h1 := hq IsConvexMeasureExistsPred82 hZ' hN hτ
  have hτ' : card_abs_prod_le_lem (fun o => Z' o ≠ Z o) ≤ τ' := by
    rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => ne_comm]; exact hτ
  have h2 := hq hZ' IsConvexMeasureExistsPred82 hN' hτ'
  rw [hswap] at h2
  calc dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ≤ √(H (mvpoly_poly_eq_lem_28 Z Z') - H Z') + √(H (mvpoly_poly_eq_lem_28 Z Z') - H Z) := convex_measure_le_lem_2762 IsConvexMeasureExistsPred82 hZ'
    _ ≤ √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) + √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) :=
        add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    _ = 2 * artinGaloisDef_72 τ' (Real.log N) := by rw [artinGaloisDef_72]; ring

end AnalyticZeroFree

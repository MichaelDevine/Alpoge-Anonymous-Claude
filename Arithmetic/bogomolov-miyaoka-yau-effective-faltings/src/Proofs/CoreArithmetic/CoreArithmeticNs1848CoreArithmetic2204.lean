import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.AbelianHeights.PolynomialRingsNs1034AbelianHeightsLe
import Proofs.AbelianHeights.PolynomialRingsNs1034AbelianHeights134
import Proofs.PolynomialRings.PolynomialRingsNs1034PolynomialRingsLePart2
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CoreArithmetic.EffectiveFormCoreArithmetic3714
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart3
import Proofs.CoreArithmetic.Arithmetic2CoreArithmetic326

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.E Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_prop_lem_2204 {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop} (hG : CoreArithmeticNs3170 G) {k n : ℕ} (hk : k ≤ n)
    (h : CoreArithmeticNs3494 (jump^[k] G) P) : CoreArithmeticNs3494 (jump^[n] G) P := fun G' h' => h G' fun b => by
  have := hG.core_arithmetic_le_lem_2706 k (n - k) b
  rw [Nat.add_sub_cancel' hk] at this
  exact this.trans (h' b)

theorem core_arithmetic_prop_lem_1476 (gate : IsCoreArithmeticEqPred1408) (core_arithmetic_eq_lem_13418 : IsCoreArithmeticEqPred3054) (all : IsCoreArithmeticEqPred2134)
    (quot : CoreArithmeticNs3532) (field : CoreArithmeticNs2490) (product : IsCoreArithmeticEqPred2878) (next : IsCoreArithmeticEqPred872)
    (polynomialRingsDef_506 : CoreArithmeticNs2904) (zero : CoreArithmeticNs3000) (forms : IsCoreArithmeticEqPred1378) (card_le_lem_860 : IsCoreArithmeticEqPred1236)
    (mvpolyPolySuppDef_58 : IsCoreArithmeticEqPred2840) (root : IsCoreArithmeticEqPred1870) (lang : CoreArithmeticNs514) (good : IsCoreArithmeticEqPred892)
    (prime_eq_of_computable_lem_2 : IsComputableEqPred24) (le : IsCoreArithmeticLePred498) : IsComputableEqPred30 := by
  refine ⟨good, prime_eq_of_computable_lem_2, fun G' hG' => ?_⟩
  obtain ⟨h₀, hc⟩ := core_arithmetic_le_lem_3196 constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326
  have above : ∀ b, jump^[8] (baseBound constantZero blockSize) b ≤ G' b := fun b => (le b).trans (hG' b)
  generalize baseBound constantZero blockSize = G at h₀ hc above
  have h_step_hyp_26604 : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, CoreArithmeticNs274 k P → k ≤ 8 → P G' := fun hP hk =>
    core_arithmetic_prop_lem_2204 h₀ hk (hP G h₀ hc) G' above
  exact ⟨h_step_hyp_26604 core_arithmetic_eq_lem_13418 (by norm_num), h_step_hyp_26604 all (by norm_num), h_step_hyp_26604 quot le_rfl, h_step_hyp_26604 field le_rfl, h_step_hyp_26604 gate (by norm_num),
    h_step_hyp_26604 product le_rfl, h_step_hyp_26604 next le_rfl, h_step_hyp_26604 polynomialRingsDef_506 le_rfl, h_step_hyp_26604 zero le_rfl, h_step_hyp_26604 forms le_rfl, h_step_hyp_26604 card_le_lem_860 le_rfl,
    h_step_hyp_26604 mvpolyPolySuppDef_58 le_rfl, h_step_hyp_26604 root le_rfl, h_step_hyp_26604 lang le_rfl⟩

theorem core_arithmetic_eq_lem_5430 (mono : PolynomialRingsNs276) : IsCoreArithmeticEqPred2984 := by
  intro blocks G G' hL quot card_le_lem_860 mvpolyPolySuppDef_58 d
  have hN := Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034.abelian_heights_le_lem_886 blocks G G^[99] ⟨hL.1, fun _ => le_rfl⟩ quot card_le_lem_860
    mvpolyPolySuppDef_58
  exact mono d _ _ _ _ (fun n => hL.2 (n + d)) (fun n => hL.2 (n + d))
    (Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034.polynomial_rings_eq_lem_4914 Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034.abelian_heights_eq_lem_1814 _ d
      (hL.1.iterate (by norm_num)) hN)

theorem core_arithmetic_prop_lem_3688 (base : CoreArithmeticNs1656) (prime_eq_of_computable_lem_2 : IsComputableEqPred140) (adjoin : IsCoreArithmeticEqPred2946)
    (pole : IsCoreArithmeticEqPred2960) (tower : IsCoreArithmeticEqPred784) (all : IsCoreArithmeticEqPred1920) (quot : CoreArithmeticNs1804)
    (field : CoreArithmeticNs394) (matrix_linear_dvd_of_ideal_prime_lem : IsCoreArithmeticEqPred2130) (lang : IsCoreArithmeticEqPred1030) (combinatorics_graph_eq_lem_5172 : IsCoreArithmeticEqPred1708)
    (root : IsCoreArithmeticEqPred1922) (minpoly : IsCoreArithmeticEqPred1298) (transfer : IsCoreArithmeticEqPred2598) (kernel : IsCoreArithmeticEqPred608)
    (relative : IsCoreArithmeticEqPred1074) (push : CoreArithmeticNs1068) : IsComputableEqPred54 := by
  have hconst : coreArithmeticDef_2614 = jump^[10] coreArithmeticDef_936 := rfl
  refine ⟨hconst ▸ base.1.abs_le_lem_2052 10, prime_eq_of_computable_lem_2, ?_⟩
  rw [hconst]
  have hA : IsCoreArithmeticEqPred1716 coreArithmeticDef_936 := base
  generalize coreArithmeticDef_936 = A at hA
  intro G hG
  have h_step_hyp_46032 : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, IsCoreArithmeticEqPred2882 k P → k ≤ 10 → P G := fun hP hk =>
    core_arithmetic_prop_lem_2204 hA.1 hk (hP A hA) G hG
  have polyPrimeDef_4 : ∀ {P : (ℕ → ℕ) → Prop}, CoreArithmeticNs3494 A P → P G := fun hP =>
    core_arithmetic_prop_lem_2204 (k := 0) hA.1 (Nat.zero_le 10) hP G hG
  exact ⟨polyPrimeDef_4 hA.2.1, polyPrimeDef_4 hA.2.2.1, h_step_hyp_46032 adjoin (by norm_num), polyPrimeDef_4 hA.2.2.2, h_step_hyp_46032 pole (by norm_num),
    h_step_hyp_46032 tower (by norm_num), h_step_hyp_46032 all (by norm_num), h_step_hyp_46032 quot le_rfl, h_step_hyp_46032 field le_rfl, h_step_hyp_46032 matrix_linear_dvd_of_ideal_prime_lem le_rfl,
    h_step_hyp_46032 (P := fun G => Lang.IsLogHeightFinrankLePred16 G G) lang le_rfl, h_step_hyp_46032 combinatorics_graph_eq_lem_5172 (by norm_num), h_step_hyp_46032 root (by norm_num), h_step_hyp_46032 minpoly (by norm_num),
    h_step_hyp_46032 transfer (by norm_num), h_step_hyp_46032 kernel (by norm_num), h_step_hyp_46032 relative (by norm_num), h_step_hyp_46032 push (by norm_num)⟩

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848

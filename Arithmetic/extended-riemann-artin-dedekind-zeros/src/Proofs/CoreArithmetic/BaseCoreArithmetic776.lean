module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs130

theorem core_arithmetic_prop_lem_776 {ce c c' : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hS : ConvexMeasureNs1532.LogStruct46 ce c B x sc h)
    (hx : 0 ≤ x) (val_fld_5822 : 1 ≤ sc.T) (hc : c' ≤ c) : ConvexMeasureNs1532.LogStruct46 ce c' B x sc h := by
  have h_mem_hyp_1064 : 1 ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_step_hyp_26740 : 1 ≤ h := h_mem_hyp_1064.trans hS.prop_fld_1688
  have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have val_fld_2938 : 1 ≤ sc.G := (one_le_pow₀ h_mem_hyp_2814).trans hS.prop_fld_2206
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  refine { hS with artin_galois_le_lem_1846 := ?_, prop_fld_1688 := ?_, convex_measure_le_lem_1784 := ?_, prop_fld_1558 := ?_, thin := ?_, prop_fld_2206 := ?_, prop_fld_1084 := ?_ }
  · rcases le_total x 1 with hx1 | hx1
    · exact (pow_le_one₀ hx hx1).trans val_fld_5822
    · exact (pow_le_pow_right₀ hx1 hc).trans hS.artin_galois_le_lem_1846
  · exact (pow_le_pow_right₀ val_fld_5822 hc).trans hS.prop_fld_1688
  · exact (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hS.convex_measure_le_lem_1784
  · exact (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hS.prop_fld_1558
  · have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos val_fld_2864 c') (pow_le_pow_right₀ val_fld_5822 hc)
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hS.prop_fld_2206
  · exact (pow_le_pow_right₀ val_fld_2938 hc).trans hS.prop_fld_1084

theorem CoreArithmeticNs1966.mono {ce C c C' c' : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h η ε Θ : ℝ} {m κ kl val_fld_1420 N R : ℕ}
    (hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R) (hx : 0 ≤ x) (hC : C' ≤ C) (hc : c' ≤ c) :
    CoreArithmeticNs1966 ce C' c' B x sc h η ε Θ m κ kl val_fld_1420 N R := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have val_fld_5822 : 1 ≤ sc.T := (one_le_pow₀ h_le_hyp_10286).trans hS.prop_fld_1952
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388, core_arithmetic_eq_lem_9966, artin_galois_ne_zero_lem_80⟩ := hS.wide
  have h_le_hyp_2972 : 1 ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β := (one_le_pow₀ val_fld_5822).trans complexAnalyticDef_128
  have h_mem_hyp_3552 : 1 ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have hκ : 1 ≤ κ := by
    rw [hS.prop_fld_498]
    exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2)
  have h_card_le_hyp_188 : (1 : ℝ) ≤ (κ : ℝ) * m :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hκ) (Nat.one_le_cast.mpr hS.m_pos)
  have h_step_hyp_31332 : (C' : ℝ) ≤ C := Nat.cast_le.mpr hC
  refine
    { hS with
      prime_val_lt_lem_2 := core_arithmetic_prop_lem_776 hS.prime_val_lt_lem_2 hx val_fld_5822 hc
      wide := ?_
      prop_fld_1720 := ?_
      prop_fld_1952 := ?_
      prop_fld_1402 := ?_
      convex_measure_le_lem_1188 := ?_
      prop_fld_1190 := ?_ }
  · refine ⟨abelianHeightsDef_260, complexAnalyticDef_38, (pow_le_pow_right₀ val_fld_5822 hc).trans complexAnalyticDef_128, (pow_le_pow_right₀ h_mem_hyp_3552 hc).trans complexAnalyticDef_66,
      (pow_le_pow_right₀ h_mem_hyp_3552 hc).trans h_le_hyp_11112, mvpolyPolyDef_388, ?_, artin_galois_ne_zero_lem_80⟩
    have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos val_fld_2864 c') (pow_le_pow_right₀ val_fld_5822 hc)
    intro P hP
    obtain ⟨h1, h2⟩ := core_arithmetic_eq_lem_9966 P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ h_mem_hyp_3552 hc).trans hS.prop_fld_1720
  · exact (pow_le_pow_right₀ h_le_hyp_10286 hc).trans hS.prop_fld_1952
  · exact h_step_hyp_31332.trans hS.prop_fld_1402
  · refine le_trans ?_ hS.convex_measure_le_lem_1188
    have hε := hS.ε_pos
    have h1 : ((C' : ℝ) / ε) ^ (2 * m) ≤ ((C : ℝ) / ε) ^ (2 * m) := by gcongr
    have h2 : ((κ : ℝ) * m) ^ C' ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ h_card_le_hyp_188 hC
    have h3 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
    gcongr
  · refine le_trans ?_ hS.prop_fld_1190
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_10286 hC) (NNReal.coe_nonneg _)

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem CoreArithmeticNs3078.mono {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ}
    [NeZero q] [NeZero q₁] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e D' R' o' ν' lo' U' δ' h_step_hyp_37284 Λ' e' : ℝ}
    (I : CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e) (hD : D ≤ D') (hR : R ≤ R')
    (ho : o ≤ o') (hν : ν ≤ ν') (hlo : lo ≤ lo') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ h_step_hyp_37284)
    (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    ∃ I' : CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D' R' o' ν' lo' U' δ' h_step_hyp_37284 S Λ' e', I'.y = I.y := by
  refine
    ⟨{ prop_fld_1368 := I.prop_fld_1368
       prop_fld_376 := I.prop_fld_376
       prop_fld_1660 := I.prop_fld_1660
       prop_fld_1416 := I.prop_fld_1416
       y := I.y
       rat := PolynomialRingsNs52.witt_subspace_prop_lem_1006 I.rat hR hD ho
       abs_le_lem_2132 := I.abs_le_lem_2132.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := PolynomialRingsNs52.convex_measure_prop_lem_278 I.mod hΛ he
       val_fld_4388 := I.val_fld_4388 }, rfl⟩
  intro Q _ hQ diff_on_diff_exists_lem_8 J
  exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (I.abv Q hQ (fun α => ⟨hlo.trans (diff_on_diff_exists_lem_8 α).1, (diff_on_diff_exists_lem_8 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end ArtinDedekindLSeries.Base

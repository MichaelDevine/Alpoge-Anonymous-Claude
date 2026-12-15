module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1226
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2154
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart16
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CardEq48
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart34
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2550
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_le_lem_1002 (hH : IsExpGaloisExistsPred L) : ∃ h_le_hyp_2566 : ℕ, 10 ≤ h_le_hyp_2566 ∧ ∀ c₂ : ℕ, h_le_hyp_2566 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
      σ = 1 →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, letI := U.lv.prop_fld_1292; ∀ p (hp : p ∈ Ps),
      artinGaloisDef_1226 w J X V U.lv.MatrixLinearNs1282 s p ≤ artinGaloisDef_124 sc g iA Θ s p := by
  obtain ⟨h_le_hyp_2566, h_step_hyp_48100, hG⟩ := ArtinGaloisNs1740.artin_galois_le_lem_414 hH
  refine ⟨h_le_hyp_2566, h_step_hyp_48100, fun c₂ hc₂ cF hcF => ?_⟩
  obtain ⟨h_step_hyp_27440, hG'⟩ := hG c₂ hc₂ cF hcF
  clear hG
  obtain ⟨h_step_hyp_60394, hN⟩ := ArtinGaloisNs1740.artin_galois_le_lem_2390 (L := L) c₂ cF
  refine ⟨max (max h_step_hyp_27440 h_step_hyp_60394) 10, fun c hc => ?_⟩
  have hcg : h_step_hyp_27440 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have core_arithmetic_mem_lem_832 : h_step_hyp_60394 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_le_hyp_7092 : 10 ≤ c := le_trans (le_max_right _ _) hc
  intro w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hC hσ U p hp
  letI := U.lv.prop_fld_1292
  have h_le_hyp_14072 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) ≤ sc.T ^ 3 := by
    have h2 := hN c core_arithmetic_mem_lem_832 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hC hσ U
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) := convex_measure_eq_zero_lem_728 _
    by_contra hcon
    push_neg at hcon
    have : (sc.T ^ 3) ^ 2 < norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) ^ 2 := by
      have h3 : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  clear hN
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_61750 : sc.T ^ c ≤ g.β := hC.exp_eventually_lem_18.1.2.2.2.1
  have hβ : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 h_le_hyp_7092) h_step_hyp_61750
  have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := lt_of_lt_of_le (by positivity) hβ
  have val_fld_6406 : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  have h_step_hyp_5732 := (convex_measure_iff_lem_316 (E := fun α o => (X α o, V α o))).1 hC.deriv_norm_eventually_lem
  have h_det_hyp_82 : ∀ α, MatrixLinearNs1134 (X α) := fun α => MatrixLinearNs1134.computable_eq_lem_10 (h_step_hyp_5732.1 α)
  have h_step_hyp_38152 : CombinatoricsGraphNs454 X := AnalyticZeroFree.core_arithmetic_eq_lem_23552 h_step_hyp_5732.2 (fun α (x : convexMeasureDef_696 w.D (q α) × Θ α) => x.1)
  have hX : MatrixLinearNs1134 fun o α => X α o := convex_measure_iff_lem_316.2 ⟨h_det_hyp_82, h_step_hyp_38152⟩
  obtain ⟨s', hs'⟩ : ∃ s' : κ → ℝ≥0, s' = fun α => (s α p).toNNReal := ⟨_, rfl⟩
  have h_step_hyp_17096 : ∀ α, (s' α : ℝ) = s α p := fun α => by
    rw [hs']; exact Real.coe_toNNReal _ (hC.weights α p).1
  obtain ⟨val_fld_2002, h_le_hyp_2948⟩ : ∃ m : ℝ≥0, m = Finset.univ.sup s' := ⟨_, rfl⟩
  have hle : ∀ α, s' α ≤ val_fld_2002 := fun α => h_le_hyp_2948 ▸ Finset.le_sup (Finset.mem_univ α)
  obtain ⟨t, ht⟩ : ∃ t : κ → ℝ≥0, t = fun α => s' α / val_fld_2002 := ⟨_, rfl⟩
  have hst : s' = val_fld_2002 • t := by
    funext α
    rw [ht, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : val_fld_2002 = 0
    · have : s' α = 0 := le_antisymm (h0 ▸ hle α) (by positivity)
      rw [this, h0, zero_mul]
    · exact (mul_div_cancel₀ _ h0).symm
  have core_arithmetic_eq_lem_1284 : ∀ α, t α ≤ 1 := fun α => by rw [ht]; exact div_le_one_of_le₀ (hle α) (by positivity)
  have h_le_hyp_7004 : (val_fld_2002 : ℝ) ≤ g.β * sc.T := by
    have : val_fld_2002 ≤ (g.β * sc.T).toNNReal :=
      h_le_hyp_2948 ▸ Finset.sup_le fun α _ => by rw [hs']; exact Real.toNNReal_le_toNNReal (hC.weights α p).2
    have h' := NNReal.coe_le_coe.2 this
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  have h_step_hyp_15028 := ArtinGaloisNs1740.artin_galois_prop_lem_1444 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hC U p
  have mvpoly_poly_ideal_exists_lem_42 := ArtinGaloisNs1740.artin_galois_le_lem_1910 w p X hX (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) s' t val_fld_2002 hst
  have h_step_hyp_4224 := hG' c hcg w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hC hσ U p hp t core_arithmetic_eq_lem_1284
  clear hG'
  have h_step_hyp_13524 : artinGaloisDef_440 w p U.lv.prop_fld_274 Sum.inl t = coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (X α)) t := by
    have hE : ∀ α, artinGaloisDef_854 p (U.lv.prop_fld_274 (Sum.inl α)) = artinGaloisDef_854 p (X α) := fun α => by rw [U.lv.prop_fld_1042]; rfl
    unfold artinGaloisDef_440
    exact congrArg (fun F => coreArithmeticDef_1216 (w.A.res p.1.P) F t) (funext hE)
  rw [h_step_hyp_13524] at h_step_hyp_4224
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) :=
    ArtinGaloisNs1740.card_eq_lem_48 p fun a => by
      have := (hC.IsDisjointAbsPrimeEventuallyPred p hp).1 a
      rwa [hσ, one_smul] at this
  rw [hcard] at h_step_hyp_4224
  have h_mem_hyp_3636 : norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274).matrix_linear_eq_lem_3254 ≤ sc.T ^ 3 := le_trans (FilteredRingGrading.matrix_linear_le_lem_668 (ConvexMeasureNs826.sum_mem_lem_2074.trans w.W.mass) _) h_step_hyp_16176
  have val_fld_2826 : U.sc₂.T ^ (-10 : ℤ) ≤ ((sc.T ^ 4)⁻¹) ^ 2 := by
    rw [val_fld_6406, show ((sc.T ^ 30) ^ (-10 : ℤ)) = (sc.T ^ 300)⁻¹ by rw [zpow_neg, zpow_ofNat, ← pow_mul], inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have h_step_hyp_4904 : 0 ≤ U.sc₂.T ^ (-10 : ℤ) := by rw [val_fld_6406]; positivity
  have hsq : √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 4)⁻¹ := by
    calc √(U.sc₂.T ^ (-10 : ℤ)) ≤ √(((sc.T ^ 4)⁻¹) ^ 2) := Real.sqrt_le_sqrt val_fld_2826
      _ = (sc.T ^ 4)⁻¹ := Real.sqrt_sq (by positivity)
  have h_exp_hyp_182 : U.sc₂.T ^ (-10 : ℤ) ≤ (sc.T ^ 8)⁻¹ := by
    calc _ ≤ ((sc.T ^ 4)⁻¹) ^ 2 := val_fld_2826
      _ = (sc.T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_step_hyp_43784 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) ≤ 2 * (sc.T ^ 3)⁻¹ := by
    have h1 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 3)⁻¹ := by
      calc sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ sc.T * (sc.T ^ 4)⁻¹ := by gcongr
        _ = (sc.T ^ 3)⁻¹ := by field_simp
    have h2 : (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
    linarith
  have h_le_hyp_11320 : 0 ≤ sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by positivity
  have hsum : (val_fld_2002 : ℝ) * ∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← h_step_hyp_17096 α, hst, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  have hs0 : (0 : ℝ) ≤ val_fld_2002 := val_fld_2002.2
  have hb : (w.norm_iff_lem p).b (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) ((w.norm_iff_lem p).nu_2 (artinGaloisDef_800 w p X s')) ≤
      ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) + g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * sc.T ^ 3 := by
    refine mvpoly_poly_ideal_exists_lem_42.trans ?_
    have hm : (val_fld_2002 : ℝ) * tensorLiouvilleDef_126 (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)) (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (X α)) t) ≤
        (val_fld_2002 : ℝ) * (∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) +
          (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hs0
      linarith [h_step_hyp_4224]
    have matrix_linear_eq_zero_lem_508 : (val_fld_2002 : ℝ) * (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ)) ≤ g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) :=
      mul_le_mul h_le_hyp_7004 h_step_hyp_43784 h_le_hyp_11320 (by positivity)
    rw [mul_add, hsum] at hm
    linarith
  have h_sum_eq_hyp_20 : s' = fun α => (s α p).toNNReal := hs'
  rw [h_sum_eq_hyp_20] at hb
  have hR : artinGaloisDef_124 sc g iA Θ s p = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
      g.β / sc.T := by
    simp only [artinGaloisDef_124, mul_add, Finset.sum_add_distrib]
    ring
  have hη : 0 ≤ g.η := le_trans (by positivity) hC.eta
  have h_log_hyp_580 : 0 ≤ Real.log (g.β * sc.T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ val_fld_5822) hβ) val_fld_5822)
  have h_prod_mem_hyp_4 : 0 ≤ ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) := by
    refine Finset.sum_nonneg fun α _ => ?_
    have := (hC.weights α p).1
    positivity
  have h_step_hyp_47216 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * (2 * sc.T ^ 3) ≤ g.β / sc.T := by
    have e1 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) = 2 * g.β / sc.T ^ 2 := by field_simp
    have a1 : 2 * g.β / sc.T ^ 2 ≤ g.β / (2 * sc.T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ g.β * sc.T * (sc.T - 4) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have core_arithmetic_eq_lem_23628 : (8 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    have h_sum_mem_hyp_106 : 8 * sc.T ^ 4 ≤ sc.T ^ 10 := by
      calc 8 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by positivity)
        _ = sc.T ^ 10 := by ring
    have a2 : 2 * (2 * sc.T ^ 3) ≤ g.β / (2 * sc.T) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have a3 : g.β / (2 * sc.T) + g.β / (2 * sc.T) = g.β / sc.T := by field_simp; ring
    rw [e1]
    linarith
  have val_fld_5644 : 0 ≤ sc.T ^ 3 := by positivity
  rw [hR]
  linarith [h_step_hyp_15028, hb, h_step_hyp_47216, h_prod_mem_hyp_4]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

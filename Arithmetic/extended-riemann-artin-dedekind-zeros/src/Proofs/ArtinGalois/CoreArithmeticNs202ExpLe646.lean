module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesAbelianHeightsNs136
public import Proofs.ArtinGalois.QuantitativeGaloisDegStruct
public import Proofs.ArtinGalois.QuantitativeConvexMeasureLog
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ArtinGalois.ArtinGaloisNs978LogAbsLe
public import Proofs.ArtinGalois.QuantitativeExpLe168

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_le_lem_646 (w₀ : CombinatoricsGraphNs232 L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (h : ℝ),
      w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → GaloisStruct6 w c B x sc h') ∧
      ∀ g : CoreArithmeticNs2422, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.ArtinGaloisNs2642 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  exact ArtinGaloisNs978.exp_le_lem_646 L w₀ c c' hc

theorem artin_galois_prop_lem_2866 {w : CombinatoricsGraphNs232 L} {c c' : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hc : c' ≤ c)
    (hx : 1 ≤ x) (hs : GaloisStruct6 w c B x sc h) : GaloisStruct6 w c' B x sc h := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6
  have h_step_hyp_26740 : 1 ≤ h := (one_le_pow₀ val_fld_5822).trans hs.prop_fld_1688
  have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have hp2 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_2814 hc
  have val_fld_2938 : 1 ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  refine ⟨⟨(pow_le_pow_right₀ hx hc).trans hs.artin_galois_le_lem_1846, hs.n_eq, hs.tot_deg_le_lem_36.trans hinv, hs.prop_fld_1580, hs.prop_fld_1028,
    deriv_coeff_nat_deg_le_lem_6.trans hs.prop_fld_1688, hp2.trans hs.convex_measure_le_lem_1784, hp2.trans hs.prop_fld_1558, hs.prop_fld_1294, ?_, hs.artin_galois_le_lem_1012, hs.log_le_fld_68, hp2.trans hs.prop_fld_2206,
    (pow_le_pow_right₀ val_fld_2938 hc).trans hs.prop_fld_1084⟩, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs718.mono w hinv hs.val_fld_2066, hs.artin_galois_le_lem_1856⟩
  intro P hP
  exact ⟨(hs.thin P hP).1,
    (hs.thin P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem log_card_le_lem_22 (hH : IsExpGaloisExistsPred L) (c₁ : ℕ) : ∃ c' : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    (sc.T ^ c₁)⁻¹ ≤ sc.e → w.ArtinGaloisNs2642 c' sc g sc.T → (g.β * sc.T) ^ c' ≤ sc.G →
    sc.τ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal) (q : ℕ) [NeZero q],
      (∀ τ, ConvexMeasureNs1910 sc.n (a τ)) → (∀ τ, g.CoreArithmeticNs2604 (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q → 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.PolynomialRingsNs1196 sc q a) := by
  obtain ⟨cH, h_ne_zero_hyp_124⟩ := hH c₁
  refine ⟨cH + 40, ?_⟩
  intro w sc g h_ideal_eq_hyp_18 hW hG hτ h_mem_hyp_2884 a q _ ha h_mem_hyp_1824 hle prod_prop_lem h_eq_hyp_4374 hq
  have h_le_hyp_13692 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have val_fld_2864 : 0 < sc.T := by linarith
  obtain ⟨⟨hK, h_le_hyp_7728, h_step_hyp_61750, hlo, hΛ, -, -, -⟩, h_step_hyp_55688, prop_fld_2202⟩ := id hW
  have h_le_hyp_2972 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le h_step_hyp_61750
  have h_mem_hyp_3552 : 1 < g.β * sc.T := by nlinarith
  have h_le_hyp_4640 : 0 < g.β * sc.T := by linarith
  have h_step_hyp_51980 : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ h_mem_hyp_3552.le (by omega)
  have mvpolyPolyIdealDef_116 : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_step_hyp_14712 : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972.le) _
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_log_le_hyp_608 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_log_hyp_70 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left h_log_le_hyp_608 core_arithmetic_eq_lem_3242) hq
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp polynomial_rings_eq_lem_1442).1 h_log_hyp_70
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.computable_exists_lem_38 P hP).2
  have hW' : w.ArtinGaloisNs2642 cH sc g sc.T := CombinatoricsGraphNs232.ArtinGaloisNs2642.convex_measure_prop_lem_1146 w hW val_fld_5822 (by omega)
  have h_mem_hyp_784 : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_step_hyp_51980 (pow_nonneg hY _)).trans prod_prop_lem
  have hR : sc.T ^ cH ≤ sc.G := mvpolyPolyIdealDef_116.trans (h_step_hyp_14712.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_le_hyp_2972.le (by omega)) mvpolyPolyIdealDef_116 (by positivity) (by positivity)
  have h_step_hyp_7826 : w.ArtinGaloisNs846 sc.ω := CombinatoricsGraphNs232.ArtinGaloisNs718.artin_galois_le_lem_506 w h_step_hyp_55688
  have hsupp : ∀ convexMeasureDef_462 m μ, a convexMeasureDef_462 m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro convexMeasureDef_462 m μ hμ
    obtain ⟨i, hi, h_step_hyp_31552⟩ : ∃ i < g.K, μ ∈ g.absDef_114 i := by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      exact hμ ((h_mem_hyp_1824 convexMeasureDef_462).2 m μ coeff_ne_zero_of_val_lem)
    obtain ⟨h_step_hyp_22498, h_step_hyp_37794⟩ := h_step_hyp_31552
    have hη := g.val_fld_6058
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_hyp_37794
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans h_le_hyp_7728
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ h_mem_hyp_3552 (by omega)
      _ ≤ sc.lo := hlo
  have coreArithmeticDef_826 : ∀ convexMeasureDef_462 : L ≃ₐ[ℚ] L, Nonempty (w.ConvexMeasureNs1206 sc convexMeasureDef_462 q (a convexMeasureDef_462)) := by
    intro convexMeasureDef_462
    obtain ⟨J⟩ := h_ne_zero_hyp_124 w convexMeasureDef_462 sc g hW' (a convexMeasureDef_462) q (ha convexMeasureDef_462) (h_mem_hyp_1824 convexMeasureDef_462) (hle convexMeasureDef_462) h_mem_hyp_784 hq'
    obtain ⟨J', -⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.mono w J hR hB h_ideal_eq_hyp_18 hτ h_ideal_eq_hyp_18
    exact ⟨⟨J', h_step_hyp_7826, ha convexMeasureDef_462, hle convexMeasureDef_462, hsupp convexMeasureDef_462, h_eq_hyp_4374, hq⟩⟩
  exact ⟨fun convexMeasureDef_462 => Classical.choice (coreArithmeticDef_826 convexMeasureDef_462)⟩

theorem artin_galois_le_lem_2848 (g : CoreArithmeticNs2422) {m : ℕ} (f : ℤ → ℕ) (hfm : ∀ i, f i ≤ m)
    (hf : ∀ i, f i ≠ 0 → 0 ≤ i ∧ i < g.K) :
    ConvexMeasureNs1910 m (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 f) g.β g.η) ∧ g.CoreArithmeticNs2604 (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 f) g.β g.η) ∧
      ∀ j μ, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 f) g.β g.η j μ ≤ 1 := by
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have h_step_hyp_17614 : ∀ (μ : ℝ), 0 < μ → ∀ i : ℕ,
      μ ∈ g.absDef_114 i ↔ ⌈Real.log (μ / g.β) / g.η⌉ = (i : ℤ) + 1 := by
    intro μ hμ i
    have hq : 0 < μ / g.β := div_pos hμ hβ
    rw [Int.ceil_eq_iff, CoreArithmeticNs2422.absDef_114, Set.mem_Ioc]
    push_cast
    rw [add_sub_cancel_right, lt_div_iff₀ hη, div_le_iff₀ hη]
    have e1 : g.β * Real.exp (i * g.η) < μ ↔ (i : ℝ) * g.η < Real.log (μ / g.β) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hβ, mul_comm (Real.exp _) g.β]
    have e2 : μ ≤ g.β * Real.exp ((i + 1) * g.η) ↔ Real.log (μ / g.β) ≤ ((i : ℝ) + 1) * g.η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hβ, mul_comm (Real.exp _) g.β]
    rw [e1, e2]
  have h_step_hyp_58706 : ∀ i : ℕ, ∀ μ ∈ g.absDef_114 i, 0 < μ := fun i μ hμ =>
    lt_trans (mul_pos hβ (Real.exp_pos _)) hμ.1
  have h_step_hyp_36364 : ∀ j (i : ℕ), ∀ μ ∈ g.absDef_114 i,
      AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 f) g.β g.η j μ = if j < f i then 1 else 0 := by
    intro j i μ hμ
    have h0 := h_step_hyp_58706 i μ hμ
    have hc := (h_step_hyp_17614 μ h0 i).1 hμ
    simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, AbelianHeightsNs136.IsCoreArithmeticLtPred22, if_pos h0, hc, add_sub_cancel_right]
  have h_step_hyp_25532 : ∀ j μ, (∀ i < g.K, μ ∉ g.absDef_114 i) → AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 f) g.β g.η j μ = 0 := by
    intro j μ hμ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
    split_ifs with h0 hj
    · exfalso
      set k : ℤ := ⌈Real.log (μ / g.β) / g.η⌉ - 1 with hk
      have core_arithmetic_eq_zero_lem_46 : f k ≠ 0 := by omega
      obtain ⟨core_arithmetic_exists_lem_758, h_le_hyp_14978⟩ := hf k core_arithmetic_eq_zero_lem_46
      have matrix_linear_eq_lem_14132 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg core_arithmetic_exists_lem_758
      refine hμ k.toNat (by omega) ((h_step_hyp_17614 μ h0 k.toNat).2 ?_)
      rw [matrix_linear_eq_lem_14132, hk]
      ring
    · rfl
    · rfl
  refine ⟨⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_,
    fun j μ hμ => h_step_hyp_25532 j μ hμ⟩, fun j μ => ?_⟩
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable (fun k : ℤ => if j < f (k - 1) then (1 : NNReal) else 0)).comp
      (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
    split_ifs <;> simp
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact zero_le _ | omega
  · funext μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
    split_ifs with h0 hj
    · have := hfm (⌈Real.log (μ / g.β) / g.η⌉ - 1)
      omega
    · rfl
    · rfl
  · rw [h_step_hyp_36364 j i μ hμ, h_step_hyp_36364 j i μ' hμ']
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
    split_ifs <;> simp


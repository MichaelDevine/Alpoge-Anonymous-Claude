module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

theorem exp_le_lem_168 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : IsExpGaloisExistsPred L) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.ArtinGaloisNs2642 c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], ConvexMeasureNs1910 sc.n a → g.CoreArithmeticNs2604 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.ConvexMeasureNs1206 sc β q a) := by
  obtain ⟨cH, hH⟩ := h 1
  refine ⟨cH + 40, ?_⟩
  intro w β sc g T' hT h_ideal_eq_hyp_18 hW hG hτ h_mem_hyp_2884 a q _ ha h_mem_hyp_1824 hle prod_prop_lem hq
  have h_le_hyp_13692 : 100 ≤ T' := sc.artin_galois_le_lem_1846.trans hT
  have val_fld_5822 : 1 ≤ T' := by linarith
  have val_fld_2864 : 0 < T' := by linarith
  obtain ⟨⟨hK, h_le_hyp_7728, h_step_hyp_61750, hlo, hΛ, -, -, -⟩, h_step_hyp_55688, prop_fld_2202⟩ := id hW
  have h_le_hyp_2972 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < T') (by omega)).trans_le h_step_hyp_61750
  have h_mem_hyp_3552 : 1 < g.β * T' := by nlinarith
  have h_le_hyp_4640 : 0 < g.β * T' := by linarith
  have h_step_hyp_51980 : (g.β * T') ^ cH ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_mem_hyp_3552.le (by omega)
  have mvpolyPolyIdealDef_116 : T' ^ cH ≤ T' ^ (cH + 40) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_step_hyp_14712 : T' ^ (cH + 40) ≤ (g.β * T') ^ (cH + 40) :=
    pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972.le) _
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ T' := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans prop_fld_2202)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_log_le_hyp_608 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_log_hyp_70 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left h_log_le_hyp_608 core_arithmetic_eq_lem_3242) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.computable_exists_lem_38 P hP).2
  have h_eq_hyp_8132 : (T' / T'⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc T' ^ (2 * 20) ≤ (g.β * T') ^ (2 * 20) :=
          pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972.le) _
      _ ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_mem_hyp_3552.le (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let sc' : CoreArithmeticNs3364 :=
    { ω := sc.ω, n := sc.n, T := T', e := T'⁻¹, τ := (T'⁻¹ / T') ^ 4, G := T', lo := sc.lo, Y := sc.Y,
      computable_exists_lem_38 := sc.computable_exists_lem_38, core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838, log_le_fld_60 := sc.log_le_fld_60.trans hT, artin_galois_le_lem_1846 := h_le_hyp_13692,
      polynomial_rings_le_lem_1844 := le_rfl, polynomial_rings_lt_lem_40 := inv_pos.2 val_fld_2864, tot_deg_le_lem_36 := (one_div T').ge, core_arithmetic_lt_lem_244 := by positivity,
      prop_fld_2020 := le_rfl, prop_fld_1558 := h_eq_hyp_8132 }
  have hW' : w.ArtinGaloisNs2642 cH sc' g sc'.T := (CombinatoricsGraphNs232.ArtinGaloisNs2642.convex_measure_prop_lem_1146 w hW val_fld_5822 (by omega) : w.ArtinGaloisNs2642 cH sc g T')
  have h_mem_hyp_784 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_step_hyp_51980 (pow_nonneg hY _)).trans prod_prop_lem
  have hq' : (q : ℝ) ≤ Real.exp sc'.T := (Real.log_le_iff_le_exp polynomial_rings_eq_lem_1442).1 (h_log_hyp_70.trans hT)
  obtain ⟨J⟩ := hH w β sc' g hW' a q ha h_mem_hyp_1824 hle h_mem_hyp_784 hq'
  have hR : T' ^ cH ≤ sc.G := mvpolyPolyIdealDef_116.trans (h_step_hyp_14712.trans hG)
  have hB : g.β * T' ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_le_hyp_2972.le (by omega)) (mvpolyPolyIdealDef_116) (by positivity) (by positivity)
  have he : (T' ^ 1)⁻¹ ≤ sc.e := by rwa [pow_one]
  have hτ' : sc.τ ≤ (T' ^ (4 * 1 + 4))⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  obtain ⟨J', -⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.mono w J hR hB he hτ' he
  have h_step_hyp_7826 : w.ArtinGaloisNs846 sc.ω := CombinatoricsGraphNs232.ArtinGaloisNs718.artin_galois_le_lem_506 w h_step_hyp_55688
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro m μ hμ
    obtain ⟨i, hi, h_step_hyp_31552⟩ : ∃ i < g.K, μ ∈ g.absDef_114 i := by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      exact hμ (h_mem_hyp_1824.2 m μ coeff_ne_zero_of_val_lem)
    obtain ⟨h_step_hyp_22498, h_step_hyp_37794⟩ := h_step_hyp_31552
    have hη := g.val_fld_6058
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_hyp_37794
      _ ≤ g.β * T' := by gcongr; exact e2.trans h_le_hyp_7728
      _ < (g.β * T') ^ (cH + 40) := lt_self_pow₀ h_mem_hyp_3552 (by omega)
      _ ≤ sc.lo := hlo
  have h_eq_hyp_4374 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q := by
    have h2 : (g.β * T') ^ 2 ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_mem_hyp_3552.le (by omega)
    have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
    have h_le_hyp_14990 : 10 ≤ g.β * T' := by nlinarith
    have h_step_hyp_48100 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * T') ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * T' * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1696.le
        _ = 10 * (g.β * T') := by ring
        _ ≤ (g.β * T') * (g.β * T') := mul_le_mul_of_nonneg_right h_le_hyp_14990 h_le_hyp_4640.le
        _ = (g.β * T') ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * T') ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * T') ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul h_mem_hyp_2884 prod_prop_lem (by positivity) sc.core_arithmetic_lt_lem_244.le
  exact ⟨{ toArtinGaloisNs814 := J', artin_galois_le_lem_506 := h_step_hyp_7826, convex_measure_eq_lem_2594 := ha, le_one := hle, supp := hsupp, «hat» := h_eq_hyp_4374,
            log_le_fld_12 := hq }⟩

end AnalyticZeroFree.Field.Quantitative

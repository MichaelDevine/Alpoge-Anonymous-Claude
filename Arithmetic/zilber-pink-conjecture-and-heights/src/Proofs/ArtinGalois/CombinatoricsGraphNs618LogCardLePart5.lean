module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart35
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

namespace ArtinGaloisNs1656

theorem log_card_le_lem_290 (hH : IsExpGaloisExistsPred L) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) (s : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs2642 cF s g s.T →
      (g.β * s.T) ^ cF ≤ s.G → s.e = (s.T ^ a)⁻¹ → s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ → g.β⁻¹ ≤ s.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], ConvexMeasureNs1910 s.n b → g.CoreArithmeticNs2604 b → (∀ m μ, b m μ ≤ 1) →
        s.Y ^ s.n * (g.β * s.T) ^ cF ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ s.T →
        Nonempty (w.ConvexMeasureNs1206 s β q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w β s g hW hG he hτ h_mem_hyp_2884 b q _ hb h_mem_hyp_1824 hle prod_prop_lem hq
  have h_le_hyp_13692 : 100 ≤ s.T := s.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ s.T := by linarith
  have val_fld_2864 : 0 < s.T := by linarith
  obtain ⟨⟨-, h_le_hyp_7728, h_step_hyp_61750, hlo, -, -, -, -⟩, h_step_hyp_55688, prop_fld_2202⟩ := id hW
  have h_le_hyp_2972 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < s.T) (by omega)).trans_le h_step_hyp_61750
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have h_mem_hyp_3552 : 1 < g.β * s.T := by nlinarith
  have h_le_hyp_4640 : 0 < g.β * s.T := by linarith
  have h_step_hyp_51980 : (g.β * s.T) ^ cH ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ h_mem_hyp_3552.le (by omega)
  have mvpolyPolyIdealDef_116 : s.T ^ cH ≤ s.T ^ (cH + 40) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_step_hyp_14712 : s.T ^ (cH + 40) ≤ (g.β * s.T) ^ (cH + 40) :=
    pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972.le) _
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.convex_measure_le_lem_1108
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ s.T := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans prop_fld_2202)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_log_le_hyp_608 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_log_hyp_70 : Real.log q ≤ s.T := le_trans (le_mul_of_one_le_left h_log_le_hyp_608 core_arithmetic_eq_lem_3242) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := s.ω.S) (f := s.ω.w) (by rw [s.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have hY : 0 ≤ s.Y := le_trans (by positivity) (s.computable_exists_lem_38 P hP).2
  have hW' : w.ArtinGaloisNs2642 cH s g s.T := CombinatoricsGraphNs232.ArtinGaloisNs2642.convex_measure_prop_lem_1146 w hW val_fld_5822 (by omega)
  have h_mem_hyp_784 : s.Y ^ s.n * (g.β * s.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_step_hyp_51980 (pow_nonneg hY _)).trans prod_prop_lem
  have hq' : (q : ℝ) ≤ Real.exp s.T := (Real.log_le_iff_le_exp polynomial_rings_eq_lem_1442).1 h_log_hyp_70
  obtain ⟨J⟩ := hS w β s g hW' b q hb h_mem_hyp_1824 hle h_mem_hyp_784 hq'
  have hR : s.T ^ cH ≤ s.G := mvpolyPolyIdealDef_116.trans (h_step_hyp_14712.trans hG)
  have hB : g.β * s.T ^ cH ≤ s.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_le_hyp_2972.le (by omega)) mvpolyPolyIdealDef_116 (by positivity) (by positivity)
  have matrix_linear_eq_zero_lem_1192 : (s.T ^ a)⁻¹ ≤ s.e := he.ge
  obtain ⟨J', -⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.mono w J hR hB matrix_linear_eq_zero_lem_1192 hτ matrix_linear_eq_zero_lem_1192
  have h_step_hyp_7826 : w.ArtinGaloisNs846 s.ω := CombinatoricsGraphNs232.ArtinGaloisNs718.artin_galois_le_lem_506 w h_step_hyp_55688
  have hsupp : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < s.lo := by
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
      _ ≤ g.β * s.T := by gcongr; exact e2.trans h_le_hyp_7728
      _ < (g.β * s.T) ^ (cH + 40) := lt_self_pow₀ h_mem_hyp_3552 (by omega)
      _ ≤ s.lo := hlo
  have h_eq_hyp_4374 : 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n ≤ s.τ * q := by
    have h2 : (g.β * s.T) ^ 2 ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ h_mem_hyp_3552.le (by omega)
    have h_le_hyp_14990 : 10 ≤ g.β * s.T := by nlinarith
    have h_step_hyp_48100 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * s.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * s.T * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1696.le
        _ = 10 * (g.β * s.T) := by ring
        _ ≤ (g.β * s.T) * (g.β * s.T) := mul_le_mul_of_nonneg_right h_le_hyp_14990 h_le_hyp_4640.le
        _ = (g.β * s.T) ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * s.Y ^ s.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * s.T) ^ (cH + 40) * s.Y ^ s.n := by gcongr
      _ = g.β⁻¹ * (s.Y ^ s.n * (g.β * s.T) ^ (cH + 40)) := by ring
      _ ≤ s.τ * q := mul_le_mul h_mem_hyp_2884 prod_prop_lem (by positivity) s.core_arithmetic_lt_lem_244.le
  exact ⟨{ toArtinGaloisNs814 := J', artin_galois_le_lem_506 := h_step_hyp_7826, convex_measure_eq_lem_2594 := hb, le_one := hle, supp := hsupp, «hat» := h_eq_hyp_4374,
            log_le_fld_12 := hq }⟩

end ArtinGaloisNs1656

namespace ArtinGaloisNs2016

open Classical in
theorem zmod_eq_lem_188 (hH : IsExpGaloisExistsPred L) (a : ℕ) :
    ∃ linearRecurrenceDef_38 : ℕ, ∀ {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {sumDef_204 : κ → ℕ}
      [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364), linearRecurrenceDef_38 ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s s₁ : CoreArithmeticNs3364, IsArtinGaloisEqPred1792 D a s → IsArtinGaloisEqPred1026 s s₁ →
    ∃ (prop_fld_1008 : ∀ α, w.ConvexMeasureNs1206 s₁ 1 (sumDef_204 α) (D.g.sumDef_520 (D.iA α) (D.artinGaloisDef_970 α)))
      (JB : ∀ α, w.ConvexMeasureNs1206 s D.σ matrix_linear_exists_lem_1364 ((D.scheme_eq_lem_284 α).IsSumLtPred4 (D.iA α)))
      (h_step_hyp_10880 : ∀ α, w.ConvexMeasureNs1206 s D.σ (sumDef_204 α) ((D.scheme_eq_lem_284 α).IsSumLtPred4 (D.iA α)))
      (_ : ∀ α, w.PolynomialRingsNs1196 s (D.M α) (fun τ' => (artinGaloisDef_316 D.σ (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)) ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)) τ').convex_measure_eq_lem_2594)),
      (∀ α, (prop_fld_1008 α).Y = (D.prop_fld_1008 α).Y) ∧ ∀ α, (JB α).Y = (D.JB α).Y := by
  obtain ⟨cF, hF⟩ := ArtinGaloisNs1656.log_card_le_lem_290 hH a
  refine ⟨cF + 4 * a + 4, ?_⟩
  intro w c c₁ k κ _ _ sumDef_204 _ matrix_linear_exists_lem_1364 _ D h_step_hyp_17692 hk hc s s₁ h_step_hyp_51928 h_step_hyp_19804
  obtain ⟨hω, hn, hlo, hY, hT, hτ, hG, he, -⟩ := h_step_hyp_51928
  obtain ⟨hn₁, hω₁, hT₁, he₁, hτ₁, hG₁, h_lt_hyp_32, h_eq_hyp_166⟩ := h_step_hyp_19804
  obtain ⟨h_inj_hyp_50, h_step_hyp_43634, ilo, iY, h_step_hyp_49034, h_step_hyp_31310, h_step_hyp_57754, h_step_hyp_37272, matrix_linear_eq_lem_2184, h_step_hyp_58696, h_step_hyp_24168, h_step_hyp_33180, h_step_hyp_49364⟩ := D.val_fld_4912
  have hc1 : 1 ≤ c := le_trans (Nat.le_add_left 1 _) hc
  have hcF : cF ≤ c₁ := by omega
  have ha4 : 4 * a + 4 ≤ c₁ := by omega
  have matrix_linear_eq_lem_13314 : a ≤ c₁ := by omega
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by omega
  have core_arithmetic_le_lem_1142 : D.sc.n ≠ 0 := by have := D.sc.core_arithmetic_le_lem_838; omega
  have h_le_hyp_13692 : (100 : ℝ) ≤ D.sc.T := D.sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < D.sc.T := by linarith
  obtain ⟨⟨-, -, -, h_step_hyp_61750, h_le_hyp_15048, -, -, -, -⟩, -, -, h_step_hyp_40126⟩ := D.exp_eventually_lem_18
  have h_le_hyp_2972 : 1 < D.g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < D.sc.T) (by omega)).trans_le h_step_hyp_61750
  have h_ne_zero_hyp_1696 : 0 < D.g.β := by linarith
  have h_ne_zero_hyp_798 : D.g.β ≠ 0 := h_ne_zero_hyp_1696.ne'
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.convex_measure_le_lem_1108
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ D.sc.T :=
    hdc.trans ((le_self_pow₀ (core_arithmetic_eq_lem_3242.trans hdc) (by norm_num)).trans h_step_hyp_40126)
  have h_mem_hyp_3552 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have h_le_hyp_4640 : 0 < D.g.β * D.sc.T := by linarith
  have h_le_hyp_14990 : 10 ≤ D.g.β * D.sc.T := by nlinarith
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := D.sc.ω.S) (f := D.sc.ω.w)
    (by rw [D.sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have h_le_hyp_11368 : 1 ≤ D.sc.Y :=
    ((one_le_pow₀ h_mem_hyp_3552).trans h_le_hyp_15048).trans ((D.sc.computable_exists_lem_38 P hP).1.trans (D.sc.computable_exists_lem_38 P hP).2)
  have h_lt_hyp_922 : 0 ≤ D.sc.Y ^ D.sc.n := pow_nonneg (by linarith) _
  have h_le_hyp_1904 : 1 ≤ D.val_fld_3164.T := by linarith [D.val_fld_3164.artin_galois_le_lem_1846]
  have h_lt_hyp_1860 : 0 < D.val_fld_3164.T := by linarith
  have h_le_hyp_4896 : D.sc.T ≤ D.val_fld_3164.T := by rw [h_step_hyp_49034]; exact le_self_pow₀ (by linarith) core_arithmetic_exists_lem_758
  have h_le_hyp_11088 : 1 ≤ D.g.β * D.val_fld_3164.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972.le h_le_hyp_1904
  have h_le_hyp_1006 : D.sc.e ≤ (D.val_fld_3164.T ^ a)⁻¹ := by
    have h1 : 1 ≤ D.val_fld_3164.T ^ c₁ := one_le_pow₀ h_le_hyp_1904
    calc D.sc.e ≤ D.val_fld_3164.T ^ c₁ * D.sc.e := le_mul_of_one_le_left D.sc.polynomial_rings_lt_lem_40.le h1
      _ ≤ D.val_fld_3164.e := h_step_hyp_58696
      _ = (D.val_fld_3164.T ^ c₁)⁻¹ := matrix_linear_eq_lem_2184
      _ ≤ (D.val_fld_3164.T ^ a)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h_le_hyp_1904 matrix_linear_eq_lem_13314)
  have h_eq_hyp_3642 : D.sc.G ≤ D.val_fld_3164.G := by
    have h1 : 1 ≤ D.val_fld_3164.T ^ c₁ := one_le_pow₀ h_le_hyp_1904
    have h_ne_zero_hyp_1506 : 0 ≤ D.sc.G := by linarith [D.sc.polynomial_rings_le_lem_1844]
    exact (le_mul_of_one_le_left h_ne_zero_hyp_1506 h1).trans h_step_hyp_24168
  have h_step_hyp_15424 : ∀ α, D.N₀ ≤ D.M α ∧ D.M α ≤ sumDef_204 α ∧ sumDef_204 α ≤ matrix_linear_exists_lem_1364 := by
    intro α
    have h_mem_hyp_18 := NeZero.ne (sumDef_204 α)
    have h_step_hyp_45578 := NeZero.ne matrix_linear_exists_lem_1364
    have hu : 0 < D.u α := Nat.pos_of_ne_zero fun h => h_mem_hyp_18 (by rw [D.prop_fld_952 α, h]; simp)
    have hm0 : 0 < w.m0 := Nat.pos_of_ne_zero fun h => h_mem_hyp_18 (by rw [D.prop_fld_952 α, h]; simp)
    have hv₁ : 0 < D.v₁ := Nat.pos_of_ne_zero fun h => h_mem_hyp_18 (by rw [D.prop_fld_952 α, h]; simp)
    have hv' : 0 < D.v' α := Nat.pos_of_ne_zero fun h => h_step_hyp_45578 (by rw [D.prop_fld_516 α, h]; simp)
    refine ⟨Nat.le_mul_of_pos_right _ hu, ?_, ?_⟩
    · calc D.M α ≤ w.m0 * D.M α := Nat.le_mul_of_pos_left _ hm0
        _ ≤ w.m0 * D.M α * D.v₁ := Nat.le_mul_of_pos_right _ hv₁
        _ = sumDef_204 α := by rw [D.prop_fld_952 α]; simp only [ArtinGaloisNs2172.M, ArtinGaloisNs2172.N₀]; ring
    · rw [D.prop_fld_516 α]; exact Nat.le_mul_of_pos_right _ hv'
  have h_log_le_hyp_1030 : (Fintype.card w.D : ℝ) * Real.log matrix_linear_exists_lem_1364 ≤ D.val_fld_3164.T := D.val_fld_4556.trans (D.core_arithmetic_le_lem_4808.trans h_le_hyp_4896)
  have matrix_linear_eq_lem_5150 : k * cF ≤ c * (D.sc.n + 2) :=
    (Nat.mul_le_mul_left k hcF).trans
      ((le_trans (Nat.le_succ _) hc).trans (Nat.le_mul_of_pos_right c (by omega)))
  have h_exp_le_hyp_34 : 2 ≤ c * (D.sc.n + 2) :=
    le_trans (by omega : 2 ≤ 1 * (D.sc.n + 2)) (Nat.mul_le_mul_right _ hc1)
  have h_le_hyp_14286 : D.g.β * D.val_fld_3164.T ≤ (D.g.β * D.sc.T) ^ k := by
    rw [h_step_hyp_49034, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972.le core_arithmetic_exists_lem_758) (pow_nonneg val_fld_2864.le _)
  have h_le_hyp_10706 : (D.g.β * D.val_fld_3164.T) ^ cF ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc (D.g.β * D.val_fld_3164.T) ^ cF ≤ ((D.g.β * D.sc.T) ^ k) ^ cF :=
          pow_le_pow_left₀ (by linarith) h_le_hyp_14286 _
      _ = (D.g.β * D.sc.T) ^ (k * cF) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h_mem_hyp_3552 matrix_linear_eq_lem_5150
  have h_step_hyp_48100 : 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ 10 * D.sc.T * D.g.β :=
          mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1696.le
      _ = 10 * (D.g.β * D.sc.T) := by ring
      _ ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) := mul_le_mul_of_nonneg_right h_le_hyp_14990 h_le_hyp_4640.le
      _ = (D.g.β * D.sc.T) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ h_mem_hyp_3552 h_exp_le_hyp_34
  have hN₀ : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (D.N₀ : ℝ) := D.prop_fld_2150
  have h_eq_hyp_6070 : ∀ q : ℕ, D.N₀ ≤ q → q ≤ matrix_linear_exists_lem_1364 →
      D.sc.Y ^ D.sc.n * (D.g.β * D.val_fld_3164.T) ^ cF ≤ q ∧
      10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n ≤ D.val_fld_3164.τ * q ∧
      (Fintype.card w.D : ℝ) * Real.log q ≤ D.val_fld_3164.T := by
    intro q h1 h2
    have polynomial_rings_eq_lem_774 : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (q : ℝ) :=
      hN₀.trans (by exact_mod_cast h1)
    have hpos : (1 : ℝ) ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_hyp_11368) (one_le_pow₀ h_mem_hyp_3552)
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by linarith
    refine ⟨(mul_le_mul_of_nonneg_left h_le_hyp_10706 h_lt_hyp_922).trans polynomial_rings_eq_lem_774, ?_, ?_⟩
    · calc 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * D.g.β) * D.sc.Y ^ D.sc.n := by field_simp
        _ ≤ D.g.β⁻¹ * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) * D.sc.Y ^ D.sc.n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_hyp_48100 (inv_nonneg.2 h_ne_zero_hyp_1696.le)) h_lt_hyp_922
        _ = D.g.β⁻¹ * (D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2))) := by ring
        _ ≤ D.val_fld_3164.τ * q := mul_le_mul h_step_hyp_57754 polynomial_rings_eq_lem_774 (by linarith) D.val_fld_3164.core_arithmetic_lt_lem_244.le
    · have h_step_hyp_45578 : (q : ℝ) ≤ matrix_linear_exists_lem_1364 := by exact_mod_cast h2
      exact (mul_le_mul_of_nonneg_left        (Real.log_le_log polynomial_rings_eq_lem_1442 h_step_hyp_45578) (by linarith)).trans h_log_le_hyp_1030
  have h_eq_hyp_4492 := fun α : κ => h_eq_hyp_6070 (sumDef_204 α) ((h_step_hyp_15424 α).1.trans (h_step_hyp_15424 α).2.1) (h_step_hyp_15424 α).2.2
  have h_eq_hyp_1506 := fun α : κ => h_eq_hyp_6070 (D.M α) (h_step_hyp_15424 α).1 ((h_step_hyp_15424 α).2.1.trans (h_step_hyp_15424 α).2.2)
  have h_eq_hyp_1920 := fun α : κ => h_eq_hyp_6070 matrix_linear_exists_lem_1364 ((h_step_hyp_15424 α).1.trans ((h_step_hyp_15424 α).2.1.trans (h_step_hyp_15424 α).2.2)) le_rfl
  have h_mem_hyp_3576 : ∀ α, ∃ J' : w.ConvexMeasureNs1206 s₁ 1 (sumDef_204 α) (D.g.sumDef_520 (D.iA α) (D.artinGaloisDef_970 α)), J'.Y = (D.prop_fld_1008 α).Y := by
    intro α
    refine CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (D.prop_fld_1008 α) (by rw [hω₁, hω, h_inj_hyp_50, D.ω₁]) (by rw [hn₁, D.n₁])
      (by rw [h_lt_hyp_32, hlo, ilo, D.lo₁]) (by rw [h_eq_hyp_166, hY, iY, D.Y₁]) (by rw [D.T₁, hT₁, hT]; exact h_le_hyp_4896)
      (by rw [D.e₁, he₁, he]; exact h_le_hyp_1006) (by rw [D.G₁, hG₁, hG]; exact h_eq_hyp_3642)
      (by rw [hτ₁, hτ, D.τ₁]; exact h_step_hyp_31310) ?_
    rw [h_eq_hyp_166, hY, iY, hn₁, hτ₁, hτ, pow_one]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h_le_hyp_11368 core_arithmetic_le_lem_1142) (by positivity)).trans (h_eq_hyp_4492 α).2.1
  have hJB : ∀ α, ∃ J' : w.ConvexMeasureNs1206 s D.σ matrix_linear_exists_lem_1364 ((D.scheme_eq_lem_284 α).IsSumLtPred4 (D.iA α)), J'.Y = (D.JB α).Y := by
    intro α
    refine CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (D.JB α) (by rw [hω, h_inj_hyp_50]) (by rw [hn, h_step_hyp_43634]) (by rw [hlo, ilo])
      (by rw [hY, iY]) (by rw [hT]; exact h_le_hyp_4896) (by rw [he]; exact h_le_hyp_1006) (by rw [hG]; exact h_eq_hyp_3642)
      (by rw [hτ]; exact h_step_hyp_31310) ?_
    rw [hY, iY, hn, h_step_hyp_43634, hτ]
    exact (h_eq_hyp_1920 α).2.1
  choose prop_fld_1008 h_mem_hyp_3576 using h_mem_hyp_3576
  choose JB hJB using hJB
  have hWs : w.ArtinGaloisNs2642 cF s D.g s.T := by
    obtain ⟨-, h_step_hyp_12074⟩ := h_step_hyp_49364
    have h := CombinatoricsGraphNs232.ArtinGaloisNs2642.convex_measure_prop_lem_1146 w h_step_hyp_12074 h_le_hyp_1904 hcF
    simpa only [CombinatoricsGraphNs232.ArtinGaloisNs2642, ArtinGaloisNs1314, hω, hlo, hY, hT] using h
  have h_le_hyp_6126 : (D.g.β * s.T) ^ cF ≤ s.G := by
    rw [hT, hG]; exact (pow_le_pow_right₀ h_le_hyp_11088 hcF).trans h_step_hyp_33180
  have core_arithmetic_eq_lem_4516 : s.e = (s.T ^ a)⁻¹ := by rw [hT]; exact he
  have h_mem_hyp_4058 : s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ := by
    rw [hτ, hT]; exact h_step_hyp_37272.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h_le_hyp_1904 ha4))
  have h_le_hyp_5992 : D.g.β⁻¹ ≤ s.τ := by rw [hτ]; exact h_step_hyp_57754
  have h_step_hyp_53404 : ∀ α, D.iA α ≤ D.g.K := fun α => (D.tiles α).2.1.trans (D.tiles α).2.2
  have h_nonempty_hyp_2 : ∀ α, Nonempty (w.ConvexMeasureNs1206 s D.σ (sumDef_204 α) ((D.scheme_eq_lem_284 α).IsSumLtPred4 (D.iA α))) := by
    intro α
    refine hF w D.σ s D.g hWs h_le_hyp_6126 core_arithmetic_eq_lem_4516 h_mem_hyp_4058 h_le_hyp_5992 _ (sumDef_204 α) (by rw [hn, h_step_hyp_43634]; exact (D.JB α).convex_measure_eq_lem_2594) ?_
      (D.JB α).le_one (by rw [hY, iY, hn, h_step_hyp_43634, hT]; exact (h_eq_hyp_4492 α).1) (by rw [hT]; exact (h_eq_hyp_4492 α).2.2)
    rw [← AnalyticZeroFree.TowerConstants.convex_measure_eq_lem_3608 (D.scheme_eq_lem_284 α) (h_step_hyp_53404 α)]
    exact AnalyticZeroFree.WittSubspaceNs8.convex_measure_le_lem_3280 _
  have h_step_hyp_126 : ∀ α τ', Nonempty (w.ConvexMeasureNs1206 s τ' (D.M α)
      ((artinGaloisDef_316 D.σ (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)) ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)) τ').convex_measure_eq_lem_2594)) := by
    intro α τ'
    have h_card_eq_hyp_52 : ∀ i, (D.scheme_eq_lem_284 α).card_le_lem_910 i ≤ D.sc.n := fun i =>
      (Nat.sub_le _ _).trans (((D.scheme_eq_lem_284 α).anti (Nat.zero_le i)).trans (D.prop_fld_262 α))
    have hf : ∀ i, (artinGaloisDef_316 D.σ (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)) ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)) τ').f i ≤
        s.n := by
      intro i
      rw [hn, h_step_hyp_43634]
      have := h_card_eq_hyp_52 i
      simp only [artinGaloisDef_316, CoreArithmeticNs2422.convexMeasureDef_346, TowerConstants.convexMeasureDef_840]
      split_ifs <;> omega
    refine hF w τ' s D.g hWs h_le_hyp_6126 core_arithmetic_eq_lem_4516 h_mem_hyp_4058 h_le_hyp_5992 _ (D.M α) (AnalyticZeroFree.WittSubspaceNs8.measurable_lt_lem_22 _ hf)
      (AnalyticZeroFree.WittSubspaceNs8.convex_measure_le_lem_3280 _) (AnalyticZeroFree.WittSubspaceNs8.convex_measure_le_lem_1214 _)
      (by rw [hY, iY, hn, h_step_hyp_43634, hT]; exact (h_eq_hyp_1506 α).1) (by rw [hT]; exact (h_eq_hyp_1506 α).2.2)
  exact ⟨prop_fld_1008, JB, fun α => (h_nonempty_hyp_2 α).some, fun α τ' => (h_step_hyp_126 α τ').some, h_mem_hyp_3576, hJB⟩

end ArtinGaloisNs2016
end AnalyticZeroFree.Field.Quantitative

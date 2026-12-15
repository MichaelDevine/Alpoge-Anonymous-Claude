module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq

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

theorem artin_galois_eq_lem_9096 {g : CoreArithmeticNs2422} {T : ℝ} {a : ℕ → ℝ → ℝ≥0} (h : g.CoreArithmeticNs2604 a) : (coreArithmeticDef_1476 g T).CoreArithmeticNs2604 a := by
  obtain ⟨h1, h2⟩ := h
  have lin_indep_submodule_disjoint_exists_lem : ∀ {i j : ℕ} {μ : ℝ}, j < i → μ ∈ g.absDef_114 i → μ ∉ g.absDef_114 j := by
    intro i j μ hji hi hj
    obtain ⟨hi1, -⟩ := hi
    obtain ⟨-, hj2⟩ := hj
    have hle : g.β * Real.exp (((j : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hji) g.val_fld_6058.le)) g.val_fld_5168.le
    linarith
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i (lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩
  by_cases h_step_hyp_53404 : i < g.K
  · exact h1 m i h_step_hyp_53404 μ hμ μ' hμ'
  · have z : ∀ ν ∈ g.absDef_114 i, a m ν = 0 := fun ν hν => h2 m ν fun j hj => lin_indep_submodule_disjoint_exists_lem (by omega) hν
    rw [z μ hμ, z μ' hμ']

set_option maxHeartbeats 800000 in
theorem artin_galois_le_lem_2174 (hH : IsExpGaloisExistsPred L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) :
    ∃ cH : ℕ, c₂ ≤ cH ∧ ∀ cF : ℕ, cH + 10 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      ∀ (w : CombinatoricsGraphNs232 L) (sc sc₂ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g → sc.T⁻¹ ≤ g.η →
        IsArtinGaloisLePred184 w sc sc₂ g c₂ cF →
        ∃ sc₁ : CoreArithmeticNs3364, (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) ∧ sc₁.T = sc₂.T ∧
          sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧ sc.e ≤ sc₁.e ∧ sc.G ≤ sc₁.G ∧
          sc₂.T ^ 3 * sc₁.G ≤ sc₂.G ∧ Real.log (sc₁.G / sc₁.e) ≤ sc₂.T ∧
          ∀ (convexMeasureDef_462 : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], ConvexMeasureNs1910 sc.n a →
            (coreArithmeticDef_1476 g sc.T).CoreArithmeticNs2604 a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ q →
            (Fintype.card w.D : ℝ) * Real.log q ≤ sc₂.T →
            ∃ J : w.ConvexMeasureNs1206 sc₁ convexMeasureDef_462 q a, ∀ X, MatrixLinearNs1134 X → w.ConvexMeasureNs14 (J.Y X) (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := by
  obtain ⟨c, hc⟩ := hH (c₂ + 10)
  refine ⟨c + c₂, by omega, fun cF hcF => ⟨600 * (c + 2 * c₂ + 10) + 700, fun c' hc' w sc sc₂ g hR hη hI => ?_⟩⟩
  obtain ⟨⟨hω, hn, hlo, hY, val_fld_6406⟩, -, ⟨-, h_step_hyp_59688, h_step_hyp_18012⟩, h_step_hyp_59692, h_step_hyp_23478, h_le_hyp_668⟩ := hI
  obtain ⟨⟨⟨heR, -⟩, -, -, h_step_hyp_55652, h_le_hyp_10894, h_mem_hyp_2684, h_step_hyp_61194, h_step_hyp_14172, h_step_hyp_59254⟩, -, h_step_hyp_32486, prop_fld_2202⟩ := hR
  obtain ⟨⟨-, hK2, h_step_hyp_982, -, h_exp_hyp_66, -⟩, -⟩ := h_le_hyp_668
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_1080 : sc.T ≤ sc₂.T := by rw [val_fld_6406]; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_11158 : (100 : ℝ) ≤ sc₂.T := sc₂.artin_galois_le_lem_1846
  have h_le_hyp_6226 : (1 : ℝ) ≤ sc₂.T := by linarith
  have h_lt_hyp_2274 : (0 : ℝ) < sc₂.T := by linarith
  have h_step_hyp_43628 : ∀ k : ℕ, sc₂.T ^ k = sc.T ^ (30 * k) := fun k => by rw [val_fld_6406, ← pow_mul]
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_lt_hyp_330 : (1 : ℝ) < g.β := (one_lt_pow₀ (by linarith) (by omega)).trans_le h_step_hyp_55652
  have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := g.val_fld_5168
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_13076 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 h_le_hyp_6226
  have h_lt_hyp_2258 : (1 : ℝ) < g.β * sc₂.T := h_lt_hyp_330.trans_le (le_mul_of_one_le_right h_ne_zero_hyp_1696.le h_le_hyp_6226)
  have h_step_hyp_6452 : ∀ k : ℕ, (g.β * sc₂.T) ^ k ≤ (g.β * sc.T) ^ (30 * k) := fun k => by
    rw [pow_mul, val_fld_6406]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by norm_num)) (by positivity)
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
  have he1 : sc.e ≤ (sc₂.T ^ (c₂ + 10))⁻¹ :=
    heR.trans (inv_anti₀ (by positivity) (by rw [h_step_hyp_43628]; exact pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h_le_hyp_7754 : sc₂.T ≤ max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    le_max_of_le_right ((le_self_pow₀ h_le_hyp_6226 (by omega)).trans (le_mul_of_one_le_left (by positivity) h_le_hyp_2972))
  have h_step_hyp_8486 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 / sc₂.T := by
    rw [one_div]; exact inv_anti₀ h_lt_hyp_2274 (le_self_pow₀ h_le_hyp_6226 (by omega))
  have hτ_le : sc₂.τ ≤ ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 := by
    have h4 : ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 = (sc₂.T ^ (4 * c₂ + 44))⁻¹ := by
      field_simp; ring
    rw [h4]; exact h_step_hyp_18012
  have h_le_hyp_14940 : (max sc.G (g.β * sc₂.T ^ (c + c₂)) / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G (g.β * sc₂.T ^ (c + c₂)) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have hb : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) ≤ (g.β * sc₂.T) ^ (c + 2 * c₂ + 10) := by
        have : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) = g.β * sc₂.T ^ (c + 2 * c₂ + 10) := by ring
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by omega)) (by positivity)
      calc (g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10)) ^ 20 ≤ ((g.β * sc₂.T) ^ (c + 2 * c₂ + 10)) ^ 20 :=
            pow_le_pow_left₀ (by positivity) hb 20
        _ ≤ ((g.β * sc.T) ^ (30 * (c + 2 * c₂ + 10))) ^ 20 := pow_le_pow_left₀ (by positivity) (h_step_hyp_6452 _) 20
        _ = (g.β * sc.T) ^ (600 * (c + 2 * c₂ + 10)) := by rw [← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_le_hyp_5008 (by omega)
        _ ≤ sc.ω.Λ := h_mem_hyp_2684
    · rw [max_eq_left h]
      calc (sc.G / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ (sc.G / sc.e) ^ 20 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left h_ne_zero_hyp_1506 sc.polynomial_rings_lt_lem_40 he1) 20
        _ ≤ sc.ω.Λ := sc.prop_fld_1558
  obtain ⟨sc₁, h_ne_zero_hyp_1156, h_mem_hyp_3100, h_step_hyp_28314, h_step_hyp_47854, h_ideal_le_hyp_20, h_deriv_norm_le_hyp, h_step_hyp_19634, h_le_hyp_9454⟩ : ∃ sc₁ : CoreArithmeticNs3364, sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧
      sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧
      sc₁.G = max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    ⟨{ ω := sc.ω, n := sc.n, T := sc₂.T, e := (sc₂.T ^ (c₂ + 10))⁻¹, τ := sc₂.τ,
       G := max sc.G (g.β * sc₂.T ^ (c + c₂)), lo := sc.lo, Y := sc.Y, computable_exists_lem_38 := sc.computable_exists_lem_38,
       core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838, log_le_fld_60 := sc.log_le_fld_60.trans h_le_hyp_1080, artin_galois_le_lem_1846 := h_le_hyp_11158, polynomial_rings_le_lem_1844 := h_le_hyp_7754,
       polynomial_rings_lt_lem_40 := by positivity, tot_deg_le_lem_36 := h_step_hyp_8486, core_arithmetic_lt_lem_244 := sc₂.core_arithmetic_lt_lem_244, prop_fld_2020 := hτ_le, prop_fld_1558 := h_le_hyp_14940 },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sc₁, ⟨h_ne_zero_hyp_1156, h_mem_hyp_3100, h_step_hyp_28314, h_step_hyp_47854⟩, h_ideal_le_hyp_20, h_deriv_norm_le_hyp, h_step_hyp_19634, by rw [h_step_hyp_19634]; exact he1, by rw [h_le_hyp_9454]; exact le_max_left _ _,
    ?_, ?_, ?_⟩
  · rw [h_le_hyp_9454, mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · calc sc₂.T ^ 3 * sc.G ≤ sc₂.T ^ 10 * sc.G :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_6226 (by norm_num)) h_ne_zero_hyp_1506
        _ ≤ sc₂.G := h_step_hyp_59692
    · calc sc₂.T ^ 3 * (g.β * sc₂.T ^ (c + c₂)) = g.β * sc₂.T ^ (c + c₂ + 3) := by ring
        _ ≤ g.β ^ cF * sc₂.T ^ cF :=
            mul_le_mul (le_self_pow₀ h_le_hyp_2972 (by omega)) (pow_le_pow_right₀ h_le_hyp_6226 (by omega)) (by positivity)
              (by positivity)
        _ = (g.β * sc₂.T) ^ cF := (mul_pow _ _ _).symm
        _ ≤ sc₂.G := h_step_hyp_23478
  · have := CoreArithmeticNs3364.log_le_lem_1354 sc₁
    rwa [h_ideal_le_hyp_20] at this
  intro convexMeasureDef_462 a q _ ha h_mem_hyp_1824 hle prod_prop_lem hq
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ sc₂.T :=
    hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans (prop_fld_2202.trans h_le_hyp_1080))
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_log_le_hyp_608 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_log_hyp_70 : Real.log q ≤ sc₂.T := le_trans (le_mul_of_one_le_left h_log_le_hyp_608 core_arithmetic_eq_lem_3242) hq
  have h_mem_hyp_2608 : 0 ≤ sc.Y := by linarith [CoreArithmeticNs3364.combinatorics_graph_le_lem_1878 sc]
  have hq' : (q : ℝ) ≤ Real.exp sc₁.T := by rw [h_ideal_le_hyp_20]; exact (Real.log_le_iff_le_exp polynomial_rings_eq_lem_1442).1 h_log_hyp_70
  have h_mem_hyp_784 : sc₁.Y ^ sc₁.n * ((coreArithmeticDef_1476 g sc.T).β * sc₁.T) ^ c ≤ q := by
    rw [h_step_hyp_47854, h_mem_hyp_3100, h_ideal_le_hyp_20]
    show sc.Y ^ sc.n * (g.β * sc₂.T) ^ c ≤ q
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_13076 (by omega)) (pow_nonneg h_mem_hyp_2608 _)) prod_prop_lem
  have h_le_hyp_2728 : sc₂.T ^ c ≤ sc.T ^ c' := by rw [h_step_hyp_43628]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have hζ : (sc.T ^ c')⁻¹ ≤ (sc₂.T ^ c)⁻¹ := inv_anti₀ (by positivity) h_le_hyp_2728
  have hW : w.ArtinGaloisNs2642 c sc₁ (coreArithmeticDef_1476 g sc.T) sc₁.T := by
    simp only [CombinatoricsGraphNs232.ArtinGaloisNs2642, ArtinGaloisNs1314, h_ideal_le_hyp_20, h_step_hyp_28314, h_ne_zero_hyp_1156, h_step_hyp_47854]
    refine ⟨⟨hK2, h_step_hyp_982, h_le_hyp_2728.trans h_step_hyp_55652, (h_step_hyp_6452 c).trans ((pow_le_pow_right₀ h_le_hyp_5008 (by omega)).trans h_le_hyp_10894),
      (h_step_hyp_6452 c).trans ((pow_le_pow_right₀ h_le_hyp_5008 (by omega)).trans h_mem_hyp_2684), h_step_hyp_61194, ?_, h_step_hyp_59254⟩,
      CombinatoricsGraphNs232.ArtinGaloisNs718.mono w hζ h_step_hyp_32486, prop_fld_2202.trans h_le_hyp_1080⟩
    intro P hP
    obtain ⟨h1, h2⟩ := h_step_hyp_14172 P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  obtain ⟨ζ⟩ := hc w convexMeasureDef_462 sc₁ (coreArithmeticDef_1476 g sc.T) hW a q (by rw [h_mem_hyp_3100]; exact ha) h_mem_hyp_1824 hle h_mem_hyp_784 hq'
  have he : (sc₁.T ^ (c₂ + 10))⁻¹ ≤ sc₁.e := le_of_eq (by rw [h_ideal_le_hyp_20, h_step_hyp_19634])
  have hτ : sc₁.τ ≤ (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹ := by
    rw [h_deriv_norm_le_hyp, h_ideal_le_hyp_20, show 4 * (c₂ + 10) + 4 = 4 * c₂ + 44 by ring]; exact h_step_hyp_18012
  have h_mem_hyp_1064 : sc₂.T ^ c ≤ g.β * sc₂.T ^ (c + c₂) :=
    (pow_le_pow_right₀ h_le_hyp_6226 (by omega)).trans (le_mul_of_one_le_left (by positivity) h_le_hyp_2972)
  obtain ⟨h_eq_hyp_3406, h_ne_zero_hyp_210⟩ := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs814.mono w ζ (R' := sc₁.G) (B' := sc₁.G) (e' := sc₁.e) (τ' := sc₁.τ)
    (ε' := sc₁.e) (by rw [h_ideal_le_hyp_20, h_le_hyp_9454]; exact le_max_of_le_right h_mem_hyp_1064)
    (by rw [h_ideal_le_hyp_20, h_le_hyp_9454]; exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h_le_hyp_6226 (by omega)) h_ne_zero_hyp_1696.le)) he hτ he
  obtain ⟨h_step_hyp_22256, h_step_hyp_34308⟩ := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs814.mono w ζ (R' := sc₂.T ^ (c + c₂)) (B' := g.β * sc₂.T ^ (c + c₂))
    (e' := sc₁.e) (τ' := (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹) (ε' := sc₁.e)
    (by rw [h_ideal_le_hyp_20]; exact pow_le_pow_right₀ h_le_hyp_6226 (by omega))
    (by rw [h_ideal_le_hyp_20]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_6226 (by omega)) h_ne_zero_hyp_1696.le) he le_rfl he
  have h_le_hyp_618 : (g.β * sc₂.T) ^ c₂ ≤ sc.lo := by rw [← hlo]; exact h_exp_hyp_66
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc₁.lo := by
    intro m μ hμ
    obtain ⟨i, hi, h_step_hyp_31552⟩ : ∃ i < (coreArithmeticDef_1476 g sc.T).K, μ ∈ (coreArithmeticDef_1476 g sc.T).absDef_114 i := by
      by_contra coeff_ne_zero_of_val_lem
      push_neg at coeff_ne_zero_of_val_lem
      exact hμ (h_mem_hyp_1824.2 m μ coeff_ne_zero_of_val_lem)
    obtain ⟨h_step_hyp_22498, h_step_hyp_37794⟩ := h_step_hyp_31552
    rw [h_step_hyp_28314]
    refine ⟨?_, ?_⟩
    · have e1 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by have := g.val_fld_6058; positivity)
      calc (1 : ℝ) < g.β := h_lt_hyp_330
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right h_ne_zero_hyp_1696.le e1
        _ < μ := h_step_hyp_22498
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := h_step_hyp_37794
        _ ≤ g.β * sc₂.T := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hi) g.val_fld_6058.le)).trans h_step_hyp_982) h_ne_zero_hyp_1696.le
        _ < (g.β * sc₂.T) ^ c₂ := lt_self_pow₀ h_lt_hyp_2258 (by omega)
        _ ≤ sc.lo := h_le_hyp_618
  have h_eq_hyp_4374 : 10 * (Fintype.card w.D : ℝ) * sc₁.Y ^ sc₁.n ≤ sc₁.τ * q := by
    rw [h_step_hyp_47854, h_mem_hyp_3100, h_deriv_norm_le_hyp]
    have h_step_hyp_48100 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * sc₂.T) ^ (c + c₂) := by
      have h_le_hyp_14990 : 10 ≤ g.β * sc₂.T := by
        have := le_mul_of_one_le_left h_lt_hyp_2274.le h_le_hyp_2972
        linarith
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * sc₂.T * g.β := by gcongr
        _ = 10 * (g.β * sc₂.T) := by ring
        _ ≤ (g.β * sc₂.T) * (g.β * sc₂.T) := mul_le_mul_of_nonneg_right h_le_hyp_14990 (by positivity)
        _ = (g.β * sc₂.T) ^ 2 := by ring
        _ ≤ (g.β * sc₂.T) ^ (c + c₂) := pow_le_pow_right₀ h_le_hyp_13076 (by omega)
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc₂.T) ^ (c + c₂) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc₂.T) ^ (c + c₂)) := by ring
      _ ≤ sc₂.τ * q := mul_le_mul h_step_hyp_59688 prod_prop_lem (by positivity) sc₂.core_arithmetic_lt_lem_244.le
  refine ⟨{ toArtinGaloisNs814 := h_eq_hyp_3406, artin_galois_le_lem_506 := by rw [h_ne_zero_hyp_1156]; exact AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs718.artin_galois_le_lem_506 w h_step_hyp_32486,
            convex_measure_eq_lem_2594 := by rw [h_mem_hyp_3100]; exact ha, le_one := hle, supp := hsupp, «hat» := h_eq_hyp_4374,
            log_le_fld_12 := by rw [h_ideal_le_hyp_20]; exact hq }, fun X hX => ?_⟩
  show w.ConvexMeasureNs14 (h_eq_hyp_3406.Y X) (sc₂.T ^ (c + c₂)) (g.β * sc₂.T ^ (c + c₂)) sc₁.e
  rw [h_ne_zero_hyp_210, ← h_step_hyp_34308]
  exact h_step_hyp_22256.approx X hX

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

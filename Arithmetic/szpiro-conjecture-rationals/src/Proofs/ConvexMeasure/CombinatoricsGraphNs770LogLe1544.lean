module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs770LogExpExists

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ} {j n : ℕ}
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

theorem log_le_lem_1544 (Y : ConvexMeasureNs106 matrixDef_658) (I : Finset matrixDef_658) (j : ℕ) : 0 ≤ logDef_70 Y I j := Real.log_natCast_nonneg _

theorem convex_measure_le_lem_1934 {Y Y' : ConvexMeasureNs106 matrixDef_658} (h : Y ≤ Y') : logDef_70 Y' I j ≤ logDef_70 Y I j := by
  classical
  have hf : Function.FactorsThrough (CMFieldProperties.convexMeasureDef_462 Y' : CMFieldProperties I j → _) (CMFieldProperties.convexMeasureDef_462 Y) := fun _ _ => CMFieldProperties.combinatorics_graph_eq_lem_3966 h
  refine log_abs_exists_lem_2 (card_le_card_of_surjOn (Function.extend (CMFieldProperties.convexMeasureDef_462 Y) (CMFieldProperties.convexMeasureDef_462 Y') id) fun l hl => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hl
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrable_eq_lem_100 {x : ConvexMeasureNs406 matrixDef_658} (hx : x.ConvexMeasureNs1992 I) (j : ℕ) :
    IntegrableOn (fun t => logDef_70 (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => logDef_70 (x t) I j := fun _ _ h => convex_measure_le_lem_1934 (hx.mono h)
  have h1 : IntegrableOn (fun t => logDef_70 (x t) I j) (Set.Icc 0 t₀) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have : t₀ ≤ t := le_of_not_ge fun h => ht.2 ⟨le_of_lt ht.1, h⟩
  rw [top_le_iff.1 (ht₀.ge.trans (hx.mono this)), combinatorics_graph_eq_zero_lem_554]

theorem log_sum_mem_lem_20 (x : ConvexMeasureNs406 matrixDef_658) (I : Finset matrixDef_658) (j : ℕ) :
    integralDef_22 x I j = (∫ t in Set.Ioi (0 : ℝ), logDef_70 (x (t * (absDef_16 j)⁻¹)) I j) / 2 := by
  rw [integral_comp_mul_right_Ioi (fun t => logDef_70 (x t) I j) 0 (inv_pos.2 (sqrt_lt_lem_10 j)), integralDef_22, zero_mul, inv_inv,
    smul_eq_mul]
  ring

theorem log_card_sum_le_lem_6 (hx : ∀ c, (s.x c).ConvexMeasureNs1992 I) {M : ℝ} (prop_fld_1538 : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M) (hn : 0 < n)
    (h : coreArithmeticDef_476 s I E j n τ ≠ 0) : IsIntegralLePred8 (coreArithmeticDef_476 s I E j n τ) (fun e : E => e * absDef_16 j) ≤
      ∑ c, coreArithmeticDef_958 τ c * integralDef_22 (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := sqrt_lt_lem_10 j
  have hκ : 0 ≤ n * Real.log (Fintype.card κ) := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  set a : ℝ → ℝ := (Set.Ioc 0 (M * absDef_16 j)).indicator fun _ => n * Real.log (Fintype.card κ) with ha
  set b : κ → ℝ → ℝ := fun c t => coreArithmeticDef_958 τ c * logDef_70 (s.x c (t * (absDef_16 j)⁻¹)) I j with hb
  have hai : IntegrableOn a (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have matrix_linear_eq_lem_7622 (c : κ) : IntegrableOn (b c) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t => logDef_70 (s.x c t) I j) 0 (inv_pos.2 hw)).2
      (by simpa using integrable_eq_lem_100 (hx c) j)
    exact this.const_mul _
  have polynomial_rings_eq_lem_496 (t : ℝ) : 0 ≤ ∑ c, b c t := sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (log_le_lem_1544 ..)
  have ha0 (t : ℝ) : 0 ≤ a t := Set.indicator_nonneg (fun _ _ => hκ) t
  have hle : (∫ t in Set.Ioi (0 : ℝ), ⨆ e : E, if t ≤ e * absDef_16 j then IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inr e) else 0) ≤
      ∫ t in Set.Ioi (0 : ℝ), (a t + ∑ c, b c t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_)
      (hai.add (integrable_finsetSum _ fun c _ => matrix_linear_eq_lem_7622 c)) ?_
    · split_ifs
      exacts [log_exp_exists_lem_4 .., le_rfl]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    refine Real.iSup_le (fun e => ?_) (add_nonneg (ha0 t) (polynomial_rings_eq_lem_496 t))
    split_ifs with hte
    · have hmem : t ∈ Set.Ioc 0 (M * absDef_16 j) := ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩
      refine (log_card_sum_le_lem_12 hn h e).trans (add_le_add (by rw [ha, Set.indicator_of_mem hmem]) ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (convex_measure_le_lem_1934 ((hx c).mono ?_)) (Nat.cast_nonneg _)
      exact (mul_inv_le_iff₀ hw).2 hte
    · exact add_nonneg (ha0 t) (polynomial_rings_eq_lem_496 t)
  have hA : ∫ t in Set.Ioi (0 : ℝ), a t = M * absDef_16 j * (n * Real.log (Fintype.card κ)) := by
    rw [ha, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (mul_nonneg prop_fld_1538 hw.le), sub_zero, smul_eq_mul]
  have hB : ∑ c, ∫ t in Set.Ioi (0 : ℝ), b c t = 2 * ∑ c, coreArithmeticDef_958 τ c * integralDef_22 (s.x c) I j := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hb, integral_const_mul, log_sum_mem_lem_20]
    ring
  rw [integral_add hai (integrable_finsetSum _ fun c _ => matrix_linear_eq_lem_7622 c), integral_finsetSum _ fun c _ => matrix_linear_eq_lem_7622 c,
    hA, hB] at hle
  rw [IsIntegralLePred8]
  nlinarith [mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3084 j) (mul_nonneg prop_fld_1538 hκ)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770

module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs720ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_ne_zero_of_abs_lem : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a s : ConvexMeasureNs884 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → E.SchemesCurvesNs40 m r E.top →
      ∀ (D : towerBound → convexMeasureDef_696 E.w.D E.top) (W : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 E.υ)), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W D) →
        dist (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.core_arithmetic_le_lem_14 s E.top D)
            (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ : Unit => s) (fun _ => E.top) (fun _ => D))) ≤
          Real.sqrt (sumDef_634 m a a) + (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinGaloisNs720.artin_galois_le_lem_3040 (L := L)
  refine ⟨max (max c₀ (2 * k)) 7, ?_⟩
  intro E hE m r a s hm1 h_mem_hyp_2948 hmn ha hs hr h_step_hyp_57970 D W h_le_hyp_4372
  have h_step_hyp_40588 : E.ConvexMeasureSitesNs2 c₀ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) IsConvexMeasureExistsPred82
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have hZT : E.Z ^ (max (max c₀ (2 * k)) 7) ≤ E.sc.T := hE.2.1
  have val_fld_2864 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.artin_galois_le_lem_1846
  have hW : MatrixLinearNs1134 W := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_le_hyp_4372
  have hsum : E.artinGaloisDef_332 (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) = E.ℛ.matrix_linear_exists_lem_470 s E.top D := by
    simp only [SchemesCurvesNs564.artinGaloisDef_332, core_arithmetic_prop_lem_1546, Finset.univ_unique, Finset.toList_singleton, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil, convex_measure_eq_lem_2852]
  rw [hsum]
  have hcR : 1 ≤ E.matrixDef_284 := le_trans (le_trans (by norm_num) (le_max_right _ _)) hE.1
  obtain ⟨⟨-, ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -⟩⟩, -⟩ := E.exp_eventually_lem_18
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_le_hyp_3136 : (1 : ℝ) ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822)) h_le_hyp_10894
  have hP1 : 1 ≤ E.P := le_trans (by norm_num) E.core_arithmetic_le_lem_6742
  have h_eq_hyp_3548 : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [SchemesCurvesNs564.Υ]
  have h_le_hyp_15214 : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) := by
    rw [h_eq_hyp_3548]; nlinarith [E.prop_fld_1228]
  have h_lt_hyp_598 : (0 : ℝ) < ((E.Υ : ℕ) : ℝ) := lt_of_lt_of_le one_pos (le_trans h_le_hyp_3136 h_le_hyp_15214)
  have h_le_hyp_5716 : E.top ≤ E.artinGaloisDef_740 E.υ * E.Υ := by
    simp only [SchemesCurvesNs564.top, SchemesCurvesNs564.artinGaloisDef_740, SchemesCurvesNs564.Υ, ← pow_add]
    exact Nat.pow_le_pow_right hP1 (by omega)
  have htop : ((E.top : ℕ) : ℝ) ≤ ((E.artinGaloisDef_740 E.υ : ℕ) : ℝ) * ((E.Υ : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_5716
  have h_le_hyp_460 : E.artinGaloisDef_740 E.υ ≤ E.top := by
    simp only [SchemesCurvesNs564.top, SchemesCurvesNs564.artinGaloisDef_740]
    exact Nat.pow_le_pow_right hP1 (Nat.sub_le _ _)
  have h_step_hyp_54964 : E.sc.Y ^ m * E.sc.lo ≤ ((E.artinGaloisDef_740 E.υ : ℕ) : ℝ) := by
    have h1 := h_step_hyp_57970.1
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ ((E.artinGaloisDef_740 E.υ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_step_hyp_306 : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ≤ ((E.artinGaloisDef_740 E.υ : ℕ) : ℝ) := by
      by_contra hcon
      have := mul_lt_mul_of_pos_right (lt_of_not_ge hcon) h_lt_hyp_598
      nlinarith
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left h_le_hyp_15214 hy) h_step_hyp_306
    · nlinarith
  have h_step_hyp_11334 : (Fintype.card E.w.D : ℝ) * Real.log ((E.artinGaloisDef_740 E.υ : ℕ) : ℝ) ≤ E.sc.T := by
    have h_prod_le_hyp_18 : (1 : ℝ) ≤ ((E.P : ℕ) : ℝ) := by exact_mod_cast hP1
    have h_log_le_hyp_12 : 0 ≤ Real.log ((E.P : ℕ) : ℝ) := Real.log_nonneg h_prod_le_hyp_18
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) := Nat.cast_nonneg _
    have hlt : Real.log ((E.artinGaloisDef_740 E.υ : ℕ) : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((E.artinGaloisDef_740 E.υ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (E.artinGaloisDef_740 E.υ))
      have h := Real.log_le_log hpos (show ((E.artinGaloisDef_740 E.υ : ℕ) : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast h_le_hyp_460)
      refine le_trans h (le_of_eq ?_)
      simp only [SchemesCurvesNs564.top, Nat.cast_pow, Real.log_pow]
    have hdP : (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos h_prod_le_hyp_18) _) E.pow_le
    have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := by
      have := Real.add_one_le_exp (Real.log E.Z)
      rw [Real.exp_log h_diff_hyp] at this; linarith
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (pow_nonneg h_diff_hyp.le _))
    have h_lt_hyp_1888 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ val_fld_588 (by norm_num)
    have h_le_hyp_5678 : E.Z ^ 7 ≤ E.sc.T := le_trans (pow_le_pow_right₀ val_fld_588 (le_max_right _ _)) hZT
    have hc0 : (0 : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card E.w.D : ℝ) * Real.log ((E.artinGaloisDef_740 E.υ : ℕ) : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlt core_arithmetic_exists_lem_828
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := by
          apply mul_le_mul hceil (le_trans hdP h_log_card_le_hyp_24) (mul_nonneg core_arithmetic_exists_lem_828 h_log_le_hyp_12) (by positivity)
      _ ≤ E.Z ^ 7 := by nlinarith [pow_pos h_diff_hyp 6]
      _ ≤ E.sc.T := h_le_hyp_5678
  have h_eq_hyp_5914 : E.ArtinGaloisNs1154 m a (E.artinGaloisDef_740 E.υ) := ⟨hm1, hmn, h_mem_hyp_2948, ha, h_step_hyp_54964, h_step_hyp_11334⟩
  have hn := hc₀ E h_step_hyp_40588 m (E.artinGaloisDef_740 E.υ) a W h_eq_hyp_5914 hW
  have hd : dist (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.core_arithmetic_le_lem_14 s E.top D) (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s E.top D)) ≤
      norm_integral_eq_of_measurable_lem (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W) := by
    have h := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W) (E.core_arithmetic_le_lem_14 s E.top D) 0 (E.core_arithmetic_le_lem_14 s E.top D)
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438, dist_self, add_zero] at h
    exact h
  refine le_trans hd ?_
  have hε0 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_diff_hyp _)
  have h_le_hyp_2678 : E.sc.T⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    apply inv_anti₀ (pow_pos h_diff_hyp _)
    refine le_trans (pow_le_pow_right₀ val_fld_588 ?_) hZT
    exact le_trans (by omega) (le_trans (le_max_right c₀ (2 * k)) (le_max_left _ _))
  have val_fld_4070 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W)
  have hS0 : 0 ≤ Real.sqrt (sumDef_634 m a a) := Real.sqrt_nonneg _
  have hG : sumDef_634 m a a ≤ Real.sqrt (sumDef_634 m a a) ^ 2 := by
    rcases le_or_gt 0 (sumDef_634 m a a) with h | h
    · rw [Real.sq_sqrt h]
    · nlinarith
  nlinarith

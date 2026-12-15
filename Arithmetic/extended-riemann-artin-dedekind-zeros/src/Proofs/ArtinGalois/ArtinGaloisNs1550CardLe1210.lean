module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ConvexMeasure.ConvexMeasureNs1082MvpolyPoly60

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1550
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem card_le_lem_1210 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
      (H : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      MatrixLinearNs1134 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω))) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (fun ω (i : ι) => E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (D i) (H i) E.top)
            (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => E.zmodDef_134 r (D i) (H i) E.top ω)
          (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) ∧
      (∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X i) o ≠ E.tensor_liouville_le_lem_2 r (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o) ≤ E.sc.τ / 8) ∧
      (∀ i, card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o ≠
          1 * E.w.artinGaloisDef_1058 1 (E.zmodDef_134 r (D i) (H i) E.top) o +
            core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X i o - fun j => (((D i o j).val : ℕ) : ZMod (q i)))) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i : ι, convexMeasureDef_696 E.w.D (q i))) ≤ E.sc.T ^ 2 ∧
      Real.log (Fintype.card (ι → convexMeasureDef_696 E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  intro κ
  refine ⟨κ + 8, fun E h_step_hyp_2238 ι _ _ m r q _ X D H hι hr h_step_hyp_57970 hq hU => ?_⟩
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hrc : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_step_hyp_20874 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ val_fld_588 (by norm_num)
    exact_mod_cast le_trans (le_trans hr h_step_hyp_20874) (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.artinGaloisDef_740 r := by
    simp only [SchemesCurvesNs564.top, SchemesCurvesNs564.artinGaloisDef_740, ← pow_add, Nat.add_sub_cancel' hrc]
  have h1 := ConvexMeasureNs1082.core_arithmetic_eq_lem_11714 X D H hU
  have h3 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => E.zmodDef_134 r (D i) (H i) E.top ω)
      (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) := by
    have key := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h1 (ConvexMeasureNs1082.IsConvexMeasurePropPred36 (D := E.w.D) q hN)
    convert key using 1
    funext ω
    ext i j <;> simp [ConvexMeasureNs1082.IsConvexMeasurePropPred36, ConvexMeasureNs1082.IsBijZmodEqPred,
      ConvexMeasureNs1082.zmodZmodDef_58, SchemesCurvesNs564.zmodDef_134, SchemesCurvesNs564.tensor_liouville_le_lem_2, ConvexMeasureNs1082.convex_measure_eq_lem_624]
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
      (fun ω (i : ι) => E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (D i) (H i) E.top)
        (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) := by
    have key := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h3 (ConvexMeasureNs1082.IsConvexMeasurePropPred (D := E.w.D) q E.top)
    convert key using 1
    funext ω
    ext i j <;> simp [ConvexMeasureNs1082.IsConvexMeasurePropPred, SchemesCurvesNs564.mvpoly_poly_deriv_exists_lem_52]
  obtain ⟨hcR, hZT, _⟩ := h_step_hyp_2238
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith [E.prop_fld_1142]
  have h_le_hyp_11392 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_le_hyp_7330 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have hp : ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    calc (Fintype.card E.w.D : ℝ) * Real.log E.P = Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) := by
          rw [Real.log_pow]
      _ ≤ Real.log E.Z := Real.log_le_log (pow_pos (by linarith) _) hp
      _ ≤ E.Z := by linarith [Real.log_le_sub_one_of_pos h_diff_hyp]
  have hT : E.Z ^ (κ + 8) ≤ E.sc.T := hZT
  have h_le_hyp_15070 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega)) hT
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
  have h_step_hyp_33460 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1l : 1 ≤ Real.log (E.P : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  have h_step_hyp_35946 : 16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    obtain ⟨⟨⟨_, h_mem_hyp_2884⟩, hW⟩, _⟩ := E.exp_eventually_lem_18
    obtain ⟨_, _, h_step_hyp_55652, h_le_hyp_10894, _⟩ := hW
    have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
    have h_ne_zero_hyp_1744 : E.matrixDef_284 ≠ 0 := by omega
    have h_mem_hyp_3552 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ val_fld_5822 h_ne_zero_hyp_1744) h_step_hyp_55652
    have h_le_hyp_2972 : (1 : ℝ) ≤ E.g.β := le_trans val_fld_5822 h_mem_hyp_3552
    have h_le_hyp_5008 : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ h_le_hyp_5008 h_ne_zero_hyp_1744) h_le_hyp_10894
    have h_le_hyp_814 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.prop_fld_1228
      simpa [SchemesCurvesNs564.Υ] using this
    have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
    have hτ : E.g.β⁻¹ ≤ E.sc.τ := h_mem_hyp_2884
    have matrix_linear_eq_lem_7622 : 0 < E.g.β⁻¹ := inv_pos.2 h_ne_zero_hyp_1696
    have hsq : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have key : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
    have val_fld_6406 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by nlinarith [E.sc.artin_galois_le_lem_1846]
    calc 16 * (Fintype.card E.w.D : ℝ) ≤ 16 * E.sc.T := by linarith
      _ ≤ E.sc.T ^ 2 := val_fld_6406
      _ ≤ E.g.β * E.sc.T ^ 2 := by nlinarith
      _ = E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 := key.symm
      _ ≤ E.sc.τ * E.Υ := by
        apply mul_le_mul hτ (le_trans hsq h_le_hyp_814) (by positivity) (le_trans matrix_linear_eq_lem_7622.le hτ)
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · intro i
    have hXD : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
        (fun ω (i : ι) => D i ω)) := by
      obtain ⟨hA, hBC, hI⟩ := convex_measure_iff_lem_102.1 h1
      exact convex_measure_iff_lem_102.2 ⟨hA, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hBC,
        hI.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)⟩
    have hw1 := ConvexMeasureNs1082.card_zmod_ne_lem (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (q := fun _ => E.P ^ r) hXD i
    have core_arithmetic_exists_lem_718 := ConvexMeasureNs1082.card_zmod_ne_lem (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (N := fun _ => E.top) h3 i
    have matrix_eq_of_mvpoly_poly_lem_14 := ConvexMeasureNs1082.abs_le_lem_1824 hw1 core_arithmetic_exists_lem_718
    have hdvd : E.P ^ r ∣ E.top := ⟨E.artinGaloisDef_740 r, hN⟩
    refine le_trans (ConvexMeasureNs1082.artin_galois_le_lem_270 ?_) (le_trans matrix_eq_of_mvpoly_poly_lem_14 ?_)
    · intro o coeff_ne_zero_of_val_lem
      by_contra hc
      push_neg at hc
      obtain ⟨e1, e2⟩ := hc
      apply coeff_ne_zero_of_val_lem
      funext j
      have c1 := congrArg (fun t => (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr t j) e1
      have c2 := congrArg (fun t => (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr t j) e2
      simp only [map_add, Finsupp.add_apply, AnalyticZeroFree.Field.artin_galois_eq_lem_6138] at c1 c2
      simp only [Pi.sub_apply] at c1 c2
      have h_eq_hyp_2988 : (((X i o j).val : ℕ) : ℤ) =
          ((X i o j - (((D i o j).val : ℕ) : ZMod (q i))).val : ℤ) + ((D i o j).val : ℤ) := by
        rw [← c1, sub_add_cancel]
      have h_step_hyp_27502 : ((((E.zmodDef_134 r (D i) (H i) E.top o j).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = D i o j := by
        simp only [SchemesCurvesNs564.zmodDef_134]
        rw [ConvexMeasureNs1082.zmod_eq_lem_328 hdvd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
        simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058]
        exact ConvexMeasureNs1082.convex_measure_eq_lem_624 _ _ _
      simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, SchemesCurvesNs564.mvpoly_poly_deriv_exists_lem_52, zmodDef_370, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.artin_galois_eq_lem_6138, Pi.sub_apply]
      rw [h_eq_hyp_2988, c2, Int.cast_add, Int.cast_add, h_step_hyp_27502]
      push_cast [ZMod.natCast_zmod_val]
      ring
    · have h_le_hyp_11730 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h_lt_hyp_598 : (0 : ℝ) < E.Υ := by linarith
      have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have htop : (0 : ℝ) < E.top := by   exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hS : ((E.P ^ r : ℕ) : ℝ) *     (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast (h_step_hyp_57970 i).2.1
      have h_le_hyp_1200 : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
      have h_lt_hyp_182 : (0 : ℝ) ≤ ((E.P ^ r  : ℕ) : ℝ) := by positivity
      have h_le_hyp_12626 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
      have h_le_hyp_10734 : ((E.P ^ r : ℕ) : ℝ) * E.Υ ≤ q i := le_trans (mul_le_mul_of_nonneg_left h_le_hyp_12626 h_lt_hyp_182) hS
      have e1 : (Fintype.card E.w.D :     ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ polynomial_rings_eq_lem_1442 h_lt_hyp_598]
        nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_10734 core_arithmetic_exists_lem_828]
      have e2 : (Fintype.card E.w.D :     ℝ) * q i / E.top ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ htop h_lt_hyp_598]
        nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_1200 core_arithmetic_exists_lem_828]
      have matrix_linear_eq_lem_9940 : 2 * ((Fintype.card E.w.D : ℝ) / E.Υ) ≤ E.sc.τ / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ h_lt_hyp_598 (by norm_num)]
        linarith
      push_cast at e1 e2 ⊢
      linarith
  · intro i
    have hw := ConvexMeasureNs1082.card_zmod_ne_lem (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (N := fun _ => E.top) h3 i
    have htop : (0 : ℝ) < E.top := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_le_hyp_1200 : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q i := by positivity
    have mvpoly_poly_supp_mem_lem_114 : (Fintype.card E.w.D : ℝ) * q i / E.top ≤ E.sc.τ / 8 := by
      rw [div_le_div_iff₀ htop (by norm_num)]
      have h_le_hyp_8702 : 0 ≤ E.sc.τ := E.sc.core_arithmetic_lt_lem_244.le
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_1200 h_le_hyp_8702, mul_le_mul_of_nonneg_left h_step_hyp_35946 polynomial_rings_eq_lem_1442]
    simp only [one_mul]
    exact le_trans hw mvpoly_poly_supp_mem_lem_114
  ·
    have hκ : E.Z ^ κ ≤ E.Z ^ (κ + 8) := pow_le_pow_right₀ val_fld_588 (by omega)
    have h_det_hyp_82 : MatrixLinearNs1134 (fun o (i : ι) => X i o) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω => ((fun i : ι => D i ω), fun i : ι => H i ω)) hU
    refine (AnalyticZeroFree.Field.MatrixLinearNs30.log_card_le_lem_30 h_det_hyp_82 (S := E.sc.T) (by linarith [E.sc.artin_galois_le_lem_1846]) ?_ ?_).2
    · intro i
      have h_le_hyp_814 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
      have hqt : q i ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ h_le_hyp_814) (hq i)
      have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have diff_on_diff_exists_lem_8 : Real.log (q i) ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
        calc Real.log (q i) ≤ Real.log (E.top : ℝ) := Real.log_le_log polynomial_rings_eq_lem_1442 (by exact_mod_cast hqt)
          _ = ⌈E.Z ^ 5⌉₊ * Real.log E.P := by simp [SchemesCurvesNs564.top, Real.log_pow]
      have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h_le_hyp_344 : E.Z ^ 5 + 1 ≤ 2 * E.Z ^ 5 := by nlinarith [one_le_pow₀ (n := 5) val_fld_588]
      calc (Fintype.card E.w.D : ℝ) * Real.log (q i)
          ≤ (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log E.P) := by gcongr
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
        _ ≤ (2 * E.Z ^ 5) * E.Z := by gcongr; linarith
        _ ≤ E.Z ^ (κ + 8) := by
          have : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 := by
            have : (2 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
            nlinarith [pow_pos h_diff_hyp 6]
          exact le_trans this (pow_le_pow_right₀ val_fld_588 (by omega))
        _ ≤ E.sc.T := hT
    · exact le_trans hι (le_trans hκ hT)
  ·
    have hcard : Real.log (Fintype.card (ι → convexMeasureDef_696 E.w.D (E.P ^ r))) =
        Fintype.card ι * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P)) := by
      simp [Fintype.card_pi, ZMod.card, Real.log_pow]
      left
      ring
    rw [hcard]
    calc (Fintype.card ι : ℝ) * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P))
        ≤ E.Z ^ κ * (E.Z ^ 3 * E.Z) := by gcongr
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + 5) := pow_le_pow_right₀ val_fld_588 (by omega)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1550

end

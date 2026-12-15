module

public import Proofs.ArtinGalois.ArtinGaloisNs2008ClosedAbsExists
public import Proofs.ArtinGalois.ArtinGaloisNs736ArtinGalois1478
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.CombinatoricsGraph.FrameCombinatoricsGraphCard
public import Proofs.ArtinGalois.ArtinGaloisNs402ArtinGalois1354

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008.ArtinGaloisNs1798
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2068

theorem sum_le_lem_1500 (E : SchemesCurvesNs564 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  have prod_prop_lem : ∀ x y : E.w.W.M.F, norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
    intro x y
    have h := convex_measure_le_lem_3988 x y
    have hi := (abs_le.mp (abs_le_lem_606 x y)).2
    nlinarith [convex_measure_eq_zero_lem_728 (x ⊞₂ y), convex_measure_eq_zero_lem_728 x, convex_measure_eq_zero_lem_728 y]
  have key : ∀ l : List E.w.W.M.F, norm_integral_eq_of_measurable_lem (l.foldr (· ⊞₂ ·) 0) ≤ (l.map norm_integral_eq_of_measurable_lem).sum := by
    intro l
    induction l with
    | nil => simp [convex_measure_iff_lem_362]
    | cons x l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (prod_prop_lem _ _).trans (by linarith)
  unfold core_arithmetic_prop_lem_1546
  refine (key _).trans (le_of_eq ?_)
  rw [List.map_map]
  exact Finset.sum_map_toList s _

theorem log_le_lem_190 (E : SchemesCurvesNs564 L) {m r q : ℕ} (h : E.SchemesCurvesNs40 m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_step_hyp_29356 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have h_le_hyp_5766 : q ≤ E.top := by
    rcases h.2.2 with h' | h'
    · have h_le_hyp_8236 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (by have := E.core_arithmetic_le_lem_6742; show 0 < (E.p.1.P : ℕ); omega)
      calc q = q * 1 := (mul_one _).symm
        _ ≤ q * E.Υ := Nat.mul_le_mul_left _ h_le_hyp_8236
        _ ≤ E.top := h'
    · exact h'.le
  have h_step_hyp_16228 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have h0 : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast h_le_hyp_5766
    simpa [SchemesCurvesNs564.top, SchemesCurvesNs564.P] using h0
  have h2 := Real.log_le_log h_step_hyp_16228 h1
  rw [Real.log_pow] at h2
  have h3 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_eq_hyp_3706 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_le_hyp_2190 : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.CoreArithmeticNs2718 := by exact_mod_cast E.prop_fld_2270
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.IsConvexMeasureLePred64, E.matrix_linear_eq_lem_10742]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.val_fld_6058.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.exp_le_of_log_lem_10
  have h_le_hyp_7330 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 h_le_hyp_7330 h_eq_hyp_3706 (by positivity)

theorem card_le_lem_50 (E : SchemesCurvesNs564 L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
    one_add_mul_le_pow (by norm_num) _
  have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.core_arithmetic_le_lem_6742
  have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h3 := E.pow_le
  norm_num at h1
  linarith

end ArtinGaloisNs2068

theorem artin_galois_le_lem_2202 : ∃ κ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    E.CoreArithmeticNs236 (IsClosedAbsExistsPred2 F) ∧ norm_integral_eq_of_measurable_lem (IsClosedAbsExistsPred2 F) ≤ E.Z ^ κ ∧ ConvexMeasureConeNs2 (fun ω (j : Fin F.S.r) => MatrixLinearNs2588 F j ω) (IsClosedAbsExistsPred2 F) := by
  obtain ⟨c, hc⟩ := ArtinDedekindLSeries.ArtinGaloisNs736.card_le_lem_46 (L := L) 8
  refine ⟨8, c, fun E hE F => ?_⟩
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_lin_indep_hyp_70 : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.prop_fld_1690
  have hfr : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    Local2.CoreArithmeticNs3248.Frame.matrix_linear_eq_of_zmod_lem_106 F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := convex_measure_iff_lem_102.1 hfr
  have hX' : ∀ j : Fin F.S.r, MatrixLinearNs1134 (F.X.X' j) := fun j => (convex_measure_iff_lem_316.1 hXs).1 j
  have h_diff_on_diff_hyp_30 : ∀ j : Fin F.S.r, MatrixLinearNs1134 (MatrixLinearNs2588 F j) := by
    intro j
    have hij : PlacedTensorLiouville.MatrixLinearNs370.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (PlacedTensorLiouville.MatrixLinearNs370.Indep.wittSubspaceDef_454 (hX' j) hij
      fun u => Equiv.subRight (Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (u j))).1
  have h_le_hyp_1136 : 0 < E.g.β * E.Z := mul_pos E.g.val_fld_5168 (by linarith)
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ h_le_hyp_1136.le
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
    rw [Real.coe_toNNReal']; exact max_le (F.prop_fld_866 j) h_le_hyp_1136.le
  have core_arithmetic_eq_lem_1284 : ∀ j : Fin F.S.r, (E.A)⁻¹ * (F.σ j).toNNReal ≤ 1 := by
    intro j
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_inv, hA, NNReal.coe_one,
      inv_mul_le_iff₀ h_le_hyp_1136, mul_one]
    exact hσ j
  have hw : IsClosedAbsExistsPred2 F = core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin F.S.r =>
      ((E.A)⁻¹ * (F.σ j).toNNReal) • IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j) := by
    show (E.A)⁻¹ • artinGaloisDef_930 F = _
    unfold artinGaloisDef_930
    rw [MatrixLinearNs370.convex_measure_eq_lem_336]
    congr 1
    funext j
    rw [smul_smul]
  have diff_on_diff_exists_lem_8 : ∀ j : Fin F.S.r, Real.log (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N j))) ≤ E.Z ^ 8 := by
    intro j
    have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
    have hl := ArtinGaloisNs2068.log_le_lem_190 E (F.side j hj) hN1
    have hcd : (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
      simp [convexMeasureDef_696, Fintype.card_pi, ZMod.card]
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have h_le_hyp_344 : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ val_fld_588
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right IsConvexMeasureExistsPred82 (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    rw [hcd, Real.log_pow]
    calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
          mul_le_mul (ArtinGaloisNs2068.card_le_lem_50 E) hl h_ne_zero_hyp_608 (by linarith)
      _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
      _ = E.Z ^ 8 := by ring
  have hF : ∀ j : Fin F.S.r, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j)) ≤ E.Z ^ 4 := by
    intro j
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [log_card_eq_lem_40 E _ (h_diff_on_diff_hyp_30 j), show (E.Z ^ 4) ^ 2 = E.Z ^ 8 by ring]
      exact diff_on_diff_exists_lem_8 j
    exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) (by norm_num)).1 h2
  refine ⟨?_, ?_, ?_⟩
  · have hT := hc E hE (ν := Empty) (μ := Fin F.S.r) 0 (fun i => i.elim) (fun _ => 1)
      (fun i => i.elim) (fun j => convexMeasureDef_696 E.w.D (F.S.N j)) (fun j => MatrixLinearNs2588 F j) (fun _ => 0)
      (fun j => (E.A)⁻¹ * (F.σ j).toNNReal)
      (by rw [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by rw [Fintype.card_fin]; exact h_lin_indep_hyp_70.trans (le_self_pow₀ val_fld_588 (by norm_num)))
      (fun i => i.elim) (fun i => i.elim) h_diff_on_diff_hyp_30 diff_on_diff_exists_lem_8 (fun i => i.elim) core_arithmetic_eq_lem_1284
    rw [hw]
    simpa only [Finset.univ_eq_empty, convex_measure_eq_zero_lem_830, convex_measure_eq_lem_2438] using hT
  · rw [hw]
    refine (ArtinGaloisNs2068.sum_le_lem_1500 E _ _).trans ?_
    calc ∑ j : Fin F.S.r, norm_integral_eq_of_measurable_lem (((E.A)⁻¹ * (F.σ j).toNNReal) • IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j))
          ≤ ∑ _j : Fin F.S.r, E.Z ^ 4 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [convex_measure_eq_lem_6884]
          calc _ ≤ 1 * E.Z ^ 4 :=
                mul_le_mul (by exact_mod_cast core_arithmetic_eq_lem_1284 j) (hF j) (convex_measure_eq_zero_lem_728 _) zero_le_one
            _ = E.Z ^ 4 := one_mul _
      _ = F.S.r * E.Z ^ 4 := by simp
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right h_lin_indep_hyp_70 (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ val_fld_588 (by norm_num)
  · rw [hw]
    refine AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402.artin_galois_eq_lem_2052 E.w Finset.univ fun j _ => ?_
    have h0 : ConvexMeasureConeNs2 (fun ω (i : Fin F.S.r) => MatrixLinearNs2588 F i ω) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j)) :=
      (convex_measure_eq_lem_6708 (h_diff_on_diff_hyp_30 j).1).mono fun ω ω' h => congrFun h j
    intro g hg
    rw [smul_comm, h0 g hg]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008.ArtinGaloisNs1798

end

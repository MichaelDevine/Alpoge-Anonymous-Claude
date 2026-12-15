module

public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568
public import Proofs.ArtinGalois.ArtinGaloisNs3168ArtinGaloisEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ArtinGalois.ArtinGaloisNs848ArtinGaloisEq
public import Proofs.WittSubspace.PlacedTensorLiouvilleMvpolyPolyEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs654

theorem artin_galois_eq_lem_6820 {D : Type} [Fintype D] [DecidableEq D] {P M N : ℕ} [NeZero N] (hN : N = P * M)
    {x y : convexMeasureDef_696 D N} (h1 : Local2.CoreArithmeticNs3248.zmodDef_106 P x = Local2.CoreArithmeticNs3248.zmodDef_106 P y)
    (h2 : Local2.CoreArithmeticNs3248.abelian_heights_ne_zero_lem_374 P M x = Local2.CoreArithmeticNs3248.abelian_heights_ne_zero_lem_374 P M y) : x = y := by
  funext c
  have e1 := congrFun h1 c
  have e2 := congrFun h2 c
  simp only [Local2.CoreArithmeticNs3248.zmodDef_106, Local2.CoreArithmeticNs3248.abelian_heights_ne_zero_lem_374] at e1 e2
  rw [ZMod.natCast_eq_natCast_iff'] at e1 e2
  have val_fld_4070 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h, zero_mul] at hN; omega
    · exact h
  have hx : (x c).val < M * P := by rw [mul_comm, ← hN]; exact (x c).val_lt
  have hy : (y c).val < M * P := by rw [mul_comm, ← hN]; exact (y c).val_lt
  have qx : (x c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hx
  have h_step_hyp_7324 : (y c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hy
  rw [Nat.mod_eq_of_lt qx, Nat.mod_eq_of_lt h_step_hyp_7324] at e2
  apply ZMod.val_injective
  rw [← Nat.div_add_mod (x c).val P, ← Nat.div_add_mod (y c).val P, e1, e2]

theorem artin_galois_eq_lem_2822 (E : SchemesCurvesNs564 L) {Γ Δ : Type} (Z : towerBound → Γ) (Z' : towerBound → Δ)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : IsMvpolyPolyIdealEqZeroPred12 E.w.W Z = IsMvpolyPolyIdealEqZeroPred12 E.w.W Z' := by
  unfold IsMvpolyPolyIdealEqZeroPred12
  congr 2
  exact Setoid.ext fun ω ω' => h ω ω'

theorem sum_le_lem_320 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem artin_galois_le_of_log_card_lem_2 (E : SchemesCurvesNs564 L) {S : Local2.CoreArithmeticNs3248.CoreArithmeticNs3722}
    (X : Local2.CoreArithmeticNs3248.CoreArithmeticNs2822 S E.w.D) {j : ℕ} (hj : j < S.r) {τ T : ℝ}
    (hτ : 2 * (Fintype.card E.w.D : ℝ) * S.Ω / S.N (j + 1) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log (Fintype.card (convexMeasureDef_696 E.w.D S.P × convexMeasureDef_696 E.w.D (S.IsSubmoduleIffPred60 j))) ≤ T) :
    dist (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X.X' j)) (IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => (X.δ j ω, X.H j ω)) ≤ 2 * AnalyticZeroFree.coreArithmeticDef_620 τ T := by
  have hsplit : IsMvpolyPolyIdealEqZeroPred12 E.w.W (X.X' j) =
      IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => (X.δ j ω, Local2.CoreArithmeticNs3248.abelian_heights_ne_zero_lem_374 S.P (S.IsSubmoduleIffPred60 j) (X.X' j ω)) := by
    apply artin_galois_eq_lem_2822 E
    intro ω ω'
    beta_reduce
    rw [← X.card_ne_lem_42 j ω, ← X.card_ne_lem_42 j ω']
    constructor
    · intro e
      rw [e]
    · intro e
      exact artin_galois_eq_lem_6820 (S.core_arithmetic_lt_lem_248 j) (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have h_step_hyp_26240 : Loc (X.X' j) := by
    refine (X.matrix_linear_eq_of_zmod_lem_106 (j + 1) (by omega)).1.convex_measure_eq_lem_7476 ?_
    intro ω ω' e
    have h := congrArg (fun t => t.1 ⟨j, by omega⟩) e
    simpa using h
  have h_mem_hyp_862 : Loc fun ω => (X.δ j ω, Local2.CoreArithmeticNs3248.abelian_heights_ne_zero_lem_374 S.P (S.IsSubmoduleIffPred60 j) (X.X' j ω)) := by
    refine h_step_hyp_26240.convex_measure_eq_lem_7476 ?_
    intro ω ω' e
    beta_reduce
    rw [← X.card_ne_lem_42 j ω, ← X.card_ne_lem_42 j ω', e]
  have h_step_hyp_36216 : Loc fun ω => (X.V ω, X.A ω) := by
    refine X.deriv_norm_eventually_lem.1.convex_measure_eq_lem_7476 ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.2.1, e.2.2.1⟩
  have h_step_hyp_14410 : Loc (X.H j) := by
    refine (h_step_hyp_36216.convex_measure_eq_lem_7476 X.core_arithmetic_eq_lem_24506).convex_measure_eq_lem_7476 ?_
    intro ω ω' e
    exact congrFun e ⟨j, hj⟩
  have h_le_hyp_8186 : Loc (X.δ j) := by
    refine h_step_hyp_26240.convex_measure_eq_lem_7476 ?_
    intro ω ω' e
    rw [← X.card_ne_lem_42 j ω, ← X.card_ne_lem_42 j ω', e]
  have h_eq_hyp_6732 : Loc fun ω => (X.δ j ω, X.H j ω) := h_le_hyp_8186.mvpoly_poly_eq_lem_28 h_step_hyp_14410
  have hpr : card_abs_prod_le_lem (fun ω => (X.δ j ω, Local2.CoreArithmeticNs3248.abelian_heights_ne_zero_lem_374 S.P (S.IsSubmoduleIffPred60 j) (X.X' j ω)) ≠
      (X.δ j ω, X.H j ω)) ≤ τ := by
    have he : (fun ω => (X.δ j ω, Local2.CoreArithmeticNs3248.abelian_heights_ne_zero_lem_374 S.P (S.IsSubmoduleIffPred60 j) (X.X' j ω)) ≠
        (X.δ j ω, X.H j ω)) = fun ω => Local2.CoreArithmeticNs3248.abelian_heights_ne_zero_lem_374 S.P (S.IsSubmoduleIffPred60 j) (X.X' j ω) ≠ X.H j ω := by
      funext ω
      simp only [ne_eq, Prod.mk.injEq, true_and]
    rw [he]
    exact (X.card_ne_lem_8 j hj).trans hτ
  rw [hsplit]
  exact convex_measure_le_of_log_card_lem_4 E.w.W h_mem_hyp_862 h_eq_hyp_6732 hpr hτ2 hT

end ArtinGaloisNs654

open ArtinGaloisNs654 in
theorem coreArithmeticDef_620 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 F.artinGaloisDef_1102) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 (artinGaloisDef_568 F)) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinGaloisNs1986.ArtinGaloisNs3168.artin_galois_eq_zero_lem_760 (L := L)
  refine ⟨0, c₀ + 10 * k + 51, ?_⟩
  intro E hE F _
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have hB : norm_integral_eq_of_measurable_lem F.B ≤ E.Z := (hc₀ E (hE.mono (by omega)) F).2.1
  have h_le_hyp_13692 : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hcR : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have h_mem_hyp_3552 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := E.exp_eventually_lem_18.1.2.2.2.1
  have h_le_hyp_1474 : (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ E.sc.lo := E.exp_eventually_lem_18.1.2.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_mem_hyp_3552
  have h_step_hyp_55652 : E.sc.T ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.lo :=
    calc E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.T := hE.2.1
      _ ≤ E.g.β * E.sc.T := h_step_hyp_55652
      _ ≤ (E.g.β * E.sc.T) ^ E.matrixDef_284 := le_self_pow₀ (by nlinarith) (by omega)
      _ ≤ E.sc.lo := h_le_hyp_1474
  have h_le_hyp_814 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    unfold SchemesCurvesNs564.Υ SchemesCurvesNs564.P
    push_cast
    exact E.prop_fld_1228
  have h_step_hyp_57772 : 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ (E.Υ : ℝ) ^ 2 :=
    calc 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ E.Z * E.Z * (E.Z ^ (k + 5)) ^ 40 := by
          gcongr; linarith
      _ = E.Z ^ (40 * k + 202) := by ring
      _ ≤ E.Z ^ (4 * (c₀ + 10 * k + 51)) := pow_le_pow_right₀ val_fld_588 (by omega)
      _ = ((E.Z ^ (c₀ + 10 * k + 51)) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := by gcongr
      _ ≤ (E.Υ : ℝ) ^ 2 := by gcongr
  have h_step_hyp_29356 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    exact le_trans (h2.le.trans h3) E.pow_le
  have h_eq_hyp_7458 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_diff_hyp).trans (by linarith)
  have h_log_le_hyp_616 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have h_le_hyp_12414 : (100 : ℝ) ≤ E.Z ^ (k + 5) := IsConvexMeasureExistsPred82.trans (le_self_pow₀ val_fld_588 (by omega))
  have hτ2 : ((E.Z ^ (k + 5)) ^ 40)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (h_le_hyp_12414.trans (le_self_pow₀ (by linarith) (by norm_num))))
  have h_step_hyp_30140 : AnalyticZeroFree.coreArithmeticDef_620 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) ≤ 2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ :=
    AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs848.artin_galois_le_lem_1670 h_le_hyp_12414 (by positivity) le_rfl
  have hd : ∀ j : Fin F.S.r, dist (IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.X' j)) (IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)) ≤
      2 * AnalyticZeroFree.coreArithmeticDef_620 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) := by
    intro j
    have h_le_hyp_10940 : (j : ℕ) < F.r := F.r_eq ▸ j.2
    refine artin_galois_le_of_log_card_lem_2 E F.X j.2 ?_ hτ2 ?_
    · have hN : F.S.Ω * E.Υ ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by
        have a3 : F.S.N F.r ≤ F.S.N ((j : ℕ) + 1) := by
          rw [← F.r_eq]
          unfold Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.N
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _))
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
        calc F.S.Ω * E.Υ ^ 2 = E.Υ * (E.Υ * F.S.Ω) := by ring
          _ ≤ E.Υ * F.S.IsDetNormEqPred := Nat.mul_le_mul_left _ F.prop_fld_2048
          _ ≤ F.S.N F.r := F.core_arithmetic_le_lem_1444
          _ ≤ F.S.N ((j : ℕ) + 1) := a3
      have hN' : (F.S.Ω : ℝ) * (E.Υ : ℝ) ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by exact_mod_cast hN
      have h_le_hyp_1950 : (0 : ℝ) < F.S.N ((j : ℕ) + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have val_fld_2864 : ((E.Z ^ (k + 5)) ^ 40) ≠ 0 := by positivity
      rw [div_le_iff₀ h_le_hyp_1950]
      calc 2 * (Fintype.card E.w.D : ℝ) * F.S.Ω ≤ 2 * E.Z * F.S.Ω := by gcongr
        _ = ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (2 * E.Z * (E.Z ^ (k + 5)) ^ 40)) := by
          field_simp
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (E.Υ : ℝ) ^ 2) := by gcongr
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * F.S.N ((j : ℕ) + 1) := by gcongr
    · have hcard : Fintype.card (convexMeasureDef_696 E.w.D F.S.P × convexMeasureDef_696 E.w.D (F.S.IsSubmoduleIffPred60 j)) =
          F.S.N j ^ Fintype.card E.w.D := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card,
          F.S.core_arithmetic_lt_lem_248 j, mul_pow]
      have h_tendsto_hyp_50 : F.S.N j ≤ E.top := by
        rcases (F.side j h_le_hyp_10940.le).2.2 with h | h
        · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
        · exact h.le
      have h_le_hyp_1950 : (0 : ℝ) < F.S.N j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have h_log_ne_zero_hyp : Real.log (F.S.N j : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
        calc Real.log (F.S.N j : ℝ) ≤ Real.log (E.top : ℝ) :=
              Real.log_le_log h_le_hyp_1950 (by exact_mod_cast h_tendsto_hyp_50)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
              unfold SchemesCurvesNs564.top
              push_cast
              rw [Real.log_pow]
      have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      rw [hcard]
      push_cast
      rw [Real.log_pow]
      calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j : ℝ)
          ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ)) :=
            mul_le_mul_of_nonneg_left h_log_ne_zero_hyp (Nat.cast_nonneg _)
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
        _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
            mul_le_mul hceil h_eq_hyp_7458 (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_616) (by positivity)
        _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul_of_nonneg_left h_log_card_le_hyp_24 (by positivity)
        _ ≤ (E.Z ^ 5 + E.Z ^ 5) * E.Z := by gcongr; exact one_le_pow₀ val_fld_588
        _ = 2 * E.Z ^ 6 := by ring
        _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
        _ = E.Z ^ 7 := by ring
        _ ≤ E.Z ^ ((k + 5) * 20) := pow_le_pow_right₀ val_fld_588 (by omega)
        _ = (E.Z ^ (k + 5)) ^ 20 := pow_mul _ _ _
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (F.prop_fld_866 j) (mul_pos hβ h_diff_hyp).le
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ 2 * AnalyticZeroFree.coreArithmeticDef_620 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hD1 : dist F.artinGaloisDef_1102 (artinGaloisDef_568 F) ≤ ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * AnalyticZeroFree.coreArithmeticDef_620 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) := by
    unfold ArtinGaloisNs662.artinGaloisDef_1102 artinGaloisDef_568
    refine (sum_le_lem_320 _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left (hd j) (NNReal.coe_nonneg _)
  have val_fld_5152 : ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * AnalyticZeroFree.coreArithmeticDef_620 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) ≤
      ∑ _j : Fin F.S.r, E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul (hσ j) (by linarith) core_arithmetic_eq_zero_lem_46 (mul_pos hβ h_diff_hyp).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at val_fld_5152
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.prop_fld_1690
  have hx0 : 0 ≤ E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) := by
    have : 0 ≤ ((E.Z ^ (k + 5)) ^ 10)⁻¹ := by positivity
    have := (mul_pos hβ h_diff_hyp).le
    positivity
  have hD : dist F.artinGaloisDef_1102 (artinGaloisDef_568 F) ≤ E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹))) :=
    hD1.trans (val_fld_5152.trans (mul_le_mul_of_nonneg_right hr hx0))
  have h_step_hyp_43410 : E.S.b F.B (E.S.nu_2 F.artinGaloisDef_1102) - E.S.b F.B (E.S.nu_2 (artinGaloisDef_568 F)) ≤
      dist F.B F.B * norm_integral_eq_of_measurable_lem F.artinGaloisDef_1102 + norm_integral_eq_of_measurable_lem F.B * dist F.artinGaloisDef_1102 (artinGaloisDef_568 F) :=
    E.S.norm_iff_lem.witt_subspace_le_lem_456 F.B F.B F.artinGaloisDef_1102 (artinGaloisDef_568 F)
  rw [dist_self, zero_mul, zero_add] at h_step_hyp_43410
  have h_eq_hyp_322 : 4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hpos : (0 : ℝ) < (E.Z ^ (k + 5)) ^ 10 := by positivity
    have h_lt_hyp_1880 : (0 : ℝ) < E.Z ^ k := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ h_lt_hyp_1880]
    calc 4 * E.Z ^ 3 * E.Z ^ k ≤ E.Z * E.Z ^ 3 * E.Z ^ k := by gcongr; linarith
      _ = E.Z ^ (k + 4) := by ring
      _ ≤ E.Z ^ ((k + 5) * 10) := pow_le_pow_right₀ val_fld_588 (by omega)
      _ = (E.Z ^ (k + 5)) ^ 10 := pow_mul _ _ _
  have matrix_linear_mem_of_ideal_lem_42 : norm_integral_eq_of_measurable_lem F.B * dist F.artinGaloisDef_1102 (artinGaloisDef_568 F) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    calc norm_integral_eq_of_measurable_lem F.B * dist F.artinGaloisDef_1102 (artinGaloisDef_568 F)
        ≤ E.Z * (E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)))) :=
          mul_le_mul hB hD dist_nonneg h_diff_hyp.le
      _ = E.g.β * (4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_eq_hyp_322 hβ.le
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948

end

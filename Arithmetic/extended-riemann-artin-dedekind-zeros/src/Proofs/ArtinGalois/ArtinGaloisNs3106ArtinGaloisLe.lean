module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.SchemesCurvesNs564WittSubspaceLe
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ConvexMeasure.ConvexMeasureNs6PolyTotDeg
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3106
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1316 (E : SchemesCurvesNs564 L) (K : ℕ) (hE : E.ConvexMeasureSitesNs2 (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hcR : K + 2 ≤ E.matrixDef_284 := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.matrixDef_284 = E.sc.T ^ (E.matrixDef_284 - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.matrixDef_284 - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos val_fld_588) _) (pow_le_pow_left₀ (by linarith) hZT K)

theorem artin_galois_eq_lem_3520 (E : SchemesCurvesNs564 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : Option ν → towerBound → convexMeasureDef_696 E.w.D Q) (h : E.IsArtinGaloisPropPred54 W) : E.IsArtinGaloisPropPred54 (fun j : ν => W (some j)) := by
  let f : (Option ν → convexMeasureDef_696 E.w.D Q) →+ (ν → convexMeasureDef_696 E.w.D Q) :=
    { toFun := fun x j => x (some j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun i => i.elim 0 y, rfl⟩
  exact PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.comp h (f := fun x j => x (some j)) (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)

theorem core_arithmetic_prop_lem_1104 (E : SchemesCurvesNs564 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : ν → towerBound → convexMeasureDef_696 E.w.D Q) (h : E.IsArtinGaloisPropPred54 W) (i : ν) : MatrixLinearNs1134 (W i) :=
  PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.comp h (f := fun x => x i)
    (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : ν => convexMeasureDef_696 E.w.D Q) i) (Function.surjective_eval i))

theorem sum_ne_zero_of_abs_lem (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → towerBound → convexMeasureDef_696 E.w.D E.top, E.IsArtinGaloisPropPred54 W →
    (∀ j, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j)) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) (W (some j)) ω) ≤
      E.sc.τ / 8) →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.zmodZmodDef (F.CoreArithmeticNs1612 w))
        (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_le_lem_3488 hH κ (k + 2)
  obtain ⟨c2, h2⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_1134 (L := L) κ (k + 2)
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_le_lem_2484 (L := L)
  obtain ⟨combinatoricsGraphDef_634, h4⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_prop_lem_808 hH (k + κ + 2)
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + k + κ + 4, ?_⟩
  intro E hE F hM W hW hres w hw
  haveI : NeZero F.q := F.hq
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : E.Z ≠ 0 := by positivity
  have h_ne_zero_hyp_1744 : 1 ≤ E.matrixDef_284 := by have := hE.1; omega
  obtain ⟨h_eq_hyp_5914, h_step_hyp_57970, -, -⟩ := h3 E (hE.mono (by omega)) F
  have hct : E.ArtinGaloisNs1154 F.m F.c E.top := h_eq_hyp_5914 F.c (by simp) E.top (by simp)
  have h_eq_hyp_1886 : ∀ j, w j ≤ 1 := fun j => hw j
  have h_step_hyp_45058 : ∀ j, E.ArtinGaloisNs1154 F.m (w j • F.c) E.top := fun j =>
    ⟨hct.1, hct.2.1, hct.2.2.1, ArtinDedekindLSeries.SchemesCurvesNs564.matrix_linear_eq_lem_1930 hct.2.2.2.1 (h_eq_hyp_1886 j), hct.2.2.2.2⟩
  have h_step_hyp_30340 : E.ArtinGaloisNs1154 F.m 0 E.top := by
    have h0 : (0 : ConvexMeasureNs884 L) = (0 : ℝ≥0) • F.c := (zero_smul _ _).symm
    rw [h0]
    exact ⟨hct.1, hct.2.1, hct.2.2.1, ArtinDedekindLSeries.SchemesCurvesNs564.matrix_linear_eq_lem_1930 hct.2.2.2.1 zero_le_one, hct.2.2.2.2⟩
  have h_eq_hyp_1204 : ∀ {a : ConvexMeasureNs884 L} {q : ℕ}, E.ArtinGaloisNs1154 F.m a q → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩
  set a : Option (Fin F.M) → ConvexMeasureNs884 L := fun i => i.elim 0 fun j => w j • F.c with ha
  have h_step_hyp_22180 : ∀ i, E.ArtinGaloisNs1154 F.m (a i) E.top := by
    intro i
    cases i with
    | none => exact h_step_hyp_30340
    | some j => exact h_step_hyp_45058 j
  have h_integrable_hyp_114 : ∀ i, MatrixLinearNs1134 (W i) := core_arithmetic_prop_lem_1104 E W hW
  have hsplit : E.artinGaloisDef_332 a (fun _ => E.top) W =
      E.artinGaloisDef_332 (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j)) := by
    have hb := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_3760 (w := E.w) (X := W) hW (fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) E.top (W i))
      (fun i => E.ℛ.coreArithmeticDef_824 (W i) (h_eq_hyp_1204 (h_step_hyp_22180 i)) (h_step_hyp_22180 i).2.2.2.2 (h_integrable_hyp_114 i))
      (fun i => E.ℛ.fix (W i) (h_eq_hyp_1204 (h_step_hyp_22180 i)) (h_step_hyp_22180 i).2.2.2.2 (h_integrable_hyp_114 i))
    have hz : E.ℛ.matrix_linear_exists_lem_470 (a none) E.top (W none) = 0 := E.ℛ.zero E.top (W none)
    show core_arithmetic_prop_lem_1546 Finset.univ (fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) E.top (W i)) = _
    rw [hb, hz, CoreArithmeticNs3666.convex_measure_eq_lem_2438]
    rfl
  have hR := h2 E (hE.mono (by omega)) F.m (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j))
    (by simpa using hM) (fun j => h_step_hyp_45058 j) (artin_galois_eq_lem_3520 E W hW)
  have hG := h1 E (hE.mono (by omega)) F hM w hw
  set δ : ℝ := (E.Z ^ (k + κ + 2))⁻¹ with hδ
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ δ := artin_galois_le_lem_1316 E (k + κ + 2) (hE.mono (by omega))
  have h_mem_hyp_2456 := (h4 E (hE.mono (by omega)) F).1
  have h_abs_hyp_36 : ∀ j, dist (w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) (E.core_arithmetic_le_lem_14 (w j • F.c) E.top (W (some j))) ≤ δ + δ := by
    intro j
    have core_arithmetic_eq_lem_3242 : dist (E.core_arithmetic_le_lem_14 F.c F.q (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j))) (E.core_arithmetic_le_lem_14 F.c E.top (W (some j))) ≤ δ :=
      h_mem_hyp_2456 F.q E.top (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j)) (W (some j)) (h_step_hyp_57970 F.q (by simp)) (h_step_hyp_57970 E.top (by simp))
        ((ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_prop_lem_638 F).2.2.1 j) (h_integrable_hyp_114 (some j)) (hres j)
    have has_deriv_eq_lem_62 : dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 (w j • F.c) E.top (W (some j))))
        (E.S.zmodZmodDef (w j • E.ℛ.matrix_linear_exists_lem_470 F.c E.top (W (some j)))) ≤ E.sc.e * E.sc.T ^ 2 :=
      (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _).trans
        (ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_lem_38 E.ℛ (h_eq_hyp_1886 j) h_ne_zero_hyp_1744 (h_eq_hyp_1204 hct) (h_eq_hyp_1204 (h_step_hyp_45058 j)) hct.2.2.2.2 (h_integrable_hyp_114 (some j)))
    have hwr : ((w j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h_eq_hyp_1886 j
    calc dist (w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) (E.core_arithmetic_le_lem_14 (w j • F.c) E.top (W (some j)))
        ≤ dist (w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) (E.S.zmodZmodDef (w j • E.ℛ.matrix_linear_exists_lem_470 F.c E.top (W (some j)))) +
          dist (E.S.zmodZmodDef (w j • E.ℛ.matrix_linear_exists_lem_470 F.c E.top (W (some j)))) (E.core_arithmetic_le_lem_14 (w j • F.c) E.top (W (some j))) :=
          dist_triangle _ _ _
      _ ≤ δ + δ := by
        refine add_le_add ?_ ?_
        · rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.matrix_linear_eq_lem_886, CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
          exact (mul_le_of_le_one_left dist_nonneg hwr).trans core_arithmetic_eq_lem_3242
        · rw [dist_comm]
          exact has_deriv_eq_lem_62.trans h_ideal_eq_hyp_18
  have hmid : dist (core_arithmetic_prop_lem_1546 Finset.univ fun j => w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j))
      (core_arithmetic_prop_lem_1546 Finset.univ fun j => E.core_arithmetic_le_lem_14 (w j • F.c) E.top (W (some j))) ≤ 2 * (E.Z ^ (k + 2))⁻¹ := by
    refine (ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs6.sum_le_lem_1180 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => h_abs_hyp_36 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have prop_fld_1140 : E.Z ^ (k + κ + 2) = E.Z ^ (k + 2) * E.Z ^ κ := by ring
    calc (F.M : ℝ) * (δ + δ) ≤ E.Z ^ κ * (δ + δ) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 * (E.Z ^ (k + 2))⁻¹ := by rw [hδ, prop_fld_1140]; field_simp; ring
  have hfin : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have mvpoly_poly_submodule_exists_lem_6 : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by rw [pow_add, mul_inv]
    have h_step_hyp_55092 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hZ2
    have core_arithmetic_exists_lem_758 : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    calc 4 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by rw [mvpoly_poly_submodule_exists_lem_6]; ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_step_hyp_55092 core_arithmetic_exists_lem_758
      _ = (E.Z ^ k)⁻¹ := mul_one _
  rw [hsplit]
  calc dist (E.S.zmodZmodDef (F.CoreArithmeticNs1612 w)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j)))
      ≤ dist (E.S.zmodZmodDef (F.CoreArithmeticNs1612 w)) (core_arithmetic_prop_lem_1546 Finset.univ fun j => w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) +
        dist (core_arithmetic_prop_lem_1546 Finset.univ fun j => w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j))
          (core_arithmetic_prop_lem_1546 Finset.univ fun j => E.core_arithmetic_le_lem_14 (w j • F.c) E.top (W (some j))) +
        dist (core_arithmetic_prop_lem_1546 Finset.univ fun j => E.core_arithmetic_le_lem_14 (w j • F.c) E.top (W (some j)))
          (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        refine add_le_add (add_le_add hG hmid) ?_
        rw [dist_comm]; exact hR
    _ = 4 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ (E.Z ^ k)⁻¹ := hfin

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3106

end

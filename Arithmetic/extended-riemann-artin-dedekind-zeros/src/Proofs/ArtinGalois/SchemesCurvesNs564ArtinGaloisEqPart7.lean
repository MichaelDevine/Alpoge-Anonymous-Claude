module
public import Proofs.ArtinGalois.SchemesCurvesNs564SumLe1366
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs720WittSubspace102
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.CoreArithmeticNs3154ArtinGalois1740
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1318

theorem artin_galois_eq_lem_7274 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → ConvexMeasureNs884 L)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (hFa : ∀ i, E.ArtinGaloisNs1154 m (a i) (q i))
    (hX : E.IsArtinGaloisPropPred54 X) : ConvexMeasureConeNs2 (fun ω i => X i ω) (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) := by
  have hfix : ConvexMeasureConeNs2 (fun ω i => X i ω) (E.artinGaloisDef_332 a q X) := by
    show ConvexMeasureConeNs2 _ (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i))
    refine AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3154.artin_galois_prop_lem_1740 E.w Finset.univ (Chain2.zmod_eventually_lem_12 _) fun i _ => ?_
    have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hFa i).2.2.2.1⟩
    have hf := E.ℛ.fix (X i) core_arithmetic_prop_lem_2528 (hFa i).2.2.2.2 (artin_galois_prop_lem_2144 E X hX i)
    have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (X i) (fun ω j => X j ω) := fun ω ω' h => congrFun h i
    intro g hg
    apply hf g
    funext ω
    exact h_eq_hyp_9734 _ _ (congrFun hg ω)
  intro g hg
  rw [← ArtinDedekindLSeries.ConvexMeasureIncNs.convex_measure_eq_lem_1212 E.S g (E.artinGaloisDef_332 a q X), hfix g hg]

theorem card_le_lem_576 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a : ι → ConvexMeasureNs884 L) (s : ConvexMeasureNs884 L) (mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 : ι → ℕ)
      [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)] [∀ i, NeZero (h_step_hyp_62858 i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i))
      (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.ArtinGaloisNs1154 m (a i) (mvpoly_poly_tot_deg_eq_lem_10 i)) →
      (∀ i, E.ArtinGaloisNs1154 m s (h_step_hyp_62858 i)) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s → (∀ i, E.SchemesCurvesNs40 m r (h_step_hyp_62858 i)) →
      E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 D → MatrixLinearNs1134 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨artinGaloisDef_324, hI⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720.card_le_lem_68 (L := L) κ (k + κ + 1)
  obtain ⟨matrixDef_390, hM⟩ := card_le_lem_878 (L := L) κ
  refine ⟨0, max artinGaloisDef_324 matrixDef_390, ?_⟩
  intro E hE ι _ _ m r a s mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 _ _ X D hcard _ hFa hFs _ _ hX _ hXD
  have h1 := hI E (hE.mono (le_max_left _ _)) m (fun _ => s) h_step_hyp_62858 D (fun ω i => X i ω)
    (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X)) hcard hFs hXD (artin_galois_eq_lem_7274 E m a mvpoly_poly_tot_deg_eq_lem_10 X hFa hX)
  have norm_le_lem := hM E (hE.mono (le_max_right _ _)) m a mvpoly_poly_tot_deg_eq_lem_10 X hcard hFa (artin_galois_prop_lem_2144 E X hX)
  have hr : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X)) = norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X) :=
    ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X)
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : E.Z ≠ 0 := by positivity
  rw [convex_measure_eq_lem_500]
  calc tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X))
        ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X)) * (E.Z ^ (k + κ + 1))⁻¹ := h1
    _ ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 1))⁻¹ := by rw [hr]; gcongr
    _ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 1 = k + (κ + 1) by ring, pow_add E.Z k (κ + 1), mul_inv, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero _ h_diff_hyp), mul_one]
theorem card_le_lem_40 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → ConvexMeasureNs884 L) (s : ConvexMeasureNs884 L) (mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_25526 h_step_hyp_62858 : ι → ℕ)
      [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)] [∀ i, NeZero (h_step_hyp_25526 i)] [∀ i, NeZero (h_step_hyp_62858 i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i))
      (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_25526 i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.ArtinGaloisNs1154 m (a i) (mvpoly_poly_tot_deg_eq_lem_10 i)) →
      (∀ i, E.ArtinGaloisNs1154 m (c i) (h_step_hyp_25526 i)) → (∀ i, E.ArtinGaloisNs1154 m s (h_step_hyp_62858 i)) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.SchemesCurvesNs40 m r (h_step_hyp_62858 i)) → E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 W → E.IsArtinGaloisPropPred54 D →
      MatrixLinearNs1134 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c h_step_hyp_25526 W)) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X ⊞₂ E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c h_step_hyp_25526 W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', h_mem_hyp_3274, hO⟩ := card_le_lem_576 (L := L) κ (2 * (k + κ + 5))
  obtain ⟨cN, hN⟩ := card_le_lem_62 (L := L) κ (2 * (k + κ + 5))
  obtain ⟨matrixDef_284, hR⟩ := card_le_lem_174 (L := L) κ (k + 1)
  obtain ⟨matrixDef_390, hM⟩ := card_le_lem_878 (L := L) κ
  refine ⟨k', max (max h_mem_hyp_3274 cN) (max matrixDef_284 matrixDef_390), ?_⟩
  intro E hE ι _ _ m r a c s mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_25526 h_step_hyp_62858 _ _ _ X W D hcard hr hFa hFc hFs hRs h_step_hyp_56438 hX hW hD hXD
  have h_eq_hyp_4800 := hO E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r a s mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 X D hcard hr hFa hFs hRs
    h_step_hyp_56438 hX hD hXD
  have hN' := hN E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m a (fun _ => s) mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 X D hcard
    hcard hFa hFs hX hD
  have hR' := hR E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m (fun _ => s) c h_step_hyp_62858 h_step_hyp_25526 D W hcard
    hcard hFs hFc hD hW
  have h_eq_hyp_778 := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have norm_le_lem := hM E h_eq_hyp_778 m a mvpoly_poly_tot_deg_eq_lem_10 X hcard hFa (artin_galois_prop_lem_2144 E X hX)
  have convexMeasureDef_254 := hM E h_eq_hyp_778 m (fun _ => s) h_step_hyp_62858 D hcard hFs (artin_galois_prop_lem_2144 E D hD)
  have matrix_linear_le_lem_2276 := hM E h_eq_hyp_778 m c h_step_hyp_25526 W hcard hFc (artin_galois_prop_lem_2144 E W hW)
  set A := E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X with h_step_hyp_60346
  set S := E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D with h_step_hyp_43226
  set C := E.artinGaloisDef_332 c h_step_hyp_25526 W with h_step_hyp_33144
  set K := k + κ + 5 with hK
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_le_hyp_9470 : (0 : ℝ) < (E.Z ^ K)⁻¹ := by positivity
  have e2 : (E.Z ^ (2 * K))⁻¹ = ((E.Z ^ K)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul, mul_comm K 2]
  rw [e2] at h_eq_hyp_4800 hN'
  have hsq := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_826 E.S A S
  have core_arithmetic_exists_lem_828 : 0 ≤ dist (E.S.zmodZmodDef (A ⊞₂ S)) (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) := dist_nonneg
  have hd : dist (E.S.zmodZmodDef (A ⊞₂ S)) (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) ≤ 2 * (E.Z ^ K)⁻¹ := by
    by_contra h_eventually_hyp_128
    have hcon := not_le.mp h_eventually_hyp_128
    have := mul_lt_mul'' hcon hcon (by positivity) (by positivity)
    nlinarith
  have submoduleDef_132 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef A) = norm_integral_eq_of_measurable_lem A := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S A
  have IsCoreArithmeticEqPred2478 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef S) = norm_integral_eq_of_measurable_lem S := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S S
  have matrix_linear_eq_lem_5424 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef C) = norm_integral_eq_of_measurable_lem C := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S C
  have prod_prop_lem : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef A) + norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef S) := by
    have hb := convex_measure_eq_lem_7224 (E.S.zmodZmodDef A) (E.S.zmodZmodDef S) 0 0
    rwa [convex_measure_eq_lem_2852] at hb
  have hd' : dist (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) (E.S.zmodZmodDef (A ⊞₂ S)) ≤ 2 * (E.Z ^ K)⁻¹ := by rw [dist_comm]; exact hd
  have matrix_linear_mem_of_ideal_lem_42 := artin_galois_le_lem_484 (x := E.S.zmodZmodDef C) hd'
  have hsup := convex_measure_le_lem_3684 (E.S.zmodZmodDef C) (E.S.zmodZmodDef A) (E.S.zmodZmodDef S)
  rw [convex_measure_eq_lem_500 (E.S.zmodZmodDef C) (E.S.zmodZmodDef A), convex_measure_eq_lem_500 (E.S.zmodZmodDef C) (E.S.zmodZmodDef S)] at hsup
  rw [convex_measure_eq_lem_500 (E.S.zmodZmodDef C) (E.S.zmodZmodDef (A ⊞₂ S))] at matrix_linear_mem_of_ideal_lem_42
  have h_abs_hyp_112 : tensorLiouvilleDef_126 (E.S.zmodZmodDef C) (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) - 2 * (E.Z ^ K)⁻¹ *
      (norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef C) + 2 * norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) + 2 * (E.Z ^ K)⁻¹) ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef (A ⊞₂ S)) (E.S.zmodZmodDef C) :=
    matrix_linear_mem_of_ideal_lem_42
  rw [convex_measure_eq_lem_500 (E.S.zmodZmodDef C) (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S)] at h_abs_hyp_112
  set t := (E.Z ^ k)⁻¹ with ht
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have h_sqrt_le_hyp_14 : (0 : ℝ) < E.Z ^ (κ + 1) := by positivity
  have h_step_hyp_13734 : (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) = t * (E.Z ^ 4)⁻¹ := by
    rw [hK, ht, show k + κ + 5 = k + 4 + (κ + 1) by ring, pow_add, pow_add, mul_inv, mul_inv]
    field_simp
  have schemes_curves_mem_lem_272 : (E.Z ^ (k + 1))⁻¹ = t * E.Z⁻¹ := by rw [ht, pow_succ, mul_inv]
  have h_step_hyp_1252 : (E.Z ^ 4)⁻¹ ≤ (100 : ℝ)⁻¹ ^ 4 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) IsConvexMeasureExistsPred82) 4
  have val_fld_588 : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) IsConvexMeasureExistsPred82
  have h_le_hyp_12386 : (E.Z ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_le_hyp_12024 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
  have h_eq_hyp_8556 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef C) ≤ E.Z ^ (κ + 1) := by rw [matrix_linear_eq_lem_5424]; exact matrix_linear_le_lem_2276
  have hny : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) ≤ 2 * E.Z ^ (κ + 1) := by rw [submoduleDef_132, IsCoreArithmeticEqPred2478] at prod_prop_lem; linarith
  have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef C) := dist_nonneg
  have hy0 : 0 ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) := dist_nonneg
  have h_sum_hyp_8 : 2 * (E.Z ^ K)⁻¹ * (norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef C) + 2 * norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) := by
    have h_le_hyp_2044 : (2 : ℝ) ≤ E.Z ^ (κ + 1) := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.Z) (by omega))
    have : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef C) + 2 * norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) + 2 * (E.Z ^ K)⁻¹ ≤ 6 * E.Z ^ (κ + 1) := by
      linarith
    calc _ ≤ 2 * (E.Z ^ K)⁻¹ * (6 * E.Z ^ (κ + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h_lt_hyp_302 : 2 * (E.Z ^ K)⁻¹ * (norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef C) + 2 * norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef A ⊞₂ E.S.zmodZmodDef S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (t * (E.Z ^ 4)⁻¹) := by
    rw [← h_step_hyp_13734]; linarith
  rw [schemes_curves_mem_lem_272] at hR'
  have hfin : 12 * (t * (E.Z ^ 4)⁻¹) + t * E.Z⁻¹ ≤ t := by
    have h1 : t * (E.Z ^ 4)⁻¹ ≤ t * (100 : ℝ)⁻¹ ^ 4 := mul_le_mul_of_nonneg_left h_step_hyp_1252 matrix_linear_exists_lem_1318.le
    have h2 : t * E.Z⁻¹ ≤ t * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left val_fld_588 matrix_linear_exists_lem_1318.le
    nlinarith
  linarith

end ArtinGaloisNs1318

end ArtinDedekindLSeries.SchemesCurvesNs564

end

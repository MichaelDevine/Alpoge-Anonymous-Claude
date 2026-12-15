module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.FilterZmod308
public import Proofs.ConvexMeasure.ConvexMeasureNs292ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1332ConvexMeasure782
public import Proofs.ConvexMeasure.ConvexMeasureNs112ConvexMeasure336
public import Proofs.ConvexMeasure.ConvexMeasureNs1266Card26
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.MatrixLinear.CoreArithmeticNs32MatrixLinearEq
public import Proofs.ArtinGalois.ConvexMeasureNs2076ArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_prop_lem_206 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : ConvexMeasureNs1216 K Q) (hK : K' ≤ K) :
    ConvexMeasureNs1216 K' Q := by
  intro i
  refine le_trans ?_ (h i)
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem convex_measure_le_lem_3426 {sc : CoreArithmeticNs3364} (hT : (100 : ℝ) ^ 27 ≤ sc.T) : 45 * ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) = 100 ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (42 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) := by rw [h1] at h2; linarith
  unfold ConvexMeasureNs1482.tendstoDef
  have e2 : -((1 / 3 : ℝ) ^ 3) = -((1 / 3 : ℝ) ^ 2) + 2 / 27 := by norm_num
  rw [e2, Real.rpow_add val_fld_2864]
  have h4 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 2)) := by positivity
  nlinarith

open Classical in
theorem log_le_lem_136 : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) (B : towerBound → MatrixLinearNs796 (κ := κ) Q), MatrixLinearNs1134 B →
      sc.ω.ConvexMeasureNs2124 (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ sc.n)),
        CombinatoricsGraphNs150 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.primeDef_126 P ((convexMeasureDef_876 ϖ R fun v => convexMeasureDef_134 (κ := κ) J v).Y B))
          ((w.core P).convexMeasureDef_4 (ϖ⁻¹ • zmodDef_6 (P : ℕ) (zmodDef_308 P) (fun x => (ϖ * mvpolyPolyDef_574 (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 P x))) •
            core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
              IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 P x))) (Node2.IsSubmoduleIffPred P (some 0)))) ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
  obtain ⟨coreArithmeticDef_2748, hA⟩ := ConvexMeasureNs1332.log_le_lem_96
  obtain ⟨artinGaloisDef_92, hB⟩ := ConvexMeasureNs292.convex_measure_le_lem_1562
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ConvexMeasureNs112.convex_measure_le_lem_4384
  obtain ⟨cont_deriv_norm_eq_lem_4, h_le_hyp_5952⟩ := ConvexMeasureNs1266.log_le_lem_1564
  refine ⟨0, max (max coreArithmeticDef_2748 artinGaloisDef_92) (max (max mvpoly_poly_coeff_le_lem_92 cont_deriv_norm_eq_lem_4) 30), ?_⟩
  intro w sc g h_le_hyp_8786 Θ hΘ h_eq_hyp_7168 κ m hm1 h_le_hyp_6188 h_le_hyp_4042 ϖ R h_le_hyp_1090 h_le_hyp_4038 h_lt_hyp_452 h_eq_hyp_8782 Q _ h_step_hyp_27444 diff_on_diff_exists_lem_8 a J B h_ne_zero_hyp_2002
  have h_step_hyp_61688 : coreArithmeticDef_2748 ≤ max (max coreArithmeticDef_2748 artinGaloisDef_92) (max (max mvpoly_poly_coeff_le_lem_92 cont_deriv_norm_eq_lem_4) 30) := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_eq_hyp_5226 : artinGaloisDef_92 ≤ max (max coreArithmeticDef_2748 artinGaloisDef_92) (max (max mvpoly_poly_coeff_le_lem_92 cont_deriv_norm_eq_lem_4) 30) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ max (max coreArithmeticDef_2748 artinGaloisDef_92) (max (max mvpoly_poly_coeff_le_lem_92 cont_deriv_norm_eq_lem_4) 30) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have h_step_hyp_41072 : cont_deriv_norm_eq_lem_4 ≤ max (max coreArithmeticDef_2748 artinGaloisDef_92) (max (max mvpoly_poly_coeff_le_lem_92 cont_deriv_norm_eq_lem_4) 30) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have h_le_hyp_1580 : 30 ≤ max (max coreArithmeticDef_2748 artinGaloisDef_92) (max (max mvpoly_poly_coeff_le_lem_92 cont_deriv_norm_eq_lem_4) 30) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have h_le_hyp_718 : ∀ c' ≤ max (max coreArithmeticDef_2748 artinGaloisDef_92) (max (max mvpoly_poly_coeff_le_lem_92 cont_deriv_norm_eq_lem_4) 30), Θ ^ c' ≤ sc.T := fun c' h =>
    (pow_le_pow_right₀ h_le_hyp_10286 h).trans h_eq_hyp_7168
  have hβ : sc.T ^ (max (max coreArithmeticDef_2748 artinGaloisDef_92) (max (max mvpoly_poly_coeff_le_lem_92 cont_deriv_norm_eq_lem_4) 30)) ≤ g.β := h_le_hyp_8786.exp_eventually_lem_18.2.2.2.1
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by
    have h1 : 1 ≤ sc.T ^ (max (max coreArithmeticDef_2748 artinGaloisDef_92) (max (max mvpoly_poly_coeff_le_lem_92 cont_deriv_norm_eq_lem_4) 30)) := one_le_pow₀ (by linarith)
    nlinarith
  have h_le_hyp_6576 : ∀ c' ≤ max (max coreArithmeticDef_2748 artinGaloisDef_92) (max (max mvpoly_poly_coeff_le_lem_92 cont_deriv_norm_eq_lem_4) 30), ConvexMeasureNs1216 ((g.β * sc.T) ^ c') Q := fun c' h =>
    convex_measure_prop_lem_206 h_step_hyp_27444 (pow_le_pow_right₀ h_le_hyp_5008 h)
  have h_step_hyp_22994 := hA w sc g (h_le_hyp_8786.mono h_step_hyp_61688) Θ hΘ (h_le_hyp_718 coreArithmeticDef_2748 h_step_hyp_61688) κ m hm1 h_le_hyp_6188 h_le_hyp_4042 Q (h_le_hyp_6576 coreArithmeticDef_2748 h_step_hyp_61688) diff_on_diff_exists_lem_8 a J B h_ne_zero_hyp_2002
  have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_step_hyp_2420 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ 1 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_card_eq_hyp_36 := hB w sc g (h_le_hyp_8786.mono h_eq_hyp_5226) ϖ R h_le_hyp_1090 h_le_hyp_4038 h_lt_hyp_452 h_eq_hyp_8782
    (fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_134 (κ := κ) J (injAbsDef_2 i))) h_step_hyp_51018 h_step_hyp_2420
    (fun i => hC w sc g (h_le_hyp_8786.mono h_eq_zero_hyp_128) Θ hΘ (h_le_hyp_718 mvpoly_poly_coeff_le_lem_92 h_eq_zero_hyp_128) κ m hm1 h_le_hyp_6188 h_le_hyp_4042 ϖ R h_le_hyp_1090 h_lt_hyp_452 Q a J (injAbsDef_2 i))
    (fun i => h_le_hyp_5952 w sc g (h_le_hyp_8786.mono h_step_hyp_41072) Θ hΘ (h_le_hyp_718 cont_deriv_norm_eq_lem_4 h_step_hyp_41072) κ m hm1 h_le_hyp_6188 h_le_hyp_4042 ϖ R h_le_hyp_1090 h_le_hyp_4038 h_lt_hyp_452 h_eq_hyp_8782 Q
      (h_le_hyp_6576 cont_deriv_norm_eq_lem_4 h_step_hyp_41072) diff_on_diff_exists_lem_8 a J (injAbsDef_2 i)) le_rfl B h_ne_zero_hyp_2002
  have h_le_hyp_14818 : (100 : ℝ) ^ 27 ≤ sc.T :=
    le_trans (pow_le_pow_left₀ (by norm_num) hΘ 27) (h_le_hyp_718 27 (by omega))
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 _ h_step_hyp_22994 h_card_eq_hyp_36) (by norm_num) fun P _ hP => ?_
  obtain ⟨hL, hC'⟩ := hP
  intro h7 E hE
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have coeff_ne_zero_of_val_lem : ∀ k : ℕ, 0 < k → k < (P : ℕ) → ((k : ℕ) : (ZMod (P : ℕ))) ≠ 0 := fun k hk primeZmodDef_58 h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have h_step_hyp_48100 : (1 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast coeff_ne_zero_of_val_lem 1 (by norm_num) (by omega)
  have h_le_hyp_11598 : (2 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast coeff_ne_zero_of_val_lem 2 (by norm_num) (by omega)
  have h21 : (2 : (ZMod (P : ℕ))) ≠ 1 := fun h => h_step_hyp_48100 (by linear_combination h)
  have h_le_hyp_7232 : (-2 : (ZMod (P : ℕ))) ≠ -1 := fun h => h_step_hyp_48100 (by linear_combination -h)
  let artin_galois_eq_lem_2998 : Node2 → (w.core P).W'.M.F := fun v => core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
    IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) v
  let y : Fin 3 → (w.core P).W'.M.F := fun i => mvpolyPolyDef_574 (injAbsDef_2 i) • artin_galois_eq_lem_2998 (injAbsDef_2 i)
  let IsArtinGaloisMemPred14 : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun x => (ϖ * mvpolyPolyDef_574 (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 (P : ℕ) x))) • artin_galois_eq_lem_2998 (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 (P : ℕ) x))
  let z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun u =>
    if u = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 0 else if u = ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 1 else ϖ • y 2
  have hbase : ∀ i : Fin 3, injAbsDef_2 i = polynomial_rings_dvd_of_mvpoly_poly_lem (![2, 1, 0] i) := by
    intro i
    fin_cases i <;> rfl
  have h_step_hyp_22396 : ∀ v : Node2, (mvpolyPolyDef_574 v : ℝ) ≤ 4 := by
    intro v
    cases v <;> norm_num [mvpolyPolyDef_574]
  have hy0 : ∀ i, (y i).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro i
    show (mvpolyPolyDef_574 (injAbsDef_2 i) • artin_galois_eq_lem_2998 (injAbsDef_2 i)).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.integral_le_lem_12, hbase i,
      show (artin_galois_eq_lem_2998 (polynomial_rings_dvd_of_mvpoly_poly_lem (![2, 1, 0] i))).integrable_integral_eq_of_tendsto_lem = 0 from (hL h7 E hE (![2, 1, 0] i)).2, mul_zero]
  have h_step_hyp_21172 : z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 0 := by simp [z']
  have matrix_linear_eq_lem_13028 : z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 1 := by simp [z', h_step_hyp_48100]
  have hz2 : z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 2 := by simp [z', h_le_hyp_11598, h21]
  have hc := hC' h7 y z' hy0 h_step_hyp_21172 matrix_linear_eq_lem_13028 hz2
  have h_step_hyp_18476 : zmodDef_330 (P : ℕ) ((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 0 := by simp [zmodDef_330, polynomial_rings_dvd_of_mvpoly_poly_lem, Node2.IsSubmoduleIffPred]
  have h_le_hyp_1416 : zmodDef_330 (P : ℕ) ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 1 := by simp [zmodDef_330, polynomial_rings_dvd_of_mvpoly_poly_lem, Node2.IsSubmoduleIffPred, h_le_hyp_7232]
  have h_step_hyp_57164 : zmodDef_330 (P : ℕ) OnePoint.infty = 2 := by simp [zmodDef_330, polynomial_rings_dvd_of_mvpoly_poly_lem, Node2.IsSubmoduleIffPred]
  have h_step_hyp_7210 := ArtinDedekindLSeries.CoreArithmeticNs32.zmod_eq_lem_1128 (P : ℕ) hP2 IsArtinGaloisMemPred14 z'
    (by rw [hz2]; simp only [IsArtinGaloisMemPred14, h_step_hyp_18476, y, mul_smul]; rfl)
    (by rw [matrix_linear_eq_lem_13028]; simp only [IsArtinGaloisMemPred14, h_le_hyp_1416, y, mul_smul]; rfl)
    (by rw [h_step_hyp_21172]; simp only [IsArtinGaloisMemPred14, h_step_hyp_57164, y, mul_smul]; rfl)
  have prop_fld_854 : zmodDef_308 (P : ℕ) = {((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), OnePoint.infty} := by
    ext x
    simp only [zmodDef_308, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      fin_cases v <;> simp [polynomial_rings_dvd_of_mvpoly_poly_lem, Node2.IsSubmoduleIffPred]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [polynomial_rings_dvd_of_mvpoly_poly_lem, Node2.IsSubmoduleIffPred]⟩
      · exact ⟨1, by simp [polynomial_rings_dvd_of_mvpoly_poly_lem, Node2.IsSubmoduleIffPred]⟩
      · exact ⟨2, by simp [polynomial_rings_dvd_of_mvpoly_poly_lem, Node2.IsSubmoduleIffPred]⟩
  have h_step_hyp_6348 : Node2.IsSubmoduleIffPred (P : ℕ) (some 0) = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) := by simp [Node2.IsSubmoduleIffPred]
  have h_ne_zero_hyp_1776 : (ϖ : ℝ≥0) ≠ 0 := by
    intro h
    have : (ϖ : ℝ) = 0 := by rw [h]; rfl
    linarith
  have hinv : ϖ⁻¹ = (3 : ℝ≥0) * (3 * ϖ)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  show dist (w.A.primeDef_126 P ((3 : ℝ≥0) • (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R
      fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_134 (κ := κ) J (injAbsDef_2 i))).Y B))
    ((w.core P).convexMeasureDef_4 (ϖ⁻¹ • zmodDef_6 (P : ℕ) (zmodDef_308 (P : ℕ)) IsArtinGaloisMemPred14 (Node2.IsSubmoduleIffPred (P : ℕ) (some 0)))) ≤ ConvexMeasureNs1482.tendstoDef sc 3
  rw [prop_fld_854, h_step_hyp_6348, ← h_step_hyp_7210, hinv, mul_smul, Core.convex_measure_eq_zero_lem_566, MatrixLinearNs110.convex_measure_eq_lem_6320, ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076.abs_le_lem_2030]
  have val_fld_5684 : ∀ i : Fin 3, dist (w.A.primeDef_126 P ((ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_134 (κ := κ) J (injAbsDef_2 i))).Y B))
      ((w.core P).convexMeasureDef_4 (y i)) ≤ 4 * ConvexMeasureNs1482.tendstoDef sc 2 := by
    intro i
    show dist (w.A.primeDef_126 P (mvpolyPolyDef_574 (injAbsDef_2 i) • (convexMeasureDef_134 (κ := κ) J (injAbsDef_2 i)).Y B))
      ((w.core P).convexMeasureDef_4 (mvpolyPolyDef_574 (injAbsDef_2 i) • artin_galois_eq_lem_2998 (injAbsDef_2 i))) ≤ 4 * ConvexMeasureNs1482.tendstoDef sc 2
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, Core.convex_measure_eq_zero_lem_566, ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076.abs_le_lem_2030, hbase i]
    have h := (hL h7 E hE (![2, 1, 0] i)).1
    exact mul_le_mul (h_step_hyp_22396 _) h dist_nonneg (by norm_num)
  rw [Fin.sum_univ_three] at hc
  have h_eq_hyp_8478 := convex_measure_le_lem_3426 h_le_hyp_14818
  have h_ne_zero_hyp_608 := val_fld_5684 0
  have val_fld_1682 := val_fld_5684 1
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := val_fld_5684 2
  push_cast
  linarith

end ArtinDedekindLSeries.Filter

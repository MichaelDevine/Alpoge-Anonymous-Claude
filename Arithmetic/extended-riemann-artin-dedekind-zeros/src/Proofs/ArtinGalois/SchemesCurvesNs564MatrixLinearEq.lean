module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs3140SumMem1982
public import Proofs.ArtinGalois.ArtinGaloisNs3140ArtinGaloisLePart3
public import Proofs.CombinatoricsGraph.ArtinGaloisNs3140CardExists78
public import Proofs.ArtinGalois.ArtinGaloisNs3140DetEq208

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrix_linear_eq_zero_lem_1342 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : ArtinGaloisNs950 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.IsArtinGaloisNeZeroPred16 f f' →
      ((E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, ConvexMeasureNs1540 E.w E.sc m (q i)) →
      (∀ i, E.SchemesCurvesNs40 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (q i)) → E.IsArtinGaloisPropPred54 X →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := ArtinGaloisNs3140.card_exists_lem_78 hH (κ + 4) (k + κ + 11)
  obtain ⟨cont_deriv_norm_eq_lem_4, hD⟩ := ArtinGaloisNs3140.artin_galois_prop_of_card_lem_82 hH κ (k + κ + 11)
  obtain ⟨IsZmodLePred10, hQ⟩ := ArtinGaloisNs3140.artin_galois_prop_lem_1610 (L := L)
  obtain ⟨coreArithmeticDef_2748, combinatoricsGraphDef_90⟩ := ArtinGaloisNs3140.artin_galois_prop_lem_2050 (L := L)
  refine ⟨max (max mvpoly_poly_eq_lem_1628 cont_deriv_norm_eq_lem_4) (max IsZmodLePred10 coreArithmeticDef_2748), fun E hE => ?_⟩
  have h_step_hyp_12922 : E.ConvexMeasureSitesNs2 mvpoly_poly_eq_lem_1628 := ConvexMeasureSitesNs2.mono (le_trans (le_max_left mvpoly_poly_eq_lem_1628 cont_deriv_norm_eq_lem_4) (le_max_left _ _)) hE
  have h_le_hyp_2940 : E.ConvexMeasureSitesNs2 cont_deriv_norm_eq_lem_4 := ConvexMeasureSitesNs2.mono (le_trans (le_max_right mvpoly_poly_eq_lem_1628 cont_deriv_norm_eq_lem_4) (le_max_left _ _)) hE
  have h_le_hyp_1350 : E.ConvexMeasureSitesNs2 IsZmodLePred10 := ConvexMeasureSitesNs2.mono (le_trans (le_max_left IsZmodLePred10 coreArithmeticDef_2748) (le_max_right _ _)) hE
  have h_step_hyp_8266 : E.ConvexMeasureSitesNs2 coreArithmeticDef_2748 := ConvexMeasureSitesNs2.mono (le_trans (le_max_right IsZmodLePred10 coreArithmeticDef_2748) (le_max_right _ _)) hE
  intro ι _ _ m f f' q _ X hcard hm1 h_mem_hyp_2948 hmn hf hf' h_mem_hyp_672 h_le_hyp_5428 h_step_hyp_14174 h_step_hyp_59220 hX
  obtain ⟨F, hF, h_eq_hyp_8116⟩ := ArtinGaloisNs3140.matrix_exists_of_card_lem E m f hf
  obtain ⟨F', hF', h_step_hyp_37494⟩ := ArtinGaloisNs3140.matrix_exists_of_card_lem E m f' hf'
  have h_step_hyp_62178 : ArtinGaloisNs3140.MatrixLinearNs708 E m (E.matrix_linear_eq_lem_60 f) (E.matrix_linear_eq_lem_60 f') F F' :=
    ⟨hm1, h_mem_hyp_2948, hmn, h_le_hyp_5428, hF, hF', ArtinGaloisNs3140.artin_galois_prop_lem_1766 E (fun τ j hj => (h_eq_hyp_8116 τ j hj).symm)
      (fun τ j hj => (h_step_hyp_37494 τ j hj).symm) h_mem_hyp_672⟩
  obtain ⟨e, hs1, det_eq_lem_132, h_le_hyp_1842⟩ := hQ E h_le_hyp_1350 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') hm1 h_mem_hyp_2948 hmn (by exact_mod_cast h_le_hyp_5428)
  haveI : NeZero (E.P ^ e) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742))⟩
  have hA1 := combinatoricsGraphDef_90 E h_step_hyp_8266 m _ _ hm1 h_mem_hyp_2948 hmn (by exact_mod_cast h_le_hyp_5428) hs1
  have hA2 := combinatoricsGraphDef_90 E h_step_hyp_8266 m _ _ hm1 h_mem_hyp_2948 hmn (by exact_mod_cast h_le_hyp_5428) det_eq_lem_132
  have hp : E.artinGaloisDef_130 F F' (fun _ => (E.matrix_linear_eq_lem_60 f, E.matrix_linear_eq_lem_60 f')) q X =
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f') q X)) := by
    show tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred (F (E.matrix_linear_eq_lem_60 f))) q X))
      (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred (F' (E.matrix_linear_eq_lem_60 f'))) q X)) = _
    rw [ArtinGaloisNs3140.core_arithmetic_eq_lem_25524 E h_eq_hyp_8116, ArtinGaloisNs3140.core_arithmetic_eq_lem_25524 E h_step_hyp_37494]
  rw [← hp]
  have h_eq_hyp_1520 : ArtinGaloisNs3140.WittSubspaceNs360 E m (E.matrix_linear_eq_lem_60 f) (E.matrix_linear_eq_lem_60 f') (fun _ : ι => (E.matrix_linear_eq_lem_60 f, E.matrix_linear_eq_lem_60 f')) q :=
    ⟨fun _ => ⟨le_rfl, le_rfl⟩, h_step_hyp_59220, h_step_hyp_14174⟩
  have hPQ : ArtinGaloisNs3140.WittSubspaceNs360 E m (E.matrix_linear_eq_lem_60 f) (E.matrix_linear_eq_lem_60 f') (fun _ : ι => (E.matrix_linear_eq_lem_60 f, E.matrix_linear_eq_lem_60 f'))
      (fun _ => E.P ^ e) := ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => hs1, fun _ => hA1⟩
  obtain ⟨X', hX', h1⟩ := hD E h_le_hyp_2940 m _ _ F F' _ q (fun _ => E.P ^ e) X hcard h_step_hyp_62178 h_eq_hyp_1520 hPQ hX
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hu : 1 ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hw : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have h_step_hyp_1978 : (E.matrix_linear_eq_lem_60 f : ℝ) + E.matrix_linear_eq_lem_60 f' ≤ E.Z ^ 3 := by exact_mod_cast h_le_hyp_5428
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ E.matrix_linear_eq_lem_60 f := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ E.matrix_linear_eq_lem_60 f' := Nat.cast_nonneg _
  have hK : ((Fintype.card ι + E.matrix_linear_eq_lem_60 f' + 1 : ℕ) : ℝ) ≤ E.Z ^ (κ + 4) := by
    have huw : E.Z ^ κ * E.Z ^ 3 * 100 ≤ E.Z ^ (κ + 4) := by
      rw [pow_add, show E.Z ^ 4 = E.Z ^ 3 * E.Z by ring]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ E.Z ^ κ) (by linarith : (0:ℝ) ≤ E.Z ^ 3))
        (sub_nonneg.mpr IsConvexMeasureExistsPred82)]
    have h_eq_hyp_8490 : E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_right (by linarith) hw
    have h2' : E.Z ^ 3 ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_left (by linarith) hu
    have h_eq_hyp_9622 : 1 ≤ E.Z ^ κ * E.Z ^ 3 := one_le_mul_of_one_le_of_one_le hu hw
    push_cast
    linarith
  have h2 := hP E h_step_hyp_12922 m _ _ F F' (Fintype.card ι) (E.P ^ e) h_step_hyp_62178 ⟨e, rfl⟩ hs1 det_eq_lem_132 h_le_hyp_1842 hA1 hA2 hK X' rfl hX'
  have prop_fld_1244 : 0 ≤ (E.Z ^ (k + κ + 11))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have t1 : ((E.matrix_linear_eq_lem_60 f : ℝ) + 1) * ((E.matrix_linear_eq_lem_60 f' : ℝ) + 1) ^ 2 ≤ (2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2 := by
    gcongr <;> linarith
  have t2 : (Fintype.card ι : ℝ) * (((E.matrix_linear_eq_lem_60 f : ℝ) + 1) * ((E.matrix_linear_eq_lem_60 f' : ℝ) + 1) ^ 2) ≤
      E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) := mul_le_mul hcard t1 (by positivity) (by positivity)
  have matrix_linear_le_lem_2088 : 12 * ((Fintype.card ι : ℝ) * (((E.matrix_linear_eq_lem_60 f : ℝ) + 1) * ((E.matrix_linear_eq_lem_60 f' : ℝ) + 1) ^ 2)) + 1 ≤
      E.Z ^ (κ + 11) := by
    have core_arithmetic_eq_lem_2660 : E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) = 8 * E.Z ^ (κ + 9) := by ring
    have h_eq_hyp_3380 : E.Z ^ (κ + 11) = E.Z ^ (κ + 9) * E.Z ^ 2 := by ring
    have h_eq_hyp_32 : 1 ≤ E.Z ^ (κ + 9) := one_le_pow₀ (by linarith)
    have hZ2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    rw [h_eq_hyp_3380]
    nlinarith
  have hfin : E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ = (E.Z ^ k)⁻¹ := by
    have h_diff_hyp : E.Z ≠ 0 := by linarith
    rw [show k + κ + 11 = (κ + 11) + k by ring, pow_add E.Z (κ + 11) k, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_diff_hyp), one_mul]
  calc E.artinGaloisDef_130 F F' (fun _ => (E.matrix_linear_eq_lem_60 f, E.matrix_linear_eq_lem_60 f')) q X
      ≤ E.artinGaloisDef_130 F F' (fun _ => (E.matrix_linear_eq_lem_60 f, E.matrix_linear_eq_lem_60 f')) (fun _ => E.P ^ e) X' + (E.Z ^ (k + κ + 11))⁻¹ := h1
    _ ≤ 4 * (Fintype.card ι : ℝ) * ((E.matrix_linear_eq_lem_60 f : ℝ) + 1) * ((E.matrix_linear_eq_lem_60 f' : ℝ) + 1) ^ 2 *
          (3 * (E.Z ^ (k + κ + 11))⁻¹) + (E.Z ^ (k + κ + 11))⁻¹ := by linarith [h2]
    _ = (12 * ((Fintype.card ι : ℝ) * (((E.matrix_linear_eq_lem_60 f : ℝ) + 1) * ((E.matrix_linear_eq_lem_60 f' : ℝ) + 1) ^ 2)) + 1) *
          (E.Z ^ (k + κ + 11))⁻¹ := by ring
    _ ≤ E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ := mul_le_mul_of_nonneg_right matrix_linear_le_lem_2088 prop_fld_1244
    _ = (E.Z ^ k)⁻¹ := hfin

theorem matrix_card_le_lem_26 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : ArtinGaloisNs950 L) (a c : Option μ → ConvexMeasureNs884 L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)), G = 1 ∨ G = IsMatrixNePred2 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.IsArtinGaloisNeZeroPred16 f f' →
      ((E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.IsSubmoduleIffPred f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.IsSubmoduleIffPred f' τ j μ') →
      (∀ i, E.SchemesCurvesNs40 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (q i)) → (∀ i, E.SchemesCurvesNs40 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (q' i)) →
      E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 W →
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') (W i) ω ≠
        E.matrixDef_884 G (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') X i ω) ≤ E.sc.τ / 16) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤ (E.Z ^ k)⁻¹ :=
  ArtinGaloisNs3140.artin_galois_prop_of_card_lem_34 hH (matrix_linear_eq_zero_lem_1342 hH)

end ArtinDedekindLSeries.SchemesCurvesNs564

end

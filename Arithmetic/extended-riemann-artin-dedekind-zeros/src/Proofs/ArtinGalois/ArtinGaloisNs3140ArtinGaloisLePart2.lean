module

public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
public import Proofs.ArtinGalois.ArtinGaloisNs2950ArtinGalois1966
public import Proofs.ArtinGalois.ArtinGaloisNs3040CardLe1188
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_872 (E : SchemesCurvesNs564 L) (x y : E.w.W.M.F) : tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef x) (E.S.zmodZmodDef y) := by
  have h1 := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S x
  have h2 := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S y
  have h3 := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S x y
  have h4 : 0 ≤ dist (E.S.zmodZmodDef x) (E.S.zmodZmodDef y) := dist_nonneg
  have h5 : dist (E.S.zmodZmodDef x) (E.S.zmodZmodDef y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h4 h3 2
  show (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - dist x y ^ 2) / 2 ≤
    (norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef x) ^ 2 + norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef y) ^ 2 - dist (E.S.zmodZmodDef x) (E.S.zmodZmodDef y) ^ 2) / 2
  rw [h1, h2]
  linarith

theorem artin_galois_le_lem_2880 {X : Type*} [MetricSpace X] {x y : X} {b : ℝ} (hb : 0 ≤ b) (h : dist x y ^ 2 ≤ b ^ 2) :
    dist x y ≤ b :=
  (pow_le_pow_iff_left₀ dist_nonneg hb (by norm_num)).1 h

theorem artin_galois_le_lem_2610 {Z u eT : ℝ} (κ k : ℕ) (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hu : u = (Z ^ (k + κ + 3))⁻¹) (he : eT ≤ (Z ^ (k + 2))⁻¹) :
    eT + Z * (2 * u) + Z ^ (κ + 1) * (2 * u) + (Z ^ (κ + 1) + 2 * u) * (2 * u) ≤ (Z ^ k)⁻¹ := by
  have h_diff_hyp : 0 < Z := by linarith
  have val_fld_588 : 1 ≤ Z := by linarith
  set w := (Z ^ (k + 2))⁻¹ with hw
  have hsplit : Z ^ (k + κ + 3) = Z ^ (κ + 1) * Z ^ (k + 2) := by rw [← pow_add]; congr 1; omega
  have hP1 : 1 ≤ Z ^ (κ + 1) := one_le_pow₀ val_fld_588
  have hP0 : 0 < Z ^ (κ + 1) := by positivity
  have hw0 : 0 ≤ w := by positivity
  have h_val_hyp_196 : Z ^ (κ + 1) * u = w := by
    rw [hu, hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huw : u ≤ w := by
    have : u = (Z ^ (κ + 1))⁻¹ * w := by rw [← h_val_hyp_196, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
    rw [this]
    exact mul_le_of_le_one_left hw0 (inv_le_one_of_one_le₀ hP1)
  have h_step_hyp_21332 : Z * u ≤ w := by
    rw [← h_val_hyp_196]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ val_fld_588 (by omega)) hu0
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_588)
  have h_step_hyp_24928 : u * u ≤ w := by
    calc u * u ≤ w * 1 := mul_le_mul huw (huw.trans hw1) hu0 hw0
      _ = w := mul_one w
  have h_le_hyp_5788 : (Z ^ k)⁻¹ = Z ^ 2 * w := by
    rw [hw, pow_add, mul_inv, ← mul_assoc, mul_comm (Z ^ 2), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hZ2 : (11 : ℝ) ≤ Z ^ 2 := by nlinarith
  rw [h_le_hyp_5788]
  nlinarith [mul_le_mul_of_nonneg_right hZ2 hw0]

theorem card_le_lem_484 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : Option ι → ℕ × ℕ)
      (q : Option ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)),
      (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ → MatrixLinearNs708 E m r₁ r₂ F F' → WittSubspaceNs360 E m r₁ r₂ t q → E.IsArtinGaloisPropPred54 X →
      E.artinGaloisDef_130 F F' (fun z => t (some z)) (fun z => q (some z)) (fun z => X (some z)) ≤
        E.artinGaloisDef_130 F F' t q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs3040.card_le_lem_1188 (L := L) κ (2 * (k + κ + 3))
  obtain ⟨c₂, h₂⟩ := SchemesCurvesNs564.card_le_lem_878 (L := L) κ
  obtain ⟨c₃, h₃⟩ := SchemesCurvesNs564.artin_galois_le_lem_2974 (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + 4, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X hcard hS hP hX
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (by omega)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (by omega)
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (by omega)
  obtain ⟨hcR, hZT, -⟩ := hE
  obtain ⟨hm1, h_mem_hyp_2948, hmn, -, hF, hF', -⟩ := hS
  obtain ⟨ht, -, hadm⟩ := hP
  have hU : ∀ z, MatrixLinearNs1134 (X z) := ArtinGaloisNs2950.artin_galois_prop_lem_1966 hX
  have h_step_hyp_2302 : ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => hF.2.2 _ (ht z).1 τ j), hadm z⟩
  have h_step_hyp_28764 : ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F' (t z).2)) (q z) := fun z =>
    ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => hF'.2.2 _ (ht z).2 τ j), hadm z⟩
  have core_arithmetic_prop_of_prime_lem_8 : ∀ {a : ConvexMeasureNs884 L} {qq : ℕ}, E.ArtinGaloisNs1154 m a qq → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := by
    intro a qq h
    obtain ⟨h1, h2, -, h4, -⟩ := h
    exact ⟨h1, h2, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h4⟩
  have coreArithmeticDef_824 : ∀ {a : ConvexMeasureNs884 L} (z : Option ι), E.ArtinGaloisNs1154 m a (q z) → ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 a (q z) (X z)) := by
    intro a z h
    have ht' := core_arithmetic_prop_of_prime_lem_8 h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.coreArithmeticDef_824 (X z) ht' h5 (hU z)
  have fix : ∀ {a : ConvexMeasureNs884 L} (z : Option ι), E.ArtinGaloisNs1154 m a (q z) → ConvexMeasureConeNs2 (X z) (E.ℛ.matrix_linear_exists_lem_470 a (q z) (X z)) := by
    intro a z h
    have ht' := core_arithmetic_prop_of_prime_lem_8 h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.fix (X z) ht' h5 (hU z)
  have hsA : E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X =
      E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F (t none).1)) (q none) (X none) ⊞₂
        E.artinGaloisDef_332 (fun i => E.IsSubmoduleIffPred (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) :=
    ArtinGaloisNs2950.artin_galois_eq_lem_3760 hX (fun z => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F (t z).1)) (q z) (X z)) (fun z => coreArithmeticDef_824 z (h_step_hyp_2302 z))
      (fun z => fix z (h_step_hyp_2302 z))
  have hsB : E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X =
      E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F' (t none).2)) (q none) (X none) ⊞₂
        E.artinGaloisDef_332 (fun i => E.IsSubmoduleIffPred (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) :=
    ArtinGaloisNs2950.artin_galois_eq_lem_3760 hX (fun z => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F' (t z).2)) (q z) (X z)) (fun z => coreArithmeticDef_824 z (h_step_hyp_28764 z))
      (fun z => fix z (h_step_hyp_28764 z))
  have matrix_linear_le_lem_2040 := ArtinGaloisNs2950.artin_galois_eq_zero_lem_572 hX (fun z => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F (t z).1)) (q z) (X z)) (fun z => coreArithmeticDef_824 z (h_step_hyp_2302 z)) (fun z => coreArithmeticDef_824 z (h_step_hyp_2302 z))
    (fun z => fix z (h_step_hyp_2302 z)) (fun z => fix z (h_step_hyp_2302 z))
  have polynomial_rings_le_lem_1078 := ArtinGaloisNs2950.artin_galois_eq_zero_lem_572 hX (fun z => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F' (t z).2)) (q z) (X z)) (fun z => coreArithmeticDef_824 z (h_step_hyp_2302 z)) (fun z => coreArithmeticDef_824 z (h_step_hyp_28764 z))
    (fun z => fix z (h_step_hyp_2302 z)) (fun z => fix z (h_step_hyp_28764 z))
  have core_arithmetic_le_lem_1400 := ArtinGaloisNs2950.artin_galois_eq_zero_lem_572 hX (fun z => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F (t z).1)) (q z) (X z)) (fun z => coreArithmeticDef_824 z (h_step_hyp_28764 z)) (fun z => coreArithmeticDef_824 z (h_step_hyp_2302 z))
    (fun z => fix z (h_step_hyp_28764 z)) (fun z => fix z (h_step_hyp_2302 z))
  have core_arithmetic_le_lem_2942 := ArtinGaloisNs2950.artin_galois_eq_zero_lem_572 hX (fun z => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F' (t z).2)) (q z) (X z)) (fun z => coreArithmeticDef_824 z (h_step_hyp_28764 z)) (fun z => coreArithmeticDef_824 z (h_step_hyp_28764 z))
    (fun z => fix z (h_step_hyp_28764 z)) (fun z => fix z (h_step_hyp_28764 z))
  have h_step_hyp_61688 := h₁ E h_step_hyp_23638 m (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X hcard h_step_hyp_2302 hX
  have h_eq_hyp_5226 := h₁ E h_step_hyp_23638 m (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X hcard h_step_hyp_28764 hX
  have norm_le_lem := h₃ E h_eq_hyp_5152 m (q none) (E.IsSubmoduleIffPred (F (t none).1)) (X none) (h_step_hyp_2302 none) (hU none)
  have h_eq_hyp_5376 := h₂ E h_step_hyp_29610 m (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X hcard h_step_hyp_2302 hU
  have h_eq_hyp_3002 := h₂ E h_step_hyp_29610 m (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X hcard h_step_hyp_28764 hU
  have hab := ArtinGaloisNs36.artin_galois_le_lem_1428 E.ℛ (by omega : 1 ≤ E.matrixDef_284) (core_arithmetic_prop_of_prime_lem_8 (h_step_hyp_2302 none)) (core_arithmetic_prop_of_prime_lem_8 (h_step_hyp_28764 none)) (hadm none)
    (hadm none) (hU none) (hU none)
  rw [hsA] at h_eq_hyp_5376
  rw [hsB] at h_eq_hyp_3002
  unfold SchemesCurvesNs564.artinGaloisDef_130
  beta_reduce
  rw [hsA, hsB]
  set a := E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F (t none).1)) (q none) (X none) with ha
  set b := E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F' (t none).2)) (q none) (X none) with hb
  set Y := E.artinGaloisDef_332 (fun i => E.IsSubmoduleIffPred (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) with hY
  set V := E.artinGaloisDef_332 (fun i => E.IsSubmoduleIffPred (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) with hV
  have h_step_hyp_54288 : tensorLiouvilleDef_126 a Y = 0 := matrix_linear_le_lem_2040
  have h_step_hyp_50696 : tensorLiouvilleDef_126 a V = 0 := polynomial_rings_le_lem_1078
  have h_step_hyp_45598 : tensorLiouvilleDef_126 b Y = 0 := core_arithmetic_le_lem_1400
  have h_step_hyp_46 : tensorLiouvilleDef_126 b V = 0 := core_arithmetic_le_lem_2942
  set u := (E.Z ^ (k + κ + 3))⁻¹ with hu
  have IsConvexMeasureExistsPred82 : 100 ≤ E.Z := E.prop_fld_1142
  have hu0 : 0 ≤ u := by positivity
  have hu2 : (E.Z ^ (2 * (k + κ + 3)))⁻¹ = u ^ 2 := by rw [hu, pow_mul', inv_pow]
  have h_step_hyp_11444 : tensorLiouvilleDef_126 (E.S.zmodZmodDef a) (E.S.zmodZmodDef Y) ≤ u ^ 2 := hu2 ▸ h_step_hyp_61688
  have h_sum_mem_hyp_92 : tensorLiouvilleDef_126 (E.S.zmodZmodDef b) (E.S.zmodZmodDef V) ≤ u ^ 2 := hu2 ▸ h_eq_hyp_5226
  have dA : dist (E.S.zmodZmodDef (a ⊞₂ Y)) (E.S.zmodZmodDef a ⊞₂ E.S.zmodZmodDef Y) ≤ 2 * u := by
    apply artin_galois_le_lem_2880 (by positivity)
    have := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_826 E.S a Y
    rw [h_step_hyp_54288] at this
    nlinarith
  have h_le_hyp_2858 : dist (E.S.zmodZmodDef (b ⊞₂ V)) (E.S.zmodZmodDef b ⊞₂ E.S.zmodZmodDef V) ≤ 2 * u := by
    apply artin_galois_le_lem_2880 (by positivity)
    have := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_826 E.S b V
    rw [h_step_hyp_46] at this
    nlinarith
  have hab' : -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 a b := hab
  have h_norm_hyp_4 : norm_integral_eq_of_measurable_lem a ^ 2 ≤ E.Z ^ 2 := norm_le_lem
  have h_step_hyp_63232 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef a) ≤ E.Z := by
    rw [ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S a]
    exact (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 h_norm_hyp_4
  have h_step_hyp_57868 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (a ⊞₂ Y)) ≤ E.Z ^ (κ + 1) := by rw [ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]; exact h_eq_hyp_5376
  have h_step_hyp_54240 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (b ⊞₂ V)) ≤ E.Z ^ (κ + 1) := by rw [ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]; exact h_eq_hyp_3002
  set submoduleDef_132 := E.S.zmodZmodDef a with h_le_hyp_3174
  set IsCoreArithmeticEqPred2272 := E.S.zmodZmodDef b with core_arithmetic_eq_lem_22782
  set cardDef_120 := E.S.zmodZmodDef Y with h_step_hyp_31158
  set h_step_hyp_58512 := E.S.zmodZmodDef V with h_step_hyp_27662
  set CoreArithmeticNs1730 := E.S.zmodZmodDef (a ⊞₂ Y) with hRA
  set IsMatrixExistsPred128 := E.S.zmodZmodDef (b ⊞₂ V) with h_le_hyp_8554
  have h_step_hyp_7340 : norm_integral_eq_of_measurable_lem (submoduleDef_132 ⊞₂ cardDef_120) ≤ E.Z ^ (κ + 1) + 2 * u := by
    have h1 : dist (submoduleDef_132 ⊞₂ cardDef_120) 0 ≤ dist (submoduleDef_132 ⊞₂ cardDef_120) CoreArithmeticNs1730 + dist CoreArithmeticNs1730 0 := dist_triangle _ _ _
    have h2 : dist (submoduleDef_132 ⊞₂ cardDef_120) CoreArithmeticNs1730 ≤ 2 * u := by rw [dist_comm]; exact dA
    have h3 : dist CoreArithmeticNs1730 0 ≤ E.Z ^ (κ + 1) := h_step_hyp_57868
    show dist (submoduleDef_132 ⊞₂ cardDef_120) 0 ≤ _
    linarith
  have core_arithmetic_le_lem_4728 : tensorLiouvilleDef_126 submoduleDef_132 (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512) + tensorLiouvilleDef_126 cardDef_120 (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512) ≤ tensorLiouvilleDef_126 (submoduleDef_132 ⊞₂ cardDef_120) (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512) := by
    have := CoreArithmeticNs3666.convex_measure_le_lem_3684 (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512) submoduleDef_132 cardDef_120
    rwa [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512) submoduleDef_132, CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512) cardDef_120, CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512)] at this
  have core_arithmetic_le_lem_2850 := CoreArithmeticNs3666.convex_measure_le_lem_3684 cardDef_120 IsCoreArithmeticEqPred2272 h_step_hyp_58512
  have core_arithmetic_le_lem_3670 : 0 ≤ tensorLiouvilleDef_126 cardDef_120 IsCoreArithmeticEqPred2272 := by
    have := artin_galois_le_lem_872 E Y b
    rwa [CoreArithmeticNs3666.convex_measure_eq_lem_500 Y b, h_step_hyp_45598] at this
  have core_arithmetic_le_lem_3792 := CoreArithmeticNs3666.convex_measure_le_lem_66 submoduleDef_132 IsMatrixExistsPred128 (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512)
  have core_arithmetic_le_lem_5312 : tensorLiouvilleDef_126 a b ≤ tensorLiouvilleDef_126 submoduleDef_132 IsMatrixExistsPred128 := by
    have h1 := artin_galois_le_lem_872 E a (b ⊞₂ V)
    have h2 := CoreArithmeticNs3666.convex_measure_le_lem_3684 a b V
    rw [h_step_hyp_50696] at h2
    linarith
  have core_arithmetic_le_lem_5848 := CoreArithmeticNs3666.convex_measure_le_lem_66 IsMatrixExistsPred128 (submoduleDef_132 ⊞₂ cardDef_120) CoreArithmeticNs1730
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 IsMatrixExistsPred128 (submoduleDef_132 ⊞₂ cardDef_120), CoreArithmeticNs3666.convex_measure_eq_lem_500 IsMatrixExistsPred128 CoreArithmeticNs1730] at core_arithmetic_le_lem_5848
  have core_arithmetic_le_lem_5370 := CoreArithmeticNs3666.convex_measure_le_lem_66 (submoduleDef_132 ⊞₂ cardDef_120) (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512) IsMatrixExistsPred128
  have e1 : norm_integral_eq_of_measurable_lem submoduleDef_132 * dist IsMatrixExistsPred128 (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512) ≤ E.Z * (2 * u) :=
    mul_le_mul h_step_hyp_63232 h_le_hyp_2858 dist_nonneg (by linarith)
  have e2 : norm_integral_eq_of_measurable_lem IsMatrixExistsPred128 * dist (submoduleDef_132 ⊞₂ cardDef_120) CoreArithmeticNs1730 ≤ E.Z ^ (κ + 1) * (2 * u) :=
    mul_le_mul h_step_hyp_54240 (by rw [dist_comm]; exact dA) dist_nonneg (by positivity)
  have matrix_linear_eq_lem_9940 : norm_integral_eq_of_measurable_lem (submoduleDef_132 ⊞₂ cardDef_120) * dist (IsCoreArithmeticEqPred2272 ⊞₂ h_step_hyp_58512) IsMatrixExistsPred128 ≤ (E.Z ^ (κ + 1) + 2 * u) * (2 * u) :=
    mul_le_mul h_step_hyp_7340 (by rw [dist_comm]; exact h_le_hyp_2858) dist_nonneg (by positivity)
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.exp_eventually_lem_18
    have val_fld_5822 : 1 ≤ E.sc.T := by linarith [E.sc.artin_galois_le_lem_1846]
    have val_fld_2864 : 0 < E.sc.T := by linarith
    have h_le_hyp_10282 : E.Z ≤ E.sc.T :=
      (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + c₃ + k + 4 ≠ 0)).trans hZT
    have deriv_coeff_nat_deg_le_lem_6 : E.sc.T ^ (k + 2) * E.sc.T ^ 2 ≤ E.sc.T ^ E.matrixDef_284 := by
      rw [← pow_add]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ (E.sc.T ^ (k + 2) * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6) (by positivity)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h_le_hyp_10282 _)
  have hB := artin_galois_le_lem_2610 κ k IsConvexMeasureExistsPred82 hu h_ideal_eq_hyp_18
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140

end

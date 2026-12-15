module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs3136ArtinGaloisNs976

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs2400

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748 ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1894 {h : Ext L} {I : Finset CombinatoricsGraphNs16} {x : h.W.M.F} (c : ℝ≥0) (hx : ConvexMeasureConeNs26 I x) :
    ConvexMeasureConeNs26 I (c • x) := by
  intro g I' hg hd
  have e : h.W.matrix_linear_eq_lem_120 g x = x := hx g I' hg hd
  show h.W.matrix_linear_eq_lem_120 g (c • x) = c • x
  rw [h.W.convex_measure_eq_lem_4068, e]

theorem artin_galois_prop_lem_2510 {h : Ext L} {I : Finset CombinatoricsGraphNs16} {x x' : h.W.M.F} (hx : ConvexMeasureConeNs26 I x)
    (hx' : ConvexMeasureConeNs26 I x') : ConvexMeasureConeNs26 I (x ⊞₂ x') := by
  intro g I' hg hd
  have e : h.W.matrix_linear_eq_lem_120 g x = x := hx g I' hg hd
  have e' : h.W.matrix_linear_eq_lem_120 g x' = x' := hx' g I' hg hd
  show h.W.matrix_linear_eq_lem_120 g (x ⊞₂ x') = x ⊞₂ x'
  rw [h.W.convex_measure_eq_lem_4974, e, e']

theorem artin_galois_eq_lem_9886 {h : Ext L} (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x x' : h.W.M.F) : dist (g • x) (g • x') = dist x x' :=
  (h.W.convex_measure_eq_lem_2734 g).dist_eq x x'

theorem artin_galois_eq_lem_10362 {h : Ext L} (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : h.W.M.F) : norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := by
  show dist (h.W.matrix_linear_eq_lem_120 g x) 0 = dist x 0
  calc dist (h.W.matrix_linear_eq_lem_120 g x) 0 = dist (h.W.matrix_linear_eq_lem_120 g x) (h.W.matrix_linear_eq_lem_120 g 0) := by rw [h.W.convex_measure_eq_zero_lem_490]
    _ = dist x 0 := (h.W.convex_measure_eq_lem_2734 g).dist_eq x 0

theorem artin_galois_eq_lem_3952 {h : Ext L} (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : h.W.M.F) : (g • x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := h.W.convex_measure_eq_lem_6816 g x

theorem artin_galois_eq_lem_764 {h : Ext L} (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  show h.W.matrix_linear_eq_lem_120 g (c • (a ⊞₂ b)) = c • (h.W.matrix_linear_eq_lem_120 g a ⊞₂ h.W.matrix_linear_eq_lem_120 g b)
  rw [h.W.convex_measure_eq_lem_4068, h.W.convex_measure_eq_lem_4974]

theorem artin_galois_exists_lem_774 {h : Ext L} (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) :=
  h.W.convex_measure_eq_lem_4068 g c a

theorem artin_galois_mem_lem_724 {h : Ext L} (l : List h.W.M.F) (H : ∀ x ∈ l, ∃ I : Finset CombinatoricsGraphNs16, ConvexMeasureConeNs26 I x) :
    ∃ J₀ : Finset CombinatoricsGraphNs16, ∀ x ∈ l, ConvexMeasureConeNs26 J₀ x := by
  induction l with
  | nil => exact ⟨∅, fun x hx => by simp at hx⟩
  | cons a l ih =>
    obtain ⟨Ia, ha⟩ := H a (by simp)
    obtain ⟨J₀, matrix_eq_zero_lem_168⟩ := ih fun x hx => H x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono Finset.subset_union_left
    · exact (matrix_eq_zero_lem_168 x hx).mono Finset.subset_union_right

theorem artin_galois_eq_lem_8996 {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} (s : MatrixLinearStateNs h p) (σ : SchemesCurvesNs400 CombinatoricsGraphNs16)
    (hσ : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ s.IsConvexMeasureExistsPred2 = s.IsConvexMeasureExistsPred2) (Y X : h.W.M.F) :
    (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 s.IsConvexMeasureExistsPred2 (σ • Y) ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R s.IsConvexMeasureExistsPred2 (σ • X)) =
      (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 s.IsConvexMeasureExistsPred2 Y ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R s.IsConvexMeasureExistsPred2 X) := by
  have h_mem_hyp_3566 : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) s.IsConvexMeasureExistsPred2 X) = convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) s.IsConvexMeasureExistsPred2 (h.W.matrix_linear_eq_lem_120 σ X) := by
    rw [core_arithmetic_eq_lem_19570 (h.core_arithmetic_eq_lem_17920 p) (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p) (⟨h.W.act, h.W.prop_fld_1460⟩ : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) h.W.M)
      (h.convex_measure_prop_lem_1384 p) σ s.IsConvexMeasureExistsPred2 X, hσ] <;> rfl
  have e1 := ArtinGaloisNs3136.core_arithmetic_eq_lem_3396 h p σ Y (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) s.IsConvexMeasureExistsPred2 X)
  have e2 := ArtinGaloisNs3136.core_arithmetic_eq_lem_3396 h p σ Y s.IsConvexMeasureExistsPred2
  rw [h_mem_hyp_3566] at e1
  rw [hσ] at e2
  show (h.norm_iff_lem p).b (h.W.matrix_linear_eq_lem_120 σ Y) (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) s.IsConvexMeasureExistsPred2 (h.W.matrix_linear_eq_lem_120 σ X)) - (h.norm_iff_lem p).b (h.W.matrix_linear_eq_lem_120 σ Y) s.IsConvexMeasureExistsPred2 =
    (h.norm_iff_lem p).b Y (convex_measure_eq_lem_4730 (h.core_arithmetic_eq_lem_17920 p) s.IsConvexMeasureExistsPred2 X) - (h.norm_iff_lem p).b Y s.IsConvexMeasureExistsPred2
  rw [e1, e2]

theorem artin_galois_eq_lem_5160 {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {ι : Type} {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0}
    {ρ o : ℝ} (U : ConvexMeasureNs30 h p ℓ A ρ o) {y u : h.W.M.F} (h_step_hyp_306 : (y, u) ∈ AbsVariant h.toExt ℓ o)
    {z w : h.W.M.F} (hz : ConvexMeasurePermNs h.toExt ρ z) (hw : ConvexMeasurePermNs h.toExt ρ w)
    (hap : CoreArithmeticNs1634 h.toExt {u} {z, w}) :
    ∃ (i : ι) (u₁ z₁ w₁ : h.W.M.F) (J : Finset CombinatoricsGraphNs16), CoreArithmeticNs2236 J ∧ ConvexMeasureConeNs26 J z₁ ∧ ConvexMeasureConeNs26 J w₁ ∧
      IsCardLePred12 u₁ ∧ IsCardLePred12 z₁ ∧ IsCardLePred12 w₁ ∧ norm_integral_eq_of_measurable_lem z₁ ≤ ρ ∧ norm_integral_eq_of_measurable_lem w₁ ≤ ρ ∧
      dist u₁ ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2) ≤ U.θ ∧ norm_integral_eq_of_measurable_lem ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2) ≤ ρ ∧
      U.s.prodDef_4.b z (U.s.prodDef_4.nu_2 (A • (u ⊞₂ w))) - U.s.prodDef_4.b z (U.s.prodDef_4.nu_2 (A • w)) =
        (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 U.s.IsConvexMeasureExistsPred2 z₁ ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 (A • (u₁ ⊞₂ w₁))) -
          (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 U.s.IsConvexMeasureExistsPred2 z₁ ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 (A • w₁)) := by
  obtain ⟨-, hu0, i, g, -, hdu⟩ := h_step_hyp_306
  have h_ne_zero_hyp_1544 : u.integrable_integral_eq_of_tendsto_lem = 0 := hu0
  have h_step_hyp_27074 : dist u (g • (ℓ i).2) ≤ o := hdu
  obtain ⟨k, I, J, h_lt_hyp_1466, -, h_step_hyp_62032, h_zmod_hyp_30⟩ := disjoint_exists_lem_62 h.toExt hap g⁻¹ U.I₀
  have hku := h_step_hyp_62032 u (Set.mem_singleton u)
  have h_step_hyp_56120 : ConvexMeasureConeNs26 J (k • z) := h_zmod_hyp_30 z (by simp)
  have h_le_hyp_5788 : ConvexMeasureConeNs26 J (k • w) := h_zmod_hyp_30 w (by simp)
  obtain ⟨g1, hg1⟩ := (injDef_80 h.toExt).spec (I ∪ J ∪ U.I₀)
  have h_step_hyp_15034 : I ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have h_sum_hyp_170 : J ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have s0 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right
  have h_mem_hyp_892 : (injDef_80 h.toExt).φ (k • u) = g1 • (k • u) := hg1 _ (hku.2.mono h_step_hyp_15034)
  have h_step_hyp_53272 : (injDef_80 h.toExt).φ (k • z) = g1 • (k • z) := hg1 _ (h_step_hyp_56120.mono h_sum_hyp_170)
  have hφw : (injDef_80 h.toExt).φ (k • w) = g1 • (k • w) := hg1 _ (h_le_hyp_5788.mono h_sum_hyp_170)
  have h_step_hyp_58354 : (injDef_80 h.toExt).φ (U.val_fld_2370 i).2 = g1 • (U.val_fld_2370 i).2 := hg1 _ ((U.abs_eq_zero_fld i).2.mono s0)
  have hφ1 : (injDef_80 h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((injDef_80 h.toExt).φ (k • u) ⊞₂ (injDef_80 h.toExt).φ (k • w)) := by
    rw [hg1 _ (artin_galois_prop_lem_1894 A (artin_galois_prop_lem_2510 (hku.2.mono h_step_hyp_15034) (h_le_hyp_5788.mono h_sum_hyp_170))), h_mem_hyp_892, hφw, artin_galois_eq_lem_764]
  have hφ2 : (injDef_80 h.toExt).φ (A • (k • w)) = A • (injDef_80 h.toExt).φ (k • w) := by
    rw [hg1 _ (artin_galois_prop_lem_1894 A (h_le_hyp_5788.mono h_sum_hyp_170)), hφw, artin_galois_exists_lem_774]
  obtain ⟨J₀, hJ₀⟩ := artin_galois_mem_lem_724 U.s.IsSchemesCurvesNeZeroPred10 fun x hx => (U.s.log_eventually_lem_8 x hx).imp fun _ hI => hI.2
  obtain ⟨σ, h_step_hyp_19732, h_step_hyp_42960, val_fld_1388, h_norm_le_hyp_172, -, h_le_hyp_6006⟩ := artin_galois_prop_of_disjoint_lem_10 U.s J₀ hJ₀ h_lt_hyp_1466.symm
  have hσ := artin_galois_eq_lem_8996 U.s σ h_step_hyp_19732
  have hk : ∀ x, U.s.prodDef_4.b z (U.s.prodDef_4.nu_2 x) = U.s.prodDef_4.b (k • z) (U.s.prodDef_4.nu_2 (k • x)) := by
    intro x
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_2948, ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_3396]
  have hB : ∀ x, U.s.prodDef_4.b (k • z) (U.s.prodDef_4.nu_2 x) =
      (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ (k • z))
        ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ x)) := by
    intro x
    rw [MatrixLinearStateNs.artin_galois_eq_lem_8352 U.s (k • z) (m := U.s.prodDef_4.nu_2 x) (U.s.prodDef_4.norm_iff_lem.abs_eq_zero_lem_218 x x).2.1,
      MatrixLinearStateNs.artin_galois_eq_lem_2824] <;> rfl
  refine ⟨i, σ • (injDef_80 h.toExt).φ (k • u), σ • (injDef_80 h.toExt).φ (k • z),
    σ • (injDef_80 h.toExt).φ (k • w), val_fld_1388, h_norm_le_hyp_172, h_le_hyp_6006 _ h_step_hyp_56120, h_le_hyp_6006 _ h_le_hyp_5788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (σ • (injDef_80 h.toExt).φ (k • u)).integrable_integral_eq_of_tendsto_lem = 0
    rw [h_mem_hyp_892, artin_galois_eq_lem_3952, artin_galois_eq_lem_3952, artin_galois_eq_lem_3952]
    exact h_ne_zero_hyp_1544
  · show (σ • (injDef_80 h.toExt).φ (k • z)).integrable_integral_eq_of_tendsto_lem = 0
    rw [h_step_hyp_53272, artin_galois_eq_lem_3952, artin_galois_eq_lem_3952, artin_galois_eq_lem_3952]
    exact hz.1
  · show (σ • (injDef_80 h.toExt).φ (k • w)).integrable_integral_eq_of_tendsto_lem = 0
    rw [hφw, artin_galois_eq_lem_3952, artin_galois_eq_lem_3952, artin_galois_eq_lem_3952]
    exact hw.1
  · rw [h_step_hyp_53272, artin_galois_eq_lem_10362, artin_galois_eq_lem_10362, artin_galois_eq_lem_10362]
    exact hz.2
  · rw [hφw, artin_galois_eq_lem_10362, artin_galois_eq_lem_10362, artin_galois_eq_lem_10362]
    exact hw.2
  · rw [← h_step_hyp_42960 _ (U.abs_eq_zero_fld i).2, artin_galois_eq_lem_9886, h_mem_hyp_892, h_step_hyp_58354, artin_galois_eq_lem_9886, hku.1]
    have e : dist (g⁻¹ • u) (U.val_fld_2370 i).2 = dist u (g • (U.val_fld_2370 i).2) := by
      rw [← artin_galois_eq_lem_9886 g, smul_inv_smul]
    rw [e]
    have t := dist_triangle u (g • (ℓ i).2) (g • (U.val_fld_2370 i).2)
    rw [artin_galois_eq_lem_9886] at t
    have polynomial_rings_not_lem_24 := (U.sum_ne_zero_of_abs_lem i).2
    rw [dist_comm] at polynomial_rings_not_lem_24
    linarith
  · rw [h_step_hyp_58354, artin_galois_eq_lem_10362]
    exact (U.norm_le i).2
  · calc U.s.prodDef_4.b z (U.s.prodDef_4.nu_2 (A • (u ⊞₂ w))) - U.s.prodDef_4.b z (U.s.prodDef_4.nu_2 (A • w))
        = U.s.prodDef_4.b (k • z) (U.s.prodDef_4.nu_2 (A • (k • u ⊞₂ k • w))) -
            U.s.prodDef_4.b (k • z) (U.s.prodDef_4.nu_2 (A • (k • w))) := by
          rw [hk (A • (u ⊞₂ w)), hk (A • w), artin_galois_eq_lem_764 k A u w, artin_galois_exists_lem_774 k A w]
      _ = (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ (k • z))
            ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ (A • (k • u ⊞₂ k • w)))) -
          (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ (k • z))
            ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ (A • (k • w)))) := by
          rw [hB, hB]
      _ = (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ (k • z))
            ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2
              (A • ((injDef_80 h.toExt).φ (k • u) ⊞₂ (injDef_80 h.toExt).φ (k • w)))) -
          (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 U.s.IsConvexMeasureExistsPred2 ((injDef_80 h.toExt).φ (k • z))
            ((TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).R U.s.IsConvexMeasureExistsPred2 (A • (injDef_80 h.toExt).φ (k • w))) := by
          rw [hφ1, hφ2]
      _ = _ := by
          rw [← artin_galois_eq_lem_764 σ A, ← artin_galois_exists_lem_774 σ A, hσ, hσ]

end ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs2400

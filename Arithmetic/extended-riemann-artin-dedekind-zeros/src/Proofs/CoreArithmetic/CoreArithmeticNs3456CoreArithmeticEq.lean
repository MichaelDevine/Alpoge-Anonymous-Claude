module
public import Proofs.CoreArithmetic.CoreArithmeticNs3456CoreArithmeticMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
import Proofs.CoreArithmetic.ConvexMeasureNs998CoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3456

open PlacedTensorLiouville ArtinDedekindLSeries.ArtinGaloisNs748 ArtinDedekindLSeries.ArtinGaloisNs748.Closed2

variable {T : Closed2} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem core_arithmetic_eq_lem_5580 (h : CoreArithmeticValuesNs T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.Bounded2 Λ E) {S : T.Sub ι}
    (hS : T.ConvexMeasureNs26 S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.core_arithmetic_prop_lem_1400 Λ h).convexMeasureDef_562 (Λ.pow ι ⊓ T.tensorPower (-E) S) n = T.convexMeasureDef_562 S n - T.convexMeasureDef_562 S Λ := by
  set X := Λ.pow ι ⊓ T.tensorPower (-E) S
  have hSC : S ∈ T.C ι := hS.1
  have hXC : X ∈ T.C ι :=
    (T.C ι).inf_mem (PlacedTensorLiouville.Closed2.witt_subspace_mem_of_witt_lem (T.prop_fld_1106 Unit h.1)) (T.submodule_lt_lem_10 (-E) S hSC)
  have h_log_le_hyp_1170 : X ≤ T.tensorPower (-E) S := inf_le_right
  have h_le_hyp_11740 : T.tensorPower E S ≤ X := by
    refine le_inf ?_ (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith) hSC)
    calc T.tensorPower E S = S ⊓ T.tensorPower E (T.o.pow ι) := (hS.2.2 E hE).symm
      _ ≤ T.tensorPower E (T.o.pow ι) := inf_le_right
      _ = (T.tensorPower E T.o).pow ι := PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7308 E (T.prop_fld_1106 Unit ConvexMeasureNs998.core_arithmetic_le_lem_4830)
      _ ≤ Λ.pow ι := PlacedTensorLiouville.CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hb.1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ φ : ℝ, T.tensorPower (-(φ + -E)) S ≤ T.tensorPower (-φ) X := fun φ => by
    have := (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 (-φ) (T.submodule_lt_lem_10 E S hSC) hXC).2 h_le_hyp_11740
    rwa [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hSC, show -φ + E = -(φ + -E) by ring] at this
  have mvpoly_poly_ideal_exists_lem_42 : ∀ φ : ℝ, T.tensorPower (-φ) X ≤ T.tensorPower (-(φ + E)) S := fun φ => by
    have := (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 (-φ) hXC (T.submodule_lt_lem_10 (-E) S hSC)).2 h_log_le_hyp_1170
    rwa [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hSC, show -φ + -E = -(φ + E) by ring] at this
  have h_step_hyp_14142 : ∀ ψ : ℝ, T.rel (n.pow ι ⊓ T.tensorPower (-ψ) S) S ≠ ∞ := fun ψ =>
    ConvexMeasureNs998.core_arithmetic_ne_lem_144 hS inf_le_right
  have h_step_hyp_60266 : ∀ ψ : ℝ, T.rel S (n.pow ι ⊓ T.tensorPower (-ψ) S) ≠ ∞ := fun ψ =>
    ConvexMeasureNs998.core_arithmetic_ne_lem_224 hS hn (-ψ)
  have h_ne_hyp_256 : T.rel X S ≠ ∞ := ConvexMeasureNs998.core_arithmetic_ne_lem_144 hS h_log_le_hyp_1170
  have h_ne_hyp_152 : T.rel S X ≠ ∞ := ConvexMeasureNs998.core_arithmetic_ne_lem_224 hS h.1 (-E)
  have key : ∀ ψ : ℝ, T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-ψ) S) X =
      T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-ψ) S) S + T.IsArtinGaloisLtPred2 S X := fun ψ =>
    PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7180 (h_step_hyp_14142 ψ) (h_step_hyp_60266 ψ) h_ne_hyp_152 h_ne_hyp_256
  have lo : ∀ φ : ℝ, T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-(φ + -E)) S) X ≤ T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) X) X :=
    fun φ => ConvexMeasureNs998.core_arithmetic_ne_lem_190 (inf_le_inf_left _ (polynomial_rings_le_of_mvpoly_poly_lem_152 φ))
      (ConvexMeasureNs998.core_arithmetic_ne_lem_6 h_ne_hyp_256 (h_step_hyp_60266 _))
      (ne_top_of_le_ne_top (ConvexMeasureNs998.core_arithmetic_ne_lem_6 (h_step_hyp_14142 (φ + E)) h_ne_hyp_152)
        (MatrixLinearNs938.convex_measure_le_lem_2076 _ (inf_le_inf_left _ (mvpoly_poly_ideal_exists_lem_42 φ)) X))
  have hi : ∀ φ : ℝ, T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) X) X ≤ T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-(φ + E)) S) X :=
    fun φ => ConvexMeasureNs998.core_arithmetic_ne_lem_190 (inf_le_inf_left _ (mvpoly_poly_ideal_exists_lem_42 φ))
      (ne_top_of_le_ne_top (ConvexMeasureNs998.core_arithmetic_ne_lem_6 h_ne_hyp_256 (h_step_hyp_60266 (φ + -E)))
        (MatrixLinearNs938.convex_measure_le_lem_3936 _ X (inf_le_inf_left _ (polynomial_rings_le_of_mvpoly_poly_lem_152 φ))))
      (ConvexMeasureNs998.core_arithmetic_ne_lem_6 (h_step_hyp_14142 _) h_ne_hyp_152)
  have hΛ : T.convexMeasureDef_562 S Λ = T.IsArtinGaloisLtPred2 X S := PlacedTensorLiouville.Closed2.convex_measure_eq_lem_3988 hS h.1 hb.2
  have h_dvd_hyp_166 : T.IsArtinGaloisLtPred2 S X = -T.IsArtinGaloisLtPred2 X S := by
    rw [PlacedTensorLiouville.Closed2.IsArtinGaloisLtPred2, PlacedTensorLiouville.Closed2.IsArtinGaloisLtPred2]; ring
  have tb := PlacedTensorLiouville.Closed2.tendsto_eq_lem_90 hS hn
  have shift : ∀ c : ℝ, Tendsto (fun φ : ℝ => T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-(φ + c)) S) X) atTop
      (𝓝 (T.convexMeasureDef_562 S n - T.convexMeasureDef_562 S Λ)) := fun c => by
    have h1 : Tendsto (fun φ : ℝ => φ + c) atTop atTop := tendsto_atTop_add_const_right _ c tendsto_id
    have h2 := (tb.comp h1).add_const (T.IsArtinGaloisLtPred2 S X)
    rw [h_dvd_hyp_166, ← hΛ, ← sub_eq_add_neg] at h2
    refine h2.congr fun φ => ?_
    simp only [Function.comp_apply]
    rw [key (φ + c), h_dvd_hyp_166, hΛ]
  have tX := tendsto_of_tendsto_of_tendsto_of_le_of_le (shift (-E)) (shift E) lo hi
  have submoduleDef_244 := PlacedTensorLiouville.Closed2.tendsto_eq_lem_90 (T := T.core_arithmetic_prop_lem_1400 Λ h) (core_arithmetic_eq_lem_7930 h hE hb hS).1 hn
  exact tendsto_nhds_unique submoduleDef_244 tX

end ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3456

module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.SchemesCurvesNs564SumLt90

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1362

theorem matrix_det_le_lem_36 : ∀ E : SchemesCurvesNs564 L,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 : ι → ℕ) [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)]
      [∀ i, NeZero (h_step_hyp_62858 i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i))
      (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
      (r : ℝ) ≤ E.Z ^ 3 → G.det = 1 → (∀ i, E.P ^ r ∣ h_step_hyp_62858 i) →
      MatrixLinearNs1134 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω i => ArtinGaloisNs2074.matrixDef_102 E G r D H i ω) (fun ω i => ArtinGaloisNs2074.computable_eq_lem_108 (X i) (D i) ω)) := by
  intro E ι _ _ r G mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 _ _ X D H h_le_hyp_5428 hG hD h
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hr : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
    have h' : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := h_le_hyp_5428.trans ((pow_le_pow_right₀ val_fld_588 (by norm_num)).trans (Nat.le_ceil _))
    exact_mod_cast h'
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    (ArtinGaloisNs2074.ArtinGaloisNs154.IsZmodPropPred6 (D := E.w.D) (mvpoly_poly_tot_deg_eq_lem_10 := mvpoly_poly_tot_deg_eq_lem_10) (h_step_hyp_62858 := h_step_hyp_62858) (Y := ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)))
  let Φ := (AddMonoidHom.id (∀ l, convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 l))).prodMap
    ((ArtinGaloisNs2074.ArtinGaloisNs154.zmodDef_186 E G r hD).prodMap (AddMonoidHom.id (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))))
  have hΦ : Function.Surjective Φ := by
    simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
    exact Function.surjective_id.prodMap
      ((ArtinGaloisNs2074.ArtinGaloisNs154.surj_prop_lem_10 E G r hD hG).prodMap Function.surjective_id)
  have h2 := h1.comp (convex_measure_prop_of_surj_lem_8 Φ hΦ)
  have h3 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h2
    (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (ArtinGaloisNs2074.ArtinGaloisNs154.bij_prop_lem_60 E ι hr)))
  have h4 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h3 (Equiv.prodComm _ _)
  convert h4 using 1
  funext o
  refine Prod.ext ?_ rfl
  funext i j
  simp only [ArtinGaloisNs2074.matrixDef_102, ArtinGaloisNs2074.ArtinGaloisNs154.artin_galois_eq_of_matrix_lem_68 E G r hD]
  rfl

end ArtinGaloisNs1362

end ArtinDedekindLSeries.SchemesCurvesNs564

end

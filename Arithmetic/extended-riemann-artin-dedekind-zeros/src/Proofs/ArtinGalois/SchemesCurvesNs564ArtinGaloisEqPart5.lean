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

namespace ArtinGaloisNs2074

theorem artin_galois_eq_of_matrix_lem_102 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 : ι → ℕ}
    [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i))
    (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ mvpoly_poly_tot_deg_eq_lem_10 i)
    (hD : ∀ i, E.P ^ r ∣ h_step_hyp_62858 i) (i : ι) :
    E.tensor_liouville_le_lem_2 r (matrixDef_486 E G (matrixDef_102 E G r D H) (fun l => computable_eq_lem_108 (X l) (D l)) i) = E.matrixDef_884 G r X i :=
  ArtinGaloisNs154.artin_galois_eq_of_matrix_lem_16 E G r X D H hr hX i

theorem artin_galois_prop_of_matrix_det_lem_10 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 : ι → ℕ} [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)] [∀ i, NeZero (h_step_hyp_62858 i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i))
    (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ h_step_hyp_62858 i) (hG : G.det = 1)
    (h : MatrixLinearNs1134 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω))))) :
    (∀ i, MatrixLinearNs1134 (computable_eq_lem_108 (X i) (D i))) ∧ E.IsArtinGaloisPropPred54 (matrixDef_486 E G (matrixDef_102 E G r D H) (fun l => computable_eq_lem_108 (X l) (D l))) ∧
      MatrixLinearNs1134 (fun ω => ((fun i => computable_eq_lem_108 (X i) (D i) ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
      MatrixLinearNs1134 (fun ω => ((fun i => computable_eq_lem_108 (X i) (D i) ω),
        (fun i => matrixDef_486 E G (matrixDef_102 E G r D H) (fun l => computable_eq_lem_108 (X l) (D l)) i ω))) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    (ArtinGaloisNs154.IsZmodPropPred6 (D := E.w.D) (mvpoly_poly_tot_deg_eq_lem_10 := mvpoly_poly_tot_deg_eq_lem_10) (h_step_hyp_62858 := h_step_hyp_62858) (Y := ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)))
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have hb : CoreArithmeticNs118 (((Pi.evalAddMonoidHom (fun l => convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 l)) i).comp
        (AddMonoidHom.fst _ ((∀ l, convexMeasureDef_696 E.w.D (h_step_hyp_62858 l)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))))) :
        _ → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) := by
      refine convex_measure_prop_of_surj_lem_8 _ fun c => ⟨(Pi.single i c, 0), ?_⟩
      simp
    exact h1.comp hb
  · let Φ := (AddMonoidHom.id (∀ l, convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 l))).prodMap
      ((ArtinGaloisNs154.zmodDef_186 E G r hD).prodMap (AddMonoidHom.id (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((ArtinGaloisNs154.surj_prop_lem_10 E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (convex_measure_prop_of_surj_lem_8 Φ hΦ)
    have h3 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (ArtinGaloisNs154.bij_prop_lem_60 E ι hr)))
    have h4 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h3 (ArtinGaloisNs154.mvpolyPolyPrimeDef (fun y : ∀ l, convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    have h5 := h4.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.snd _ _) Prod.snd_surjective)
    unfold SchemesCurvesNs564.IsArtinGaloisPropPred54
    convert h5 using 1
    funext o i j
    simp only [matrixDef_486, matrixDef_102, ArtinGaloisNs154.artin_galois_eq_of_matrix_lem_68 E G r hD]
    rfl
  · convert h1 using 1
    funext o
    rfl
  · let Φ := (AddMonoidHom.id (∀ l, convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 l))).prodMap
      ((ArtinGaloisNs154.zmodDef_186 E G r hD).prodMap (AddMonoidHom.id (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((ArtinGaloisNs154.surj_prop_lem_10 E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (convex_measure_prop_of_surj_lem_8 Φ hΦ)
    have h3 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (ArtinGaloisNs154.bij_prop_lem_60 E ι hr)))
    have h4 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h3 (ArtinGaloisNs154.mvpolyPolyPrimeDef (fun y : ∀ l, convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    convert h4 using 1
    funext o
    refine Prod.ext rfl ?_
    funext i j
    simp only [matrixDef_486, matrixDef_102, ArtinGaloisNs154.artin_galois_eq_of_matrix_lem_68 E G r hD]
    rfl

end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end

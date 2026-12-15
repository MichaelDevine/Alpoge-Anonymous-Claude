module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720.ArtinGaloisNs2932
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_760 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370, Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, artin_galois_eq_lem_6138]

theorem artin_galois_prop_lem_566 (E : SchemesCurvesNs564 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : towerBound → convexMeasureDef_696 E.w.D E.top) (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y H)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E.tensor_liouville_le_lem_2 r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let coreArithmeticDef_2922 : convexMeasureDef_696 E.w.D E.top →+ convexMeasureDef_696 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_mem_hyp_16 : Function.Surjective coreArithmeticDef_2922 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : convexMeasureDef_696 E.w.D E.top × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) →+ convexMeasureDef_696 E.w.D (E.P ^ r) × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) :=
    coreArithmeticDef_2922.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := h_mem_hyp_16 y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := MatrixLinearNs1134.comp h (convex_measure_prop_of_surj_lem_8 f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.tensor_liouville_le_lem_2 r Y o j = ZMod.cast (Y o j)
  rw [zmod_eq_lem_760, ZMod.cast_eq_val, Int.cast_natCast]

theorem artin_galois_prop_lem_2910 (E : SchemesCurvesNs564 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : towerBound → convexMeasureDef_696 E.w.D E.top) (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y H)) :
    MatrixLinearNs1134 (E.artin_galois_prop_of_card_lem_82 r Y H) := by
  have hp := artin_galois_prop_lem_566 E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.artinGaloisDef_740 r = N →
      MatrixLinearNs1134 (fun o (j : E.w.D) => ((((E.tensor_liouville_le_lem_2 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (ArtinGaloisNs36.artin_galois_prop_of_card_lem_82 (E.tensor_liouville_le_lem_2 r Y) H hp).1
  exact key E.top (by simp only [SchemesCurvesNs564.artinGaloisDef_740, SchemesCurvesNs564.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem artin_galois_le_lem_3716 (E : SchemesCurvesNs564 L) {m r : ℕ} (hs : E.SchemesCurvesNs40 m r E.top) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hP : 1 < E.P := lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742
  have h_le_hyp_814 : 0 < E.Υ ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2
  have h1 : E.P ^ r ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := le_trans (Nat.le_mul_of_pos_right _ h_le_hyp_814) hs.2.1
  exact (Nat.pow_le_pow_iff_right hP).mp h1

theorem artin_galois_eq_lem_4096 (E : SchemesCurvesNs564 L) (r : ℕ) (g : convexMeasureDef_312) (X : towerBound → convexMeasureDef_696 E.w.D E.top)
    (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) : E.artin_galois_prop_of_card_lem_82 r (convex_measure_eq_lem_1760 g X) (convex_measure_eq_lem_1760 g H) = convex_measure_eq_lem_1760 g (E.artin_galois_prop_of_card_lem_82 r X H) := by
  funext o j
  simp only [SchemesCurvesNs564.artin_galois_prop_of_card_lem_82, zmod_eq_lem_760, convex_measure_eq_lem_1760, Function.comp]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720.ArtinGaloisNs2932

namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_444 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (δ : ℝ) (a : ConvexMeasureNs884 L), E.ArtinGaloisNs1154 m a E.top →
      ∀ (X₀ : towerBound → convexMeasureDef_696 E.w.D E.top) (H₀ : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), MatrixLinearNs1134 (fun ω => (X₀ ω, H₀ ω)) →
        dist (E.core_arithmetic_le_lem_14 a E.top X₀) (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r X₀ H₀)) ≤ δ → E.IsArtinGaloisLePred38 m r δ a := by
  refine ⟨0, ?_⟩
  intro E _ m r δ a h_eq_hyp_5914 X₀ H₀ hU₀ hd hs X H hU
  have hr := ArtinGaloisNs2932.artin_galois_le_lem_3716 E hs
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  obtain ⟨g, rfl, rfl⟩ := MatrixLinearNs1134.combinatorics_graph_eq_lem_380 (E₀ := X₀) (h_step_hyp_24462 := H₀) (E := X) (E' := H) hU₀ hU
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_eq_hyp_5914.2.2.2.1⟩
  have heqv := E.ℛ.eqv core_arithmetic_prop_lem_2528 h_eq_hyp_5914.2.2.2.2
  have h_step_hyp_40824 : MatrixLinearNs1134 X₀ := MatrixLinearNs1134.computable_eq_lem_10 hU₀
  have hR₀ : MatrixLinearNs1134 (E.artin_galois_prop_of_card_lem_82 r X₀ H₀) := ArtinGaloisNs2932.artin_galois_prop_lem_2910 E r hr X₀ H₀ hU₀
  rw [ArtinGaloisNs2932.artin_galois_eq_lem_4096]
  simp only [SchemesCurvesNs564.core_arithmetic_le_lem_14] at hd ⊢
  rw [← heqv g X₀ h_step_hyp_40824, ← heqv g _ hR₀, E.S.convex_measure_eq_lem_1212, E.S.convex_measure_eq_lem_1212, _root_.dist_smul]
  exact hd

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720

end

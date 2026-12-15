module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs2864ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisNs3198
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_step_hyp_48970

variable {E : SchemesCurvesNs564 L}

def artinGaloisDef_686 (F : E.ArtinGaloisNs3050) (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance h_step_hyp_53294 (F : E.ArtinGaloisNs3050) (i : Option (Fin F.M)) : NeZero (artinGaloisDef_686 F i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def IsAbsLePred26 (F : E.ArtinGaloisNs3050) : ∀ i : Option (Fin F.M), towerBound → convexMeasureDef_696 E.w.D (artinGaloisDef_686 F i)
  | none => F.X
  | some k => F.CombinatoricsGraphNs270 k

theorem artin_galois_prop_lem_1988 (F : E.ArtinGaloisNs3050) :
    MatrixLinearNs1134 F.X ∧ E.IsArtinGaloisPropPred54 F.CombinatoricsGraphNs270 ∧ (∀ k, MatrixLinearNs1134 (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 k))) ∧ E.IsArtinGaloisPropPred54 (IsAbsLePred26 F) := by
  have hU := F.deriv_norm_eventually_lem
  obtain ⟨hX, hXs, -⟩ := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102 (E := F.X) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω)).1 hU
  refine ⟨hX, hXs, fun k => ?_, ?_⟩
  · let e : (convexMeasureDef_696 E.w.D F.q × (Fin F.M → convexMeasureDef_696 E.w.D F.q₁)) ≃ (convexMeasureDef_696 E.w.D F.q × (Fin F.M → convexMeasureDef_696 E.w.D F.q₁)) :=
      { toFun := fun p => (fun j => p.1 j + (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        invFun := fun p => (fun j => p.1 j - (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e
    exact ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102 (E := E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 k)) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω)).1 h).1
  · let e : (convexMeasureDef_696 E.w.D F.q × (Fin F.M → convexMeasureDef_696 E.w.D F.q₁)) ≃ (∀ i : Option (Fin F.M), convexMeasureDef_696 E.w.D (artinGaloisDef_686 F i)) :=
      { toFun := fun p i => Option.rec (motive := fun i => convexMeasureDef_696 E.w.D (artinGaloisDef_686 F i)) p.1 (fun k => p.2 k) i
        invFun := fun f => (f none, fun k => f (some k))
        left_inv := fun p => rfl
        right_inv := fun f => by funext i; cases i <;> rfl }
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e
    have h_eq_hyp_9734 : (fun o i => IsAbsLePred26 F i o) = fun ω => e (F.X ω, fun k => F.CombinatoricsGraphNs270 k ω) := by
      funext o i
      cases i <;> rfl
    show MatrixLinearNs1134 (fun o i => IsAbsLePred26 F i o)
    rw [h_eq_hyp_9734]
    exact h

end h_step_hyp_48970

theorem artin_galois_eq_lem_6850 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, ∀ j, norm_integral_eq_of_measurable_lem (F.coreArithmeticDef_926 j) = F.combinatoricsGraphDef_36 := by
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisNs2864.artin_galois_le_lem_482 (L := L)
  refine ⟨matrix_linear_eq_lem_12938, fun E hE F j => ?_⟩
  have h_eq_hyp_5914 : E.ArtinGaloisNs1154 F.m F.c F.q := (h3 E hE F).1 F.c (by simp) F.q (by simp)
  have core_arithmetic_prop_of_prime_lem_8 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m F.c := ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_eq_hyp_5914.2.2.2.1⟩
  obtain ⟨hX, -, h_step_hyp_25760, -⟩ := artin_galois_prop_lem_1988 F
  obtain ⟨g, hg⟩ := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.conj hX (h_step_hyp_25760 j)
  unfold ArtinGaloisNs3050.coreArithmeticDef_926 ArtinGaloisNs3050.combinatoricsGraphDef_36
  rw [← hg, ← (E.ℛ.eqv core_arithmetic_prop_of_prime_lem_8 h_eq_hyp_5914.2.2.2.2) g F.X hX]
  have h := ConvexMeasureNs210.convex_measure_eq_lem_6266 (A := E.w.W) g (E.ℛ.matrix_linear_exists_lem_470 F.c F.q F.X) (E.ℛ.matrix_linear_exists_lem_470 F.c F.q F.X)
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← ConvexMeasureNs210.convex_measure_eq_lem_14] at h
  exact (pow_left_inj₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisNs3198

end

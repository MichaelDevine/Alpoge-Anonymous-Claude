module

public import Proofs.ArtinGalois.ArtinGaloisNs2008ClosedAbsExists
public import Proofs.ArtinGalois.ArtinGaloisNs2598SumExists78
public import Proofs.ArtinGalois.ArtinGaloisNs560ArtinGalois1920
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008.ArtinGaloisNs1798
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_5484 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) :
    MatrixLinearNs1134 fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => MatrixLinearNs2588 F j ω) := by
  have h := F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → convexMeasureDef_696 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) ≃
      ((Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N j))) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → convexMeasureDef_696 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => ((p.2.2, fun j => p.1 j - Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (p.2.2 j)), p.2.1)
      invFun := fun q => (fun j => q.1.2 j + Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (q.1.1 j), q.2, q.1.1)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨⟨a, b⟩, d⟩ := q
        simp }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => MatrixLinearNs2588 F j ω))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e
  exact MatrixLinearNs1134.computable_eq_lem_10 h2

theorem zmod_dvd_lem_6 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) (j : ℕ) : E.P ^ F.r ∣ F.S.N j := by
  rw [← F.matrix_linear_eq_lem_6592, ← F.r_eq]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _

theorem zmod_eq_lem_916 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) (j : Fin F.S.r) (ω : towerBound) :
    E.tensor_liouville_le_lem_2 F.r (F.X.X' j) ω = (fun c => (((MatrixLinearNs2588 F j ω c).val : ℕ) : ZMod (E.P ^ F.r))) +
      E.tensor_liouville_le_lem_2 F.r (fun ω => F.X.U ω j) ω := by
  have d := zmod_dvd_lem_6 F j
  funext c
  rw [Pi.add_apply, ArtinGaloisNs560.zmod_eq_lem_760, ArtinGaloisNs560.zmod_eq_lem_760, ArtinGaloisNs560.zmod_eq_lem_466 d,
    ArtinGaloisNs560.zmod_eq_lem_466 d]
  simp only [MatrixLinearNs2588, Local2.CoreArithmeticNs3248.zmodDef_106, Pi.sub_apply, map_sub, map_natCast, sub_add_cancel]

theorem artin_galois_ne_lem_14 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    ∃ Ê : Fin F.S.r → towerBound → convexMeasureDef_696 E.w.D (E.P ^ F.r),
      MatrixLinearNs1134 (fun ω => ((fun j => Ê j ω), fun j : Fin F.S.r => MatrixLinearNs2588 F j ω)) ∧
        ∀ j, card_abs_prod_le_lem (fun ω => Ê j ω ≠ E.tensor_liouville_le_lem_2 F.r (F.X.X' j) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := SchemesCurvesNs564.artin_galois_ne_lem_82 (L := L)
  refine ⟨c, fun E hE F => ?_⟩
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.artin_galois_eq_of_sum_lem_26
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.prop_fld_2172 P hP
    linarith [(E.sc.computable_exists_lem_38 P hP).2]
  have hq : ∀ _ : Fin F.S.r, E.P ^ F.r * E.Υ ^ 2 ≤ F.S.IsDetNormEqPred := by
    intro _
    have h1 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ hY
    have h0 : (0 : ℝ) ≤ (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by positivity
    have h2 := F.combinatorics_graph_le_lem_2790
    have h3 : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.IsDetNormEqPred := by
      push_cast
      nlinarith
    exact_mod_cast h3
  obtain ⟨Û, h_step_hyp_27700, hpr⟩ := hc E hE (ι := Fin F.S.r) (Γ := (j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N j)) F.r
    (fun _ => F.S.IsDetNormEqPred) (fun j ω => F.X.U ω j) (fun ω j => MatrixLinearNs2588 F j ω) (artin_galois_eq_lem_5484 F) hq
  let κ : ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N j)) → Fin F.S.r → convexMeasureDef_696 E.w.D (E.P ^ F.r) :=
    fun z j c => (((z j c).val : ℕ) : ZMod (E.P ^ F.r))
  refine ⟨fun j ω => Û j ω + κ (fun i => MatrixLinearNs2588 F i ω) j, ?_, fun j => ?_⟩
  · exact MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_27700 κ
  · refine (ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω hω => ?_).trans ((hpr j).trans ?_)
    · intro h
      apply hω
      rw [zmod_eq_lem_916, ← h]
      exact add_comm _ _
    · linarith [E.sc.core_arithmetic_lt_lem_244]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008.ArtinGaloisNs1798

end

module

public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs1098MatrixMatrix250
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

abbrev artinGaloisDef_886 (F : E.ArtinGaloisNs662) : Fin F.S.r ⊕ Fin F.S.r → Type :=
  Sum.elim (fun j => convexMeasureDef_696 E.w.D (F.S.N j)) (fun _ => convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred)

instance h_step_hyp_53052 (F : E.ArtinGaloisNs662) (α : Fin F.S.r ⊕ Fin F.S.r) : Fintype (artinGaloisDef_886 F α) :=
  match α with
  | .inl j => inferInstanceAs (Fintype (convexMeasureDef_696 E.w.D (F.S.N j)))
  | .inr _ => inferInstanceAs (Fintype (convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred))

def absDef_508 (F : E.ArtinGaloisNs662) : ∀ α, towerBound → artinGaloisDef_886 F α
  | .inl j => F.X.X' j
  | .inr i => fun ω => F.X.U ω i

theorem artin_galois_eq_lem_5098 (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 fun ω α => absDef_508 F α ω := by
  have h3 := F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl
  obtain ⟨hA, h_le_hyp_10292, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.1 h3
  obtain ⟨_, hU, _⟩ := convex_measure_iff_lem_102.1 h_le_hyp_10292
  have h_step_hyp_33310 : PlacedTensorLiouville.MatrixLinearNs370.Indep (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U :=
    PlacedTensorLiouville.MatrixLinearNs370.Indep.mono h_step_hyp_26658 (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U) := convex_measure_iff_lem_102.2 ⟨hA, hU, h_step_hyp_33310⟩
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h2 (Equiv.sumPiEquivProdPi (artinGaloisDef_886 F)).symm
  convert h using 1
  funext ω α
  cases α <;> rfl

theorem flat (hH : Quantitative.IsExpGaloisExistsPred L) : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    ∃ 𝒦 : Set E.w.W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ i < F.S.r, IsArtinGaloisLtPred60 F i ∈ 𝒦) ∧ F.artinGaloisDef_1102 ∈ 𝒦 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hU := artin_galois_eq_lem_5098 F
  obtain ⟨h_step_hyp_4644, h_step_hyp_26658⟩ := convex_measure_iff_lem_316.1 hU
  have hL := h_step_hyp_26658.1
  have hm' : 1 ≤ F.m' := F.prop_fld_1336.trans F.combinatorics_graph_le_lem_680
  have hT : ∀ i : ℕ, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e i) := fun i =>
    ArtinGaloisNs1098.artin_galois_prop_lem_3100 E ⟨hm', F.prop_fld_2122, F.prop_fld_1690, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F i, F.val_fld_1712⟩
  let x : Fin F.S.r ⊕ Fin F.S.r → E.w.W.M.F :=
    Sum.elim (fun j => IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.X' j)) (fun i => E.ℛ.matrix_linear_exists_lem_470 (F.e i) F.S.IsDetNormEqPred (fun ω => F.X.U ω i))
  have hx : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (absDef_508 F α) (x α) := by
    rintro (j | i)
    · exact ⟨convex_measure_eq_lem_3042 (hL (Sum.inl j)), convex_measure_eq_lem_6708 (hL (Sum.inl j))⟩
    · exact ⟨E.ℛ.coreArithmeticDef_824 (fun ω => F.X.U ω i) (hT i) F.val_fld_1712 (h_step_hyp_4644 (Sum.inr i)),
        E.ℛ.fix (fun ω => F.X.U ω i) (hT i) F.val_fld_1712 (h_step_hyp_4644 (Sum.inr i))⟩
  have : E.w.W.IsDense := Ext.artin_galois_eq_lem_1964 E.w.toExt
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := E.w.W) h_step_hyp_26658 hx
  refine ⟨𝒦, h_step_hyp_13302, fun i hi => ?_, ?_⟩
  · unfold IsArtinGaloisLtPred60
    rw [dif_pos hi]
    exact hmem (Sum.inr ⟨i, hi⟩)
  · unfold SchemesCurvesNs564.ArtinGaloisNs662.artinGaloisDef_1102
    exact h_step_hyp_13302.core_arithmetic_mem_lem_430 fun j _ => h_step_hyp_13302.smul _ _ (hmem (Sum.inl j))

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014

end

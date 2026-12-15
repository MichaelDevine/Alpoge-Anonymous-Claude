module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart31
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart18

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (η : CurveReduction p W.M) (s : OnePoint (AlgClosureLoc6 p))

theorem convex_measure_eq_lem_5056 {g : convexMeasureDef_312} (hg : ∀ s', g • η.convex_measure_eq_lem_120 s' = η.convex_measure_eq_lem_120 s') (z : W.M.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (g • z) η = ConvexMeasureNs1422.convex_measure_le_lem_46 s z η :=
  convex_measure_eq_lem_3628 η s hg z

theorem convex_measure_le_lem_2266 {Δ Γ : Type} [Fintype Γ] [AddCommGroup Γ] {T : towerBound → Δ} (hT : Loc T) (hη : ∀ s', ConvexMeasureConeNs2 T (η.convex_measure_eq_lem_120 s'))
    {R : (towerBound → Γ) → W.M.F} (hR : ConvexMeasureStruct116 R) (h_eq_hyp_1778 : Le R R) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) :
    0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (R E)) η := by
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) :=
    Infinite.of_injective (fun x : AlgClosureLoc6 p => (x : OnePoint (AlgClosureLoc6 p))) OnePoint.coe_injective
  refine ge_of_tendsto (ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (R E)) η) (Filter.Eventually.of_forall fun s' => ?_)
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472]
  exact convex_measure_le_lem_1746 hR h_eq_hyp_1778 hE ((hη s').convex_measure_eq_lem_7594 hT)

theorem convex_measure_le_lem_954 {Δ : Type} {T : towerBound → Δ} (hT : Loc T) (hη : ∀ s', ConvexMeasureConeNs2 T (η.convex_measure_eq_lem_120 s')) {u : W.M.F} (hu : ConvexMeasureNs956 u) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s u η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (absDef_484 T u) η := by
  obtain ⟨I₁, hI₁⟩ := hT
  obtain ⟨I₂, hI₂⟩ := hu
  have h_lin_indep_not_hyp : DependsOn (mvpoly_poly_eq_lem_28 T (IsPrimeLePred116 I₂)) ((I₁ ∪ I₂ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    intro x y hxy
    show (T x, IsPrimeLePred116 I₂ x) = (T y, IsPrimeLePred116 I₂ y)
    refine Prod.ext (hI₁ fun i hi => hxy i ?_) (funext fun i => hxy i ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ i.2)
  have h_step_hyp_23722 : ConvexMeasureConeNs26 (I₁ ∪ I₂) u := (hI₂.mono fun ω ω' h => congrArg Prod.snd h).convex_measure_prop_lem_1182 h_lin_indep_not_hyp
  have h_step_hyp_29498 : DependsOn T ((I₁ ∪ I₂ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    hI₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  exact convex_measure_le_lem_1650 η s h_step_hyp_29498 h_step_hyp_23722 fun g hg => convex_measure_eq_lem_5056 η s (fun s' => hη s' g hg) u

theorem convex_measure_le_lem_3886 {Δ Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] {T : towerBound → Δ} (hT : Loc T) (hη : ∀ s', ConvexMeasureConeNs2 T (η.convex_measure_eq_lem_120 s'))
    {L : towerBound → Γ} {Y : towerBound → Θ} (hL : MatrixLinearNs1134 L) (h_step_hyp_25244 : Indep L Y) (h_ne_zero_hyp_832 : IsConvexMeasureEqPred184 L T) (h_eq_hyp_4784 : IsConvexMeasureEqPred184 Y T)
    {x R : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (hR : ConvexMeasureStruct116 R) (hxR : ConvexMeasureStruct116 fun E => x E ⊞₂ R E) (hle : Le x R)
    (h_eq_hyp_1778 : Le R R) {z' : W.M.F} (hz' : ConvexMeasureConeNs14 z') (h_step_hyp_5666 : ConvexMeasureConeNs2 Y z') :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (x L ⊞₂ z') η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (R L ⊞₂ z') η := by
  have hfix : ∀ {witt_fld : Type} {Z : towerBound → witt_fld} {u v : W.M.F}, ConvexMeasureConeNs2 Z u → ConvexMeasureConeNs2 Z v → ConvexMeasureConeNs2 Z (u ⊞₂ v) :=
    fun hu core_arithmetic_eq_lem_15176 => (closed_abs_eq_lem_2 _).1.box _ hu _ core_arithmetic_eq_lem_15176
  obtain ⟨A, hA, h_le_hyp_1160⟩ := sum_eq_zero_of_submodule_card_lem Γ hT
  have h_log_abs_hyp : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 L Y) T := fun ω ω' h => Prod.ext (h_ne_zero_hyp_832 ω ω' h) (h_eq_hyp_4784 ω ω' h)
  have h_le_hyp_11758 : Indep A L := h_le_hyp_1160.mono (fun _ _ h => h) h_ne_zero_hyp_832
  have h_le_hyp_1582 : Indep (mvpoly_poly_eq_lem_28 A L) Y := ((h_le_hyp_1160.mono (fun _ _ h => h) h_log_abs_hyp).convex_measure_eq_lem_18 h_step_hyp_25244).1
  have h_step_hyp_12350 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => L ω + -A ω) A) := (convex_measure_iff_lem_102.2 ⟨hL, hA, h_le_hyp_11758.symm⟩).matrix_linear_eq_lem_2346 fun a => -a
  have h_step_hyp_36432 : MatrixLinearNs1134 (fun ω => L ω + -A ω) := h_step_hyp_12350.computable_eq_lem_10
  have hV : ∀ {u : W.M.F}, ConvexMeasureConeNs2 A u → ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A L) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have h_subset_hyp_122 : ∀ {u : W.M.F}, ConvexMeasureConeNs2 L u → ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A L) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have h_step_hyp_49892 : ∀ {u : W.M.F}, ConvexMeasureConeNs2 (fun ω => L ω + -A ω) u → ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A L) u := fun h => h.mono fun ω ω' h => by
    have h1 : A ω = A ω' := congrArg Prod.fst h
    have h2 : L ω = L ω' := congrArg Prod.snd h
    show L ω + -A ω = L ω' + -A ω'
    rw [h1, h2]
  have h_step_hyp_26376 : ∀ {witt_fld : Type} {Z : towerBound → witt_fld} {u : W.M.F}, IsConvexMeasureEqPred184 Z T → ConvexMeasureConeNs2 Z u → ConvexMeasureConeNs2 T u := fun IsConvexMeasureExistsPred82 h => h.mono IsConvexMeasureExistsPred82
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := hR.eqv.polynomial_rings_exists_lem h_step_hyp_36432
  have core_arithmetic_le_lem_4224 := hR.coreArithmeticDef_824 _ h_step_hyp_36432
  have sum_exists_of_lin_indep_lem := hR.coreArithmeticDef_824 _ hL
  have e1 : x L ⊞₂ R (fun ω => L ω + -A ω) = x A ⊞₂ R (fun ω => L ω + -A ω) := by
    have h := hle A (fun ω => L ω + -A ω) h_step_hyp_12350.swap
    have hsum : (fun ω => A ω + (L ω + -A ω)) = L := funext fun ω => by abel
    rwa [hsum] at h
  have e2 : R L ⊞₂ R A = R (fun ω => L ω + -A ω) ⊞₂ R A := by
    have h := h_eq_hyp_1778 (fun ω => L ω + -A ω) A h_step_hyp_12350
    have hsum : (fun ω => L ω + -A ω + A ω) = L := funext fun ω => by abel
    rwa [hsum] at h
  have s1 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 η s (x L ⊞₂ z') (R fun ω => L ω + -A ω)
  have p1 := convex_measure_le_lem_2266 η hT hη hR h_eq_hyp_1778 h_step_hyp_36432
  have r1 : (x L ⊞₂ z') ⊞₂ R (fun ω => L ω + -A ω) = z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω) := by
    rw [convex_measure_eq_lem_5090 (x L) z', ← (convex_measure_eq_lem_3186 h_le_hyp_1582.symm hz' h_step_hyp_5666 (h_subset_hyp_122 (hx.eqv.polynomial_rings_exists_lem hL)) (h_step_hyp_49892 linear_recurrence_eq_zero_of_submodule_matrix_lem_4)).2, e1]
  have s2 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 η s (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) (R A)
  have p2 := convex_measure_le_lem_2266 η hT hη hR h_eq_hyp_1778 hA
  have r2 : (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) ⊞₂ R A = (x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L) := by
    rw [← (convex_measure_eq_lem_3186 h_le_hyp_1582.symm hz' h_step_hyp_5666 (hfix (hV (hx.eqv.polynomial_rings_exists_lem hA)) (h_step_hyp_49892 linear_recurrence_eq_zero_of_submodule_matrix_lem_4)) (hV (hR.eqv.polynomial_rings_exists_lem hA))).2,
      convex_measure_eq_lem_5090 (x A), ← (convex_measure_eq_lem_3186 h_step_hyp_12350.mvpoly_poly_val_le_lem core_arithmetic_le_lem_4224 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (hx.eqv.polynomial_rings_exists_lem hA) (hR.eqv.polynomial_rings_exists_lem hA)).2,
      convex_measure_eq_lem_5090 (x A) (R A), (convex_measure_eq_lem_3186 h_step_hyp_12350.mvpoly_poly_val_le_lem core_arithmetic_le_lem_4224 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (hR.eqv.polynomial_rings_exists_lem hA) (hx.eqv.polynomial_rings_exists_lem hA)).2, ← e2,
      ← (convex_measure_eq_lem_3186 h_le_hyp_11758.symm sum_exists_of_lin_indep_lem (hR.eqv.polynomial_rings_exists_lem hL) (hR.eqv.polynomial_rings_exists_lem hA) (hx.eqv.polynomial_rings_exists_lem hA)).2,
      (convex_measure_eq_lem_3186 h_le_hyp_1582.symm hz' h_step_hyp_5666 (h_subset_hyp_122 (hR.eqv.polynomial_rings_exists_lem hL)) (hV (hfix (hR.eqv.polynomial_rings_exists_lem hA) (hx.eqv.polynomial_rings_exists_lem hA)))).2,
      convex_measure_eq_lem_5090 (z' ⊞₂ R L), convex_measure_eq_lem_5090 (R A) (x A)]
  have hu : ConvexMeasureConeNs2 T (z' ⊞₂ R L) := hfix (h_step_hyp_26376 h_eq_hyp_4784 h_step_hyp_5666) (h_step_hyp_26376 h_ne_zero_hyp_832 (hR.eqv.polynomial_rings_exists_lem hL))
  have h_step_hyp_3270 : Loc (mvpoly_poly_eq_lem_28 A T) := by
    obtain ⟨I₁, h₁⟩ := hA.1
    obtain ⟨I₂, h₂⟩ := hT
    refine ⟨I₁ ∪ I₂, fun ω ω' h => Prod.ext (h₁ fun i hi => h i ?_) (h₂ fun i hi => h i ?_)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi))
  have hfst : ∀ {u : W.M.F}, ConvexMeasureConeNs2 A u → ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A T) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have hsnd : ∀ {u : W.M.F}, ConvexMeasureConeNs2 T u → ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A T) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have h_step_hyp_15458 : ConvexMeasureNs956 ((x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L)) := (hfix (hfst (hxR.eqv.polynomial_rings_exists_lem hA)) (hsnd hu)).convex_measure_eq_lem_7594 h_step_hyp_3270
  have witt_subspace_eq_lem_2272 := convex_measure_le_lem_954 η s hT hη h_step_hyp_15458
  rw [convex_measure_eq_lem_982 h_le_hyp_1160 (fun _ _ h => h) (hxR.coreArithmeticDef_824 A hA) (hxR.eqv.polynomial_rings_exists_lem hA) hu,
    (show absDef_484 T (z' ⊞₂ R L) = z' ⊞₂ R L from convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 T).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 T).2) hu)] at witt_subspace_eq_lem_2272
  rw [r1] at s1
  rw [r2] at s2
  rw [convex_measure_eq_lem_5090 (R L) z']
  linarith

theorem convex_measure_prop_lem_1266 {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : towerBound → Γ'} {Y : towerBound → Γ}
    {MatrixLinearNs2518 : towerBound → Fin N → Γ} (hYW : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518)) (h_eq_hyp_4546 : Indep L (mvpoly_poly_eq_lem_28 Y MatrixLinearNs2518)) {z : W.M.F} (hz : ConvexMeasureConeNs14 z)
    (h_mem_hyp_3538 : ConvexMeasureConeNs2 L z) {e : (towerBound → Γ) → W.M.F} (he : ConvexMeasureStruct116 e) (c : ℝ≥0) (σ : Fin N → convexMeasureDef_312)
    (h_step_hyp_33240 : ∀ j, convex_measure_eq_lem_1760 (σ j) L = L) (h_step_hyp_60038 : ∀ j, convex_measure_eq_lem_1760 (σ j) Y = fun ω => Y ω + MatrixLinearNs2518 ω j)
    (h_step_hyp_5032 : ∀ j s', σ j • η.convex_measure_eq_lem_120 s' = η.convex_measure_eq_lem_120 s') :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ e Y) η - c * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Y) (e Y) - norm_integral_eq_of_measurable_lem (e Y) * dist η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (c • IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2518)) / √(N : ℝ) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 s z η :=
  convex_measure_prop_lem_1598 η s hN hYW h_eq_hyp_4546 hz h_mem_hyp_3538 he c σ h_step_hyp_33240 h_step_hyp_60038 h_step_hyp_5032

end AnalyticZeroFree.Cone

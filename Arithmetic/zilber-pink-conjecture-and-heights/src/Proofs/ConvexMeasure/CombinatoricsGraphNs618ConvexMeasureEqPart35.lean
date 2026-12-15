module
public import Proofs.CoreArithmetic.FieldEuclidMatrixSum
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodNe16
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem convex_measure_eq_lem_318 {Γ Δ Θ : Type} [Fintype Γ] {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hXZ : Indep X Z) {E : towerBound → Θ} (hE : Loc E) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z ∧ Indep X (mvpoly_poly_eq_lem_28 Z (convex_measure_eq_lem_1760 g E)) := by
  classical
  obtain ⟨I, h_step_hyp_47868, hXI⟩ := CombinatoricsGraphNs104.convex_measure_prop_lem_604 IsConvexMeasureExistsPred82 hX.1
  have hci : ConvexMeasureNs2060 Z E Z := by
    refine ⟨IsConvexMeasureExistsPred82, hE, IsConvexMeasureExistsPred82, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : card_abs_prod_le_lem (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = c) = card_abs_prod_le_lem (fun ω => E ω = z ∧ Z ω = c) :=
        CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : card_abs_prod_le_lem (fun ω => Z ω = c ∧ Z ω = c) = card_abs_prod_le_lem (fun ω => Z ω = c) :=
        CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : card_abs_prod_le_lem (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = e) = 0 :=
        CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : card_abs_prod_le_lem (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, h_lt_hyp_1028, h_le_hyp_1368⟩ := hci.convex_measure_eq_lem_6604 (fun _ _ h => h) h_step_hyp_47868
  have hT : Indep (IsPrimeLePred116 I₁) (mvpoly_poly_eq_lem_28 X Z) :=
    convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I₁)
      (by simpa using CombinatoricsGraphNs104.convex_measure_prop_lem_56 hXI h_step_hyp_47868) hd.symm
  have h_le_hyp_470 : Indep X (mvpoly_poly_eq_lem_28 (IsPrimeLePred116 I₁) Z) := (Indep.convex_measure_eq_lem_18 hT hXZ).2
  refine ⟨g, h_lt_hyp_1028, h_le_hyp_470.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X) fun ω ω' h => ?_⟩
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
  exact ⟨h.2, h_le_hyp_1368 ω ω' (by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]; exact ⟨h.2, h.1⟩)⟩

theorem zmod_eq_of_bij_lem_10 {σ Γ T : Type} [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T] {Z : towerBound → Γ}
    (IsConvexMeasureExistsPred82 : Loc Z) {N m : ℕ} [NeZero N] [NeZero m] (hm : m ≤ N) (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (artin_galois_le_lem_3434 : Function.Bijective (euclidMatrixSumDef b ρ)) {X : towerBound → convexMeasureDef_696 D N} (hX : MatrixLinearNs1134 X)
    (hXZ : Indep X Z) {t : σ → towerBound → ZMod m} (ht : ∀ β, IsConvexMeasureEqPred184 (t β) Z) {E : σ → towerBound → ZMod m}
    (hE : MatrixLinearNs1134 (fun ω β => E β ω)) :
    ∃ E' : σ ⊕ T → towerBound → ZMod m, MatrixLinearNs1134 (fun ω α => E' α ω) ∧
      (∀ β, card_abs_prod_le_lem (fun ω => E' (Sum.inl β) ω ≠ t β ω) ≤ card_abs_prod_le_lem (fun ω => E β ω ≠ t β ω)) ∧
      card_abs_prod_le_lem (fun ω => ∃ τ, E' (Sum.inr τ) ω ≠ ρ τ (core_arithmetic_iff_lem_206 b (X ω))) ≤ Fintype.card D * (m : ℝ) / N := by
  classical
  set SchemesCurvesNs856 : towerBound → (σ → ZMod m) := fun ω β => E β ω with h_step_hyp_35400
  obtain ⟨g, h_lt_hyp_1028, h_eq_hyp_3916⟩ := convex_measure_eq_lem_318 hX IsConvexMeasureExistsPred82 hXZ hE.1
  set E₁ : towerBound → (σ → ZMod m) := convex_measure_eq_lem_1760 g SchemesCurvesNs856 with h_step_hyp_23638
  have h_step_hyp_31512 : MatrixLinearNs1134 E₁ := hE.convex_measure_eq_lem_1760 g
  have h_step_hyp_40950 : Loc (mvpoly_poly_eq_lem_28 Z E₁) := Loc.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82 h_step_hyp_31512.1
  have h_le_hyp_10292 : MatrixLinearNs1134 fun o (_ : Unit) => X o := by
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX
      { toFun := fun x (_ : Unit) => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
  have h_step_hyp_35138 : Indep (fun o (_ : Unit) => X o) (mvpoly_poly_eq_lem_28 Z E₁) :=
    h_eq_hyp_3916.mono (fun ω ω' h => by simp only [h]) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  obtain ⟨F, Q, h_eq_hyp_1298, hind, h_sum_hyp_8⟩ :=
    core_arithmetic_exists_lem_980 (σ := Unit) (q := fun _ => N) (fun _ => b) h_le_hyp_10292 h_step_hyp_40950 h_step_hyp_35138 (fun _ => hm)
  have h_step_hyp_34540 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (F ()) (Q ())) := by
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298
      { toFun := fun f => f (), invFun := fun x (_ : Unit) => x, left_inv := fun f => funext fun u => by cases u; rfl,
        right_inv := fun _ => rfl }
  have h_mem_hyp_2596 : MatrixLinearNs1134 (F ()) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_34540
  have h_step_hyp_26548 : MatrixLinearNs1134 fun ω => euclidMatrixSumDef b ρ (F () ω) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_mem_hyp_2596 (Equiv.ofBijective _ artin_galois_le_lem_3434)
  have h_step_hyp_47682 : Indep (fun ω => euclidMatrixSumDef b ρ (F () ω)) E₁ :=
    hind.mono (fun ω ω' h => by
      have h' : F () ω = F () ω' := congrFun (congrArg (fun p => p.2.1) h) ()
      simp only [h']) fun ω ω' h => by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
        exact h.2
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ fun ω => euclidMatrixSumDef b ρ (F () ω)) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_31512, h_step_hyp_26548, h_step_hyp_47682.symm⟩
  have hgt : ∀ β, convex_measure_eq_lem_1760 g (t β) = t β := fun β => funext fun ω => ht β _ _ (congrFun h_lt_hyp_1028 ω)
  refine ⟨fun α ω => Sum.elim (fun β => E₁ ω β) (fun τ => euclidMatrixSumDef b ρ (F () ω) τ) α, ?_, fun β => ?_, ?_⟩
  · have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170 (Equiv.sumArrowEquivProdArrow σ T (ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  · have hloc : Loc (fun ω => E β ω ≠ t β ω) :=
      (Loc.mvpoly_poly_eq_lem_28 (hE.1.comp fun s => s β) (IsConvexMeasureExistsPred82.convex_measure_eq_lem_7476 (ht β))).comp fun p : ZMod m × ZMod m => p.1 ≠ p.2
    have : (fun ω => (Sum.elim (fun β => E₁ ω β) (fun τ => euclidMatrixSumDef b ρ (F () ω) τ) (Sum.inl β)) ≠ t β ω) =
        convex_measure_eq_lem_1760 g (fun ω => E β ω ≠ t β ω) := by
      funext ω
      simp only [Sum.elim_inl, h_step_hyp_23638, convex_measure_eq_lem_1760, Function.comp_apply, h_step_hyp_35400]
      rw [show t β (g.1.symm ω) = t β ω from congrFun (hgt β) ω]
    rw [this, convex_measure_eq_lem_3330 g hloc]
  · refine le_trans (MeasureTheory.measureReal_mono fun ω
      (hω : ∃ τ, euclidMatrixSumDef b ρ (F () ω) τ ≠ ρ τ (core_arithmetic_iff_lem_206 b (X ω))) => ?_) (h_sum_hyp_8 ())
    show core_arithmetic_iff_lem_206 b (X ω) ≠ core_arithmetic_iff_lem_206 b (F () ω) + (m : ℤ) • ∑ j, ((Q () ω j : ℕ) : ℤ) • b j
    intro h
    obtain ⟨τ, hτ⟩ := hω
    apply hτ
    rw [h, map_add, map_zsmul, zsmul_eq_mul, sum_zmod_eq_lem_6]
    simp [euclidMatrixSumDef, ZMod.natCast_zmod_val]

end AnalyticZeroFree.Field

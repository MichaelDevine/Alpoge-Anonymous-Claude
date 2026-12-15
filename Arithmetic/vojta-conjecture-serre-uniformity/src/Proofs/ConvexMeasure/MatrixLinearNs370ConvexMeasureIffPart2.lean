module

public import Proofs.CombinatoricsGraph.MatrixLinearNs370Conj
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable {Γ Δ Θ : Type}

namespace CombinatoricsGraphNs104
theorem convex_measure_iff_lem_158 {J : Finset CombinatoricsGraphNs16} {E : towerBound → Γ} : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is E ↔ Setoid.ker E = coreArithmeticDef_826 J := Iff.rfl

theorem card_eq_lem_652 {J : Finset CombinatoricsGraphNs16} {E : towerBound → Γ} (h : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is E) : DependsOn E (J : Set CombinatoricsGraphNs16) :=
  convex_measure_iff_lem_274.2 (convex_measure_iff_lem_158.1 h).ge

theorem convex_measure_prop_of_card_lem_18 [Fintype Γ] {J : Finset CombinatoricsGraphNs16} {E : towerBound → Γ} (h : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is E)
    (card : Fintype.card (ConvexMeasureStruct130 J) = Fintype.card Γ) : MatrixLinearNs1134 E := by
  have inj : Function.Injective fun x => E (extend_2 J x) := fun x y e => by
    have : coreArithmeticDef_826 J (extend_2 J x) (extend_2 J y) := (convex_measure_iff_lem_158.1 h).le e
    exact (convex_measure_eq_lem_3582 J x).symm.trans (Eq.trans this (convex_measure_eq_lem_3582 J y))
  have := convex_measure_eq_lem_4042 (discr_measurable_eq_lem J) (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))
  simpa only [Equiv.ofBijective_apply, convex_measure_eq_lem_7540 (card_eq_lem_652 h)] using this

theorem disjoint_card_exists_lem_2 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (ConvexMeasureStruct130 {val_iff_lem_8 q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {val_iff_lem_8 q l} fun n => Fintype.card (Fin (ConvexMeasureTypeclass.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq

theorem disjoint_card_eq_lem (I : Finset CombinatoricsGraphNs16) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset CombinatoricsGraphNs16, Disjoint I J ∧ Fintype.card (ConvexMeasureStruct130 J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{val_iff_lem_8 q l}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem Prod.snd h),
    disjoint_card_exists_lem_2 hq l⟩
end CombinatoricsGraphNs104

theorem disjoint_exists_lem_62 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset CombinatoricsGraphNs16) :
    ∃ (E : towerBound → Γ) (J : Finset CombinatoricsGraphNs16), Disjoint I J ∧ MatrixLinearNs1134 E ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is E := by
  obtain ⟨J, hd, card⟩ := CombinatoricsGraphNs104.disjoint_card_eq_lem I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨fun ω => e (IsPrimeLePred116 J ω), J, hd, CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (discr_measurable_eq_lem J) e, Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem sum_eq_zero_of_submodule_card_lem (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : towerBound → Δ} (h : Loc Z) :
    ∃ E : towerBound → Γ, MatrixLinearNs1134 E ∧ Indep E Z :=
  let ⟨I, hI⟩ := h
  let ⟨E, _, hd, hE, matrix_eq_zero_lem_168⟩ := disjoint_exists_lem_62 Γ I
  ⟨E, hE, convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.card_eq_lem_652 matrix_eq_zero_lem_168) hI hd.symm⟩

namespace CombinatoricsGraphNs104
theorem convex_measure_eq_lem_1326 {X : Type} [Fintype X] (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun x : {x // p x} => q x) * ComplexAnalyticNs196.card_abs_prod_le_lem p = ComplexAnalyticNs196.card_abs_prod_le_lem fun x => q x ∧ p x := by
  classical
  have pos : (Fintype.card {x // p x} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [← Fintype.card_subtype p, div_mul_div_cancel₀ pos]
  congr 2
  exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [x.2] using hx) (fun _ _ _ _ => Subtype.ext)
    fun x hx => by simpa [and_comm] using hx

theorem convex_measure_ne_lem_80 {Z' : towerBound → Δ} {E : towerBound → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset CombinatoricsGraphNs16) :
    ∃ (φ : Set.range E → towerBound → Δ) (J : Finset CombinatoricsGraphNs16), Disjoint I J ∧ (∀ e, DependsOn (φ e) (J : Set CombinatoricsGraphNs16)) ∧
      ∀ e z, card_abs_prod_le_lem (fun ω => φ e ω = z) * card_abs_prod_le_lem (fun ω => E ω = e) = card_abs_prod_le_lem fun ω => Z' ω = z ∧ E ω = e := by
  classical
  obtain ⟨K, hK', hK⟩ := convex_measure_prop_lem_604 h' hE
  have := hE.convex_measure_eq_lem_52.fintype
  let fib : Set.range E → Type := fun e => {x : ConvexMeasureStruct130 K // E (extend_2 K x) = e}
  have : ∀ e, Nonempty (fib e) := fun ⟨_, ω, e⟩ => ⟨⟨IsPrimeLePred116 K ω, (convex_measure_eq_lem_7540 hK ω).trans e⟩⟩
  obtain ⟨T, J, hd, hT, matrix_eq_zero_lem_168⟩ := disjoint_exists_lem_62 (∀ e, fib e) I
  refine ⟨fun e ω => Z' (extend_2 K (T ω e).1), J, hd,
    fun e => convex_measure_prop_lem_664 (card_eq_lem_652 matrix_eq_zero_lem_168) (convex_measure_exists_lem_434 T fun t => Z' (extend_2 K (t e).1)), fun e z => ?_⟩
  rw [convex_measure_eq_lem_1192 ((convex_measure_iff_lem_316 (E := fun e ω => T ω e)).1 hT |>.1 e) fun x => Z' (extend_2 K x.1) = z,
    abs_eq_lem_698 (convex_measure_prop_lem_664 hK (convex_measure_exists_lem_434 E (· = e.1))),
    abs_eq_lem_698 (I := K) fun ω ω' eq => congrArg₂ (fun a b => a = z ∧ b = e.1) (hK' eq) (hK eq)]
  exact convex_measure_eq_lem_1326 (fun x => E (extend_2 K x) = e) fun x => Z' (extend_2 K x) = z
end CombinatoricsGraphNs104

theorem ConvexMeasureNs2060.convex_measure_eq_lem_6604 {Z : towerBound → Γ} {Z' : towerBound → Δ} {E : towerBound → Θ} (h : ConvexMeasureNs2060 Z Z' E) (hE : IsConvexMeasureEqPred184 E Z)
    {I : Finset CombinatoricsGraphNs16} (hI : DependsOn Z (I : Set CombinatoricsGraphNs16)) : ∃ (g : convexMeasureDef_312) (I₁ : Finset CombinatoricsGraphNs16), Disjoint I I₁ ∧
      convex_measure_eq_lem_1760 g Z = Z ∧ IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g Z') (mvpoly_poly_eq_lem_28 E (IsPrimeLePred116 I₁)) := by
  obtain ⟨IsConvexMeasureExistsPred82, hZ', h_step_hyp_4898, cond⟩ := h
  obtain ⟨φ, J, hd, dep, law⟩ := CombinatoricsGraphNs104.convex_measure_ne_lem_80 hZ' h_step_hyp_4898 I
  let Y : towerBound → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : IsConvexMeasureEqPred184 Y (mvpoly_poly_eq_lem_28 E (IsPrimeLePred116 J)) := fun ω ω' e => by
    have e₁ : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst e)
    simp only [Y, e₁]
    exact dep _ (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (congrArg Prod.snd e))
  have statement_type_bridge : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 Z Z') (mvpoly_poly_eq_lem_28 Z Y) := fun ⟨c, z⟩ => by
    simp only [Prod.mk.injEq]
    by_cases hc : ∃ h_step_hyp_41136, Z h_step_hyp_41136 = c
    swap
    · rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω hω => hc ⟨ω, hω.1⟩, CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω hω => hc ⟨ω, hω.1⟩]
    obtain ⟨h_step_hyp_41136, rfl⟩ := hc
    have e₁ : card_abs_prod_le_lem (fun ω => Z ω = Z h_step_hyp_41136 ∧ Z' ω = z) = card_abs_prod_le_lem fun ω => Z ω = Z h_step_hyp_41136 ∧ Z' ω = z ∧ E ω = E h_step_hyp_41136 :=
      CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_congr_right fun e => (and_iff_left (hE _ _ e)).symm
    have e₂ : card_abs_prod_le_lem (fun ω => Z ω = Z h_step_hyp_41136 ∧ E ω = E h_step_hyp_41136) = card_abs_prod_le_lem fun ω => Z ω = Z h_step_hyp_41136 :=
      CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_iff_left_of_imp (hE _ _)
    have e₃ : card_abs_prod_le_lem (fun ω => Z ω = Z h_step_hyp_41136 ∧ Y ω = z) = card_abs_prod_le_lem fun ω => Z ω = Z h_step_hyp_41136 ∧ φ ⟨E h_step_hyp_41136, h_step_hyp_41136, rfl⟩ ω = z :=
      CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_congr_right fun e => by
        have : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E h_step_hyp_41136, h_step_hyp_41136, rfl⟩ := Subtype.ext (hE _ _ e)
        simp only [Y, this]
    refine mul_right_cancel₀ (CombinatoricsGraphNs104.card_lt_lem_44 (A := fun ω => E ω = E h_step_hyp_41136) (h_step_hyp_4898.comp (· = E h_step_hyp_41136)) rfl).ne' ?_
    rw [e₁, cond, e₂, e₃, (convex_measure_prop_of_disjoint_lem_2 hI (dep _) hd).2.2, mul_assoc, law]
  obtain ⟨g, hg, hg'⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hZ') (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 ((h_step_hyp_4898.mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)).convex_measure_eq_lem_7476 hY)) statement_type_bridge
  exact ⟨g, J, hd, hg, hg' ▸ hY⟩

namespace CombinatoricsGraphNs104
theorem convex_measure_eq_lem_5722 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) (g : convexMeasureDef_312) : (B.move g).Is (convex_measure_eq_lem_1760 g Z) :=
  congrArg (ConvexMeasureNs106.move g.1) h
theorem convex_measure_eq_lem_2792 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.IsConvexMeasureLePred136 Z) (g : convexMeasureDef_312) : (B.move g).IsConvexMeasureLePred136 (convex_measure_eq_lem_1760 g Z) :=
  CombinatoricsGraphNs422.mono_eq_lem_36 g.1 h
theorem convex_measure_eq_lem_7504 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.IsConvexMeasureLePred66 Z) (g : convexMeasureDef_312) : (B.move g).IsConvexMeasureLePred66 (convex_measure_eq_lem_1760 g Z) :=
  ⟨h.1.convex_measure_eq_lem_1760 g, CombinatoricsGraphNs422.mono_eq_lem_36 g.1 h.2⟩
theorem disjoint_eq_lem_70 (B : WittSubspaceNs122) : B.move B.g⁻¹ = WittSubspaceNs122.core_arithmetic_le_lem_6 B.I := by
  rw [WittSubspaceNs122.move, inv_mul_cancel, WittSubspaceNs122.core_arithmetic_le_lem_6]

theorem convex_measure_prop_of_disjoint_lem_6 {I J : Finset CombinatoricsGraphNs16} (hd : Disjoint I J) {Z : towerBound → Γ} (h : DependsOn Z (J : Set CombinatoricsGraphNs16)) :
    (WittSubspaceNs122.core_arithmetic_le_lem_6 I).IsConvexMeasureLePred66 Z :=
  ⟨⟨J, h⟩, fun _ _ e => h fun n hn => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 e n (Finset.disjoint_right.1 hd hn)⟩

theorem convex_measure_eq_of_disjoint_lem_34 {I J : Finset CombinatoricsGraphNs16} (hd : Disjoint I J) : IsTensorLiouvilleLtPred I = coreArithmeticDef_826 J ⊓ IsTensorLiouvilleLtPred (I ∪ J) := by
  refine le_antisymm (le_inf ?_ (CombinatoricsGraphNs422.combinatorics_graph_le_lem_794 Finset.subset_union_left)) ?_
  · exact fun _ _ e => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 e n (Finset.disjoint_right.1 hd hn)
  · rw [← Finset.union_sdiff_cancel_left hd]
    simpa using CombinatoricsGraphNs422.combinatorics_graph_le_lem_2668 (I := I) (I' := I ∪ J)

theorem convex_measure_eq_of_disjoint_lem_2 [Fintype Γ] {I J : Finset CombinatoricsGraphNs16} (hd : Disjoint I J) {X Y : towerBound → Γ}
    (hX : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is X) (hY : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is Y) (h_step_hyp_17554 : MatrixLinearNs1134 X) (h_step_hyp_18576 : MatrixLinearNs1134 Y) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Y = X ∧ (IsTensorLiouvilleLtPred J).move g.1 = IsTensorLiouvilleLtPred I := by
  have dX := card_eq_lem_652 hX
  have detDef_12 := card_eq_lem_652 hY
  have ind := convex_measure_prop_of_disjoint_lem_2 dX detDef_12 hd
  obtain ⟨g, core_arithmetic_eq_lem_22754, hg⟩ := conj (Finset.union_comm J I ▸ convex_measure_prop_lem_56 detDef_12 dX) (convex_measure_prop_lem_56 dX detDef_12)
    (convex_measure_prop_lem_172 ind.symm ind (core_arithmetic_eq_lem_17486 h_step_hyp_18576 h_step_hyp_17554) (core_arithmetic_eq_lem_17486 h_step_hyp_17554 h_step_hyp_18576))
  have hXY : convex_measure_eq_lem_1760 g X = Y := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), ?_⟩
  rw [convex_measure_eq_of_disjoint_lem_34 hd.symm, ConvexMeasureNs106.convex_measure_eq_lem_182, Finset.union_comm J I, core_arithmetic_eq_lem_22754.convex_measure_eq_lem_6970.2, ← convex_measure_iff_lem_158.1 hX, ← convex_measure_eq_lem_5010, hXY,
    convex_measure_iff_lem_158.1 hY, ← convex_measure_eq_of_disjoint_lem_34 hd]

theorem convex_measure_eq_lem_752 [Fintype Γ] {B B' : WittSubspaceNs122} {X Y : towerBound → Γ} (hX : B.Is X) (hY : B'.Is Y) (h_step_hyp_17554 : MatrixLinearNs1134 X)
    (h_step_hyp_18576 : MatrixLinearNs1134 Y) : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Y = X ∧ (B'.move g).polynomial_rings_iff_lem_290 = B.polynomial_rings_iff_lem_290 := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, J, hd, submoduleDef_44, hE⟩ := disjoint_exists_lem_62 Γ (B.I ∪ B'.I)
  rw [Finset.disjoint_union_left] at hd
  obtain ⟨g, hg, cg⟩ := convex_measure_eq_of_disjoint_lem_2 hd.1 (disjoint_eq_lem_70 B ▸ convex_measure_eq_lem_5722 hX B.g⁻¹) hE (h_step_hyp_17554.convex_measure_eq_lem_1760 _) submoduleDef_44
  obtain ⟨k, hk, coreArithmeticDef_926⟩ := convex_measure_eq_of_disjoint_lem_2 hd.2.symm hE (disjoint_eq_lem_70 B' ▸ convex_measure_eq_lem_5722 hY B'.g⁻¹) submoduleDef_44 (h_step_hyp_18576.convex_measure_eq_lem_1760 _)
  refine ⟨B.g * (g * (k * B'.g⁻¹)), ?_, ?_⟩
  · rw [witt_subspace_eq_lem_1874, witt_subspace_eq_lem_1874, witt_subspace_eq_lem_1874, hk, hg, convex_measure_eq_lem_930]
  · change ConvexMeasureNs106.move B.g.1 (ConvexMeasureNs106.move g.1 (ConvexMeasureNs106.move k.1 (B'.move B'.g⁻¹).polynomial_rings_iff_lem_290)) = _
    rw [disjoint_eq_lem_70]
    exact congrArg (ConvexMeasureNs106.move B.g.1) ((congrArg (ConvexMeasureNs106.move g.1) coreArithmeticDef_926).trans cg)

theorem convex_measure_eq_lem_2564 (I J : Finset CombinatoricsGraphNs16) : coreArithmeticDef_826 (I ∪ J) = coreArithmeticDef_826 I ⊓ coreArithmeticDef_826 J :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, Finset.forall_mem_union]
end CombinatoricsGraphNs104

theorem Indep.core_arithmetic_ne_zero_lem_424 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') : ∃ B : WittSubspaceNs122, B.IsConvexMeasureLePred136 Z ∧ B.IsConvexMeasureLePred66 Z' := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨k, J, hd, matrix_eq_zero_lem_168⟩ := CombinatoricsGraphNs104.disjoint_exists_lem_28 h.2.1 I
  have ind := convex_measure_prop_of_disjoint_lem_2 hI matrix_eq_zero_lem_168 hd
  obtain ⟨g, hg, hg'⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (ind.1.mvpoly_poly_eq_lem_28 ind.2.1) (h.1.mvpoly_poly_eq_lem_28 h.2.1)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 ind h (fun _ => rfl) (CombinatoricsGraphNs104.convex_measure_eq_lem_6550 h.2.1 k))
  have on : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).IsConvexMeasureLePred136 Z := convex_measure_iff_lem_274.1 hI
  exact ⟨(WittSubspaceNs122.core_arithmetic_le_lem_6 I).move g, hg ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_2792 on g, hg' ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_7504 (CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_6 hd matrix_eq_zero_lem_168) g⟩

theorem MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z) :
    ∃ B : WittSubspaceNs122, B.Is E ∧ B.IsConvexMeasureLePred66 Z := by
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, matrix_eq_zero_lem_168⟩ := disjoint_exists_lem_62 Γ I
  have ind := convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.card_eq_lem_652 matrix_eq_zero_lem_168) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (ind.1.mvpoly_poly_eq_lem_28 ind.2.1) (h.1.mvpoly_poly_eq_lem_28 h.2.1)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 ind h (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 u₀ hE) fun _ => rfl)
  exact ⟨(WittSubspaceNs122.core_arithmetic_le_lem_6 J).move g, hg ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_5722 matrix_eq_zero_lem_168 g, hg' ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_7504 (CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_6 hd.symm hI) g⟩

theorem WittSubspaceNs122.supp_abs_exists_lem [Fintype Γ] [Fintype Δ] {B : WittSubspaceNs122} {E : towerBound → Γ} {E' : towerBound → Δ} (h : B.Is (mvpoly_poly_eq_lem_28 E E'))
    (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : ∃ B₁ B₂, B.MatrixLinearNs30 B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, h_step_hyp_18576, hY⟩ := disjoint_exists_lem_62 Γ ∅
  obtain ⟨Y', J', hd, h_step_hyp_9652, hY'⟩ := disjoint_exists_lem_62 Δ J
  have h_eq_hyp_3714 : (WittSubspaceNs122.core_arithmetic_le_lem_6 (J ∪ J')).Is (mvpoly_poly_eq_lem_28 Y Y') := by
    rw [CombinatoricsGraphNs104.convex_measure_iff_lem_158, CombinatoricsGraphNs104.convex_measure_eq_lem_2564, ← CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 hY, ← CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 hY']
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, polynomial_rings_iff_lem_290⟩ := CombinatoricsGraphNs104.convex_measure_eq_lem_752 h h_eq_hyp_3714 hu
    (convex_measure_iff_lem_102.2 ⟨h_step_hyp_18576, h_step_hyp_9652, convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.card_eq_lem_652 hY) (CombinatoricsGraphNs104.card_eq_lem_652 hY') hd⟩)
  have e : convex_measure_eq_lem_1760 g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e' : convex_measure_eq_lem_1760 g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_5722 h_eq_hyp_3714 g), polynomial_rings_iff_lem_290.symm⟩,
    e ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_5722 hY g, e' ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_5722 hY' g⟩

theorem WittSubspaceNs122.Is.core_arithmetic_eq_lem_236 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) : Loc Z :=
  ((CombinatoricsGraphNs104.convex_measure_eq_lem_7544 B.I).convex_measure_eq_lem_1760 B.g).convex_measure_eq_lem_7476 fun _ _ e => Eq.ge h e

theorem convex_measure_lt_lem_230 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (WittSubspaceNs122.core_arithmetic_le_lem_6 {val_iff_lem_8 q l}).Is (artinGaloisDef_50 q l) := by
  have lt : ∀ ω : towerBound, (ω (val_iff_lem_8 q l) : ℕ) < q := fun ω => (ω (val_iff_lem_8 q l)).2.trans_eq (Nat.sub_add_cancel hq)
  refine CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 (Setoid.ext fun ω ω' => ?_)
  rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, Setoid.ker_def, artinGaloisDef_50, artinGaloisDef_50, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
    Nat.mod_eq_of_lt (lt ω'), Fin.val_inj]
  simp

theorem convex_measure_eq_lem_5760 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    MatrixLinearNs1134 fun ω α => artinGaloisDef_50 q (i α) ω :=
  convex_measure_iff_lem_316.2 ⟨fun _ => CombinatoricsGraphNs104.convex_measure_prop_of_card_lem_18 (convex_measure_lt_lem_230 hq _) ((CombinatoricsGraphNs104.disjoint_card_exists_lem_2 hq _).trans (ZMod.card q).symm),
    CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 (fun α => CombinatoricsGraphNs104.card_eq_lem_652 (convex_measure_lt_lem_230 hq (i α))) fun _ _ ne =>
      Finset.disjoint_singleton.2 fun e => ne (i.injective (congrArg Prod.snd e))⟩

theorem WittSubspaceNs122.convex_measure_eq_of_zmod_lem_86 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {B : WittSubspaceNs122}
    {E : σ → towerBound → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : MatrixLinearNs1134 fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : convexMeasureDef_312, (∀ α, convex_measure_eq_lem_1760 g (artinGaloisDef_50 q (i α)) = E α) ∧
      (WittSubspaceNs122.mk g (Finset.univ.image fun α => val_iff_lem_8 q (i α))).polynomial_rings_iff_lem_290 = B.polynomial_rings_iff_lem_290 := by
  have names : (WittSubspaceNs122.core_arithmetic_le_lem_6 (Finset.univ.image fun α => val_iff_lem_8 q (i α))).Is fun ω α => artinGaloisDef_50 q (i α) ω := by
    refine CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 (Setoid.ext fun ω ω' => ?_)
    rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, Finset.forall_mem_image, Setoid.ker_def, funext_iff]
    refine forall_congr' fun α => ?_
    have := Setoid.ext_iff.1 (CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 (convex_measure_lt_lem_230 hq (i α))) ω ω'
    rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488] at this
    simpa using this
  obtain ⟨g, hg, polynomial_rings_iff_lem_290⟩ := CombinatoricsGraphNs104.convex_measure_eq_lem_752 hB names hE (convex_measure_eq_lem_5760 hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, polynomial_rings_iff_lem_290⟩

end PlacedTensorLiouville.MatrixLinearNs370

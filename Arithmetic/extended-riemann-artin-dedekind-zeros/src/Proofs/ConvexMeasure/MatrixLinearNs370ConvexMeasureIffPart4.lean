module

public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2

import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

variable {Γ Δ Θ : Type}

namespace CombinatoricsGraphNs104

theorem convex_measure_iff_lem_158 {J : Finset CombinatoricsGraphNs16} {E : towerBound → Γ} :
    (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is E ↔ Setoid.ker E = coreArithmeticDef_826 J := Iff.rfl

theorem card_eq_lem_652 {J : Finset CombinatoricsGraphNs16} {E : towerBound → Γ} (h : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is E) : DependsOn E
    (J : Set CombinatoricsGraphNs16) := by
  intro x y hxy
  have det_exists_lem_30 : (coreArithmeticDef_826 J) x y := funext fun n : J => hxy n n.2
  rwa [← convex_measure_iff_lem_158.mp h] at det_exists_lem_30

theorem convex_measure_prop_of_card_lem_18 [Fintype Γ] {J : Finset CombinatoricsGraphNs16} {E : towerBound → Γ} (h : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is E)
    (card : Fintype.card (ConvexMeasureStruct130 J) = Fintype.card Γ) : MatrixLinearNs1134 E := by
  let f : ConvexMeasureStruct130 J → Γ := fun x => E (extend_2 J x)
  have hf : Function.Injective f := fun x y hxy => by
    have h_step_hyp_51326 : IsPrimeLePred116 J (extend_2 J x) = IsPrimeLePred116 J (extend_2 J y) := (convex_measure_iff_lem_158.mp h ▸ hxy : coreArithmeticDef_826 J _ _)
    rwa [convex_measure_eq_lem_3582, convex_measure_eq_lem_3582] at h_step_hyp_51326
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, card⟩)
  have h_zmod_eq_hyp_14 : E = fun ω => e (IsPrimeLePred116 J ω) := funext fun ω => (convex_measure_eq_lem_7540 (card_eq_lem_652 h) ω).symm
  exact h_zmod_eq_hyp_14 ▸ convex_measure_eq_lem_4042 (discr_measurable_eq_lem J) e

theorem disjoint_card_exists_lem_2 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (ConvexMeasureStruct130 {val_iff_lem_8 q l}) = q := by
  simp; exact Nat.sub_add_cancel hq

theorem disjoint_card_eq_lem (I : Finset CombinatoricsGraphNs16) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset CombinatoricsGraphNs16, Disjoint I J ∧ Fintype.card (ConvexMeasureStruct130 J) = q := by
  rcases Nat.lt_or_ge q 2 with h | h
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp; omega⟩
  · exact ⟨{val_iff_lem_8 q ((I.image Prod.snd).sup id + 1)}, Finset.disjoint_singleton_right.mpr fun hmem =>
      Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hmem)),
      disjoint_card_exists_lem_2 h _⟩

end CombinatoricsGraphNs104

theorem disjoint_exists_lem_62 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset CombinatoricsGraphNs16) :
    ∃ (E : towerBound → Γ) (J : Finset CombinatoricsGraphNs16), Disjoint I J ∧ MatrixLinearNs1134 E ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is E := by
  obtain ⟨J, hIJ, hcard⟩ := CombinatoricsGraphNs104.disjoint_card_eq_lem I (Fintype.card_pos (α := Γ))
  let e : CombinatoricsGraphNs104.ConvexMeasureStruct130 J ≃ Γ := Fintype.equivOfCardEq hcard
  have his : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is fun ω => e (IsPrimeLePred116 J ω) :=
    CombinatoricsGraphNs104.convex_measure_iff_lem_158.mpr (by ext x y; exact e.injective.eq_iff)
  exact ⟨_, J, hIJ, CombinatoricsGraphNs104.convex_measure_prop_of_card_lem_18 his hcard, his⟩

theorem sum_eq_zero_of_submodule_card_lem (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : towerBound → Δ} (h : Loc Z) :
    ∃ E : towerBound → Γ, MatrixLinearNs1134 E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, J, hIJ, hunif, his⟩ := disjoint_exists_lem_62 Γ I
  exact ⟨E, hunif, convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.card_eq_lem_652 his) hI hIJ.symm⟩

namespace CombinatoricsGraphNs104

theorem convex_measure_eq_lem_1326 {X : Type} [Fintype X]
    (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun x : {x // p x} => q x) * ComplexAnalyticNs196.card_abs_prod_le_lem p = ComplexAnalyticNs196.card_abs_prod_le_lem fun x => q x ∧ p x := by
  classical
  have hpos := (Fintype.card_pos (α := { x // p x })).ne'
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p q).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))]
  field_simp

private theorem convex_measure_eq_lem_3052 {Z : towerBound → Δ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16))
    (P : Δ → Prop) :
    card_abs_prod_le_lem (fun ω => P (Z ω)) = ComplexAnalyticNs196.card_abs_prod_le_lem fun x : ConvexMeasureStruct130 I => P (Z (extend_2 I x)) := by
  rw [abs_eq_lem_698 fun ω ω' hh => congrArg P (h hh)]; unfold convexMeasureDef_588; congr 1

private theorem convex_measure_iff_lem_196 {p : CombinatoricsGraphNs16 → Prop} {ω ω' : towerBound} :
    Setoid.ker (fun (ω : towerBound) (n : {n // p n}) => ω n) ω ω' ↔ ∀ n, p n → ω n = ω' n :=
  Setoid.ker_def.trans (funext_iff.trans ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩)

theorem convex_measure_ne_lem_80 {Z' : towerBound → Δ} {E : towerBound → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset CombinatoricsGraphNs16) :
    ∃ (φ : Set.range E → towerBound → Δ) (J : Finset CombinatoricsGraphNs16), Disjoint I J ∧
        (∀ e, DependsOn (φ e) (J : Set CombinatoricsGraphNs16)) ∧
      ∀ e z, card_abs_prod_le_lem (fun ω => φ e ω = z) * card_abs_prod_le_lem (fun ω => E ω = e) = card_abs_prod_le_lem fun ω => Z' ω = z ∧ E ω = e := by
  classical
  have : Fintype (Set.range E) := (Loc.convex_measure_eq_lem_52 hE).fintype
  obtain ⟨K, hK⟩ := Loc.mvpoly_poly_eq_lem_28 h' hE
  have h_step_hyp_9670 : DependsOn E (K : Set CombinatoricsGraphNs16) := fun _ _ h => congrArg Prod.snd (hK h)
  have _ : ∀ e : Set.range E, Nonempty {x : ConvexMeasureStruct130 K // E (extend_2 K x) = e} :=
    fun ⟨_, ω, he⟩ => ⟨⟨IsPrimeLePred116 K ω, (convex_measure_eq_lem_7540 h_step_hyp_9670 ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, h_eq_hyp_6846⟩ := disjoint_exists_lem_62
    ((e : Set.range E) → {x : ConvexMeasureStruct130 K // E (extend_2 K x) = e}) I
  refine ⟨fun e ω => Z' (extend_2 K (T ω e).1), J, hIJ, fun e ω ω' h => congrArg
    (fun t => Z' (extend_2 K (t e).1)) (card_eq_lem_652 h_eq_hyp_6846 h), fun e z => ?_⟩
  rw [convex_measure_eq_lem_1192 (((convex_measure_iff_lem_316 (E := fun α ω => T ω α)).1 hT).1 e)
      (fun x => Z' (extend_2 K x.1) = z),
    convex_measure_eq_lem_3052 h_step_hyp_9670 (· = e.1), convex_measure_eq_lem_3052 (Z := mvpoly_poly_eq_lem_28 Z' E) hK (fun c => c.1 = z ∧ c.2 = e.1)]
  convert convex_measure_eq_lem_1326 (fun x => E (extend_2 K x) = e.1) (fun x => Z' (extend_2 K x) = z) using 2

end CombinatoricsGraphNs104

theorem ConvexMeasureNs2060.convex_measure_eq_lem_6604 {Z : towerBound → Γ} {Z' : towerBound → Δ} {E : towerBound → Θ} (h : ConvexMeasureNs2060 Z Z' E)
    (hE : IsConvexMeasureEqPred184 E Z)
    {I : Finset CombinatoricsGraphNs16} (hI : DependsOn Z (I : Set CombinatoricsGraphNs16)) : ∃ (g : convexMeasureDef_312) (I₁ : Finset CombinatoricsGraphNs16),
        Disjoint I I₁ ∧
      convex_measure_eq_lem_1760 g Z = Z ∧ IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g Z') (mvpoly_poly_eq_lem_28 E (IsPrimeLePred116 I₁)) := by
  obtain ⟨IsConvexMeasureExistsPred82, hZ', h_exp_le_hyp_114, h_diff_on_diff_eventually_hyp⟩ := h
  obtain ⟨φ, J, hIJ, h_step_hyp_11270, hφ⟩ := CombinatoricsGraphNs104.convex_measure_ne_lem_80 hZ' h_exp_le_hyp_114 I
  let Y : towerBound → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : IsConvexMeasureEqPred184 Y (mvpoly_poly_eq_lem_28 E (IsPrimeLePred116 J)) := fun ω ω' h => by
    have he : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst h)
    exact (congrArg (φ · ω) he).trans (h_step_hyp_11270 _ fun n hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩)
  suffices h_step_hyp_28838 : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 Z Z') (mvpoly_poly_eq_lem_28 Z Y) by
    obtain ⟨g, hg, hg'⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (Loc.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82 hZ')
      (Loc.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82 (Loc.convex_measure_eq_lem_7476 (Loc.mvpoly_poly_eq_lem_28 h_exp_le_hyp_114 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)) hY)) h_step_hyp_28838
    exact ⟨g, J, hIJ, hg, hg' ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨h_step_hyp_41136, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω h => ha ⟨ω, congrArg Prod.fst h⟩,
      CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω h => ha ⟨ω, congrArg Prod.fst h⟩]
  set e : Set.range E := ⟨E h_step_hyp_41136, h_step_hyp_41136, rfl⟩
  have h_diff_on_diff_hyp_14 : ∀ ω, Z ω = Z h_step_hyp_41136 → Y ω = φ e ω :=
    fun ω h => congrArg (φ · ω) (Subtype.ext (hE ω h_step_hyp_41136 h) : (⟨E ω, ω, rfl⟩ : Set.range E) = e)
  have hleft : (card_abs_prod_le_lem fun ω => mvpoly_poly_eq_lem_28 Z Z' ω = (Z h_step_hyp_41136, z)) =
      card_abs_prod_le_lem fun ω => Z ω = Z h_step_hyp_41136 ∧ Z' ω = z ∧ E ω = E h_step_hyp_41136 := CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω =>
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h, hE ω h_step_hyp_41136 (congrArg Prod.fst h)⟩,
      fun h => Prod.ext h.1 h.2.1⟩
  have hright : (card_abs_prod_le_lem fun ω => mvpoly_poly_eq_lem_28 Z Y ω = (Z h_step_hyp_41136, z)) =
      (card_abs_prod_le_lem fun ω => Z ω = Z h_step_hyp_41136) * card_abs_prod_le_lem fun ω => φ e ω = z := by
    rw [← CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_32 (A := fun ω => Z ω = Z h_step_hyp_41136)
      (fun ω ω' h => congrArg (· = Z h_step_hyp_41136) (hI h)) (fun ω ω' h => congrArg (· = z) (h_step_hyp_11270 _ h)) hIJ]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ⟨fun h => ⟨congrArg Prod.fst h,
      (h_diff_on_diff_hyp_14 ω (congrArg Prod.fst h)).symm.trans (congrArg Prod.snd h)⟩,
        fun h => Prod.ext h.1 ((h_diff_on_diff_hyp_14 ω h.1).trans h.2)⟩
  have h_step_hyp_29334 : (card_abs_prod_le_lem fun ω => Z ω = Z h_step_hyp_41136) = card_abs_prod_le_lem fun ω => Z ω = Z h_step_hyp_41136 ∧ E ω = E h_step_hyp_41136 :=
    CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ⟨fun h => ⟨h, hE ω h_step_hyp_41136 h⟩, And.left⟩
  rw [hleft, hright, h_step_hyp_29334]
  refine mul_right_cancel₀ (?_ : 0 < card_abs_prod_le_lem fun ω => E ω = E h_step_hyp_41136).ne' ?_
  · exact CombinatoricsGraphNs104.card_lt_lem_44 (Loc.comp h_exp_le_hyp_114 (· = E h_step_hyp_41136)) rfl
  rw [h_diff_on_diff_eventually_hyp, ← hφ e z, mul_assoc]

namespace CombinatoricsGraphNs104

theorem convex_measure_eq_lem_5722 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) (g : convexMeasureDef_312) : (B.move g).Is (convex_measure_eq_lem_1760 g Z) :=
  (convex_measure_eq_lem_5010 g Z).trans (congrArg _ h)

theorem convex_measure_eq_lem_2792 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.IsConvexMeasureLePred136 Z) (g : convexMeasureDef_312) : (B.move g).IsConvexMeasureLePred136 (convex_measure_eq_lem_1760 g Z) :=
  ((ConvexMeasureNs106.convex_measure_iff_lem_210 g.1).2 h).trans_eq (convex_measure_eq_lem_5010 g Z).symm

theorem convex_measure_eq_lem_7504 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.IsConvexMeasureLePred66 Z) (g : convexMeasureDef_312) :
    (B.move g).IsConvexMeasureLePred66 (convex_measure_eq_lem_1760 g Z) :=
  ⟨Loc.convex_measure_eq_lem_1760 h.1 g, ((ConvexMeasureNs106.convex_measure_iff_lem_210 g.1).2 h.2).trans_eq (convex_measure_eq_lem_5010 g Z).symm⟩

theorem disjoint_eq_lem_70 (B : WittSubspaceNs122) : B.move B.g⁻¹ = WittSubspaceNs122.core_arithmetic_le_lem_6 B.I :=
  congrArg (fun g => (⟨g, B.I⟩ : WittSubspaceNs122)) (inv_mul_cancel B.g)

theorem convex_measure_prop_of_disjoint_lem_6 {I J : Finset CombinatoricsGraphNs16} (hd : Disjoint I J) {Z : towerBound → Γ}
    (h : DependsOn Z (J : Set CombinatoricsGraphNs16)) :
    (WittSubspaceNs122.core_arithmetic_le_lem_6 I).IsConvexMeasureLePred66 Z :=
  ⟨⟨J, h⟩, fun {_ _} h' => Setoid.ker_def.2 (h fun n hn =>
    convex_measure_iff_lem_196.1 h' n (Finset.disjoint_right.1 hd hn))⟩

theorem convex_measure_eq_of_disjoint_lem_34 {I J : Finset CombinatoricsGraphNs16} (hd : Disjoint I J) : IsTensorLiouvilleLtPred I = coreArithmeticDef_826 J ⊓ IsTensorLiouvilleLtPred (I ∪ J) := by
  ext ω ω'
  unfold IsTensorLiouvilleLtPred coreArithmeticDef_826
  rw [Setoid.inf_iff_and, convex_measure_iff_lem_196, convex_measure_iff_lem_196, convex_measure_iff_lem_196]
  refine ⟨fun h => ⟨fun n hn => h n (Finset.disjoint_right.1 hd hn),
    fun n hn => h n fun hI => hn (Finset.mem_union_left J hI)⟩, fun ⟨matrix_eq_zero_lem_168, hIJ'⟩ n hn => ?_⟩
  exact if h_mem_hyp_1250 : n ∈ J then matrix_eq_zero_lem_168 n h_mem_hyp_1250 else hIJ' n (Finset.notMem_union.2 ⟨hn, h_mem_hyp_1250⟩)

private theorem convex_measure_eq_lem_2012 {Γ : Type} (Z : towerBound → Γ) : Nonempty Γ :=
  ⟨Z fun n => ⟨0, lt_of_lt_of_le two_pos (ConvexMeasureTypeclass.two_le n)⟩⟩

private theorem combinatorics_graph_eq_lem_1886 {g : Equiv.Perm towerBound} {K : Finset CombinatoricsGraphNs16} (hg : Renaming g K) :
    ConvexMeasureNs106.move g (IsTensorLiouvilleLtPred K) = IsTensorLiouvilleLtPred K := by
  have e ω : IsTensorLiouvilleLtPred K ω (g.symm ω) := by simpa using hg.1 (g.symm ω)
  exact Setoid.ext fun ω ω' => ⟨fun h => ((e ω).trans h).trans ((IsTensorLiouvilleLtPred K).symm' (e ω')),
    fun h => ((IsTensorLiouvilleLtPred K).symm' (e ω)).trans (h.trans (e ω'))⟩

private theorem convex_measure_prop_lem_1814 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) : (WittSubspaceNs122.core_arithmetic_le_lem_6 B.I).Is
    (convex_measure_eq_lem_1760 B.g⁻¹ Z) := by
  simpa [disjoint_eq_lem_70] using convex_measure_eq_lem_5722 h B.g⁻¹

theorem convex_measure_eq_of_disjoint_lem_2 [Fintype Γ] {I J : Finset CombinatoricsGraphNs16} (hd : Disjoint I J) {X Y : towerBound → Γ}
    (hX : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is X) (hY : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is Y) (h_step_hyp_17554 : MatrixLinearNs1134 X) (h_step_hyp_18576 : MatrixLinearNs1134 Y) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Y = X ∧ (IsTensorLiouvilleLtPred J).move g.1 = IsTensorLiouvilleLtPred I := by
  obtain ⟨dX, detDef_12⟩ := And.intro (card_eq_lem_652 hX) (card_eq_lem_652 hY)
  obtain ⟨g, hg, e⟩ := conj (convex_measure_prop_lem_56 detDef_12 dX)
    ((convex_measure_prop_lem_56 dX detDef_12).mono (Finset.coe_subset.2 (Finset.union_comm I J).le))
    (convex_measure_prop_lem_172 (convex_measure_prop_of_disjoint_lem_2 detDef_12 dX hd.symm) (convex_measure_prop_of_disjoint_lem_2 dX detDef_12 hd)
      (core_arithmetic_eq_lem_17486 h_step_hyp_18576 h_step_hyp_17554) (core_arithmetic_eq_lem_17486 h_step_hyp_17554 h_step_hyp_18576))
  have zmodDef_180 : convex_measure_eq_lem_1760 g X = Y := funext fun ω => congrArg Prod.snd (congrFun e ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun e ω), ?_⟩
  rw [convex_measure_eq_of_disjoint_lem_34 hd.symm, show ∀ A B : ConvexMeasureNs106 CombinatoricsGraphNs16, ConvexMeasureNs106.move (↑g) (A ⊓ B) =
    ConvexMeasureNs106.move ↑g A ⊓ ConvexMeasureNs106.move ↑g B from fun _ _ => Setoid.ext fun _ _ => Iff.rfl,
    ← convex_measure_iff_lem_158.1 hX, ← convex_measure_eq_lem_5010, zmodDef_180, convex_measure_iff_lem_158.1 hY, combinatorics_graph_eq_lem_1886 hg, Finset.union_comm J I,
    ← convex_measure_eq_of_disjoint_lem_34 hd]

theorem convex_measure_eq_lem_752 [Fintype Γ] {B B' : WittSubspaceNs122} {X Y : towerBound → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (h_step_hyp_17554 : MatrixLinearNs1134 X)
    (h_step_hyp_18576 : MatrixLinearNs1134 Y) : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Y = X ∧ (B'.move g).polynomial_rings_iff_lem_290 = B.polynomial_rings_iff_lem_290 := by
  have := CombinatoricsGraphNs104.convex_measure_eq_lem_2012 X
  obtain ⟨E, K, hK, submoduleDef_44, hE⟩ := disjoint_exists_lem_62 Γ (B.I ∪ B'.I)
  obtain ⟨g₁, e₁, c₁⟩ := convex_measure_eq_of_disjoint_lem_2 (Finset.disjoint_union_left.1 hK).2.symm
    hE (convex_measure_prop_lem_1814 hY) submoduleDef_44 (MatrixLinearNs1134.convex_measure_eq_lem_1760 h_step_hyp_18576 B'.g⁻¹)
  obtain ⟨g₂, e₂, c₂⟩ := convex_measure_eq_of_disjoint_lem_2 (Finset.disjoint_union_left.1 hK).1
    (convex_measure_prop_lem_1814 hX) hE (MatrixLinearNs1134.convex_measure_eq_lem_1760 h_step_hyp_17554 B.g⁻¹) submoduleDef_44
  refine ⟨B.g * g₂ * g₁ * B'.g⁻¹, ?_, ?_⟩
  · simp only [witt_subspace_eq_lem_1874, e₁, e₂, convex_measure_eq_lem_930]
  · change ConvexMeasureNs106.move (↑(B.g * g₂ * g₁ * B'.g⁻¹ * B'.g)) (IsTensorLiouvilleLtPred B'.I) = ConvexMeasureNs106.move (↑B.g) (IsTensorLiouvilleLtPred B.I)
    rw [inv_mul_cancel_right, ← c₂, ← c₁]; rfl

theorem convex_measure_eq_lem_2564 (I J : Finset CombinatoricsGraphNs16) : coreArithmeticDef_826 (I ∪ J) = coreArithmeticDef_826 I ⊓ coreArithmeticDef_826 J := by
  ext ω ω'
  unfold coreArithmeticDef_826
  simp only [Setoid.inf_iff_and, Setoid.ker_def, funext_iff, Subtype.forall, Finset.mem_union,
    or_imp, forall_and]

end CombinatoricsGraphNs104

theorem Indep.core_arithmetic_ne_zero_lem_424 {Z : towerBound → Γ} {Z' : towerBound → Δ}
    (h : Indep Z Z') : ∃ B : WittSubspaceNs122, B.IsConvexMeasureLePred136 Z ∧ B.IsConvexMeasureLePred66 Z' := by
  obtain ⟨IsConvexMeasureExistsPred82, hZ', -⟩ := id h
  obtain ⟨g₁, I₁, -, h₁⟩ := CombinatoricsGraphNs104.disjoint_exists_lem_28 IsConvexMeasureExistsPred82 ∅
  obtain ⟨g₂, I₂, hI, h₂⟩ := CombinatoricsGraphNs104.disjoint_exists_lem_28 hZ' I₁
  have hi := convex_measure_prop_of_disjoint_lem_2 h₁ h₂ hI
  obtain ⟨g, e₁, e₂⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (Loc.mvpoly_poly_eq_lem_28 hi.1 hi.2.1) (Loc.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82 hZ')
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 hi h (CombinatoricsGraphNs104.convex_measure_eq_lem_6550 IsConvexMeasureExistsPred82 g₁)
      (CombinatoricsGraphNs104.convex_measure_eq_lem_6550 hZ' g₂))
  have h_mem_hyp_1824 : (WittSubspaceNs122.core_arithmetic_le_lem_6 I₁).IsConvexMeasureLePred136 (MatrixLinearNs370.convex_measure_eq_lem_1760 g₁ Z) := fun _ _ hω => h₁ fun i hi =>
      congrFun hω ⟨i, hi⟩
  exact ⟨WittSubspaceNs122.move g (WittSubspaceNs122.core_arithmetic_le_lem_6 I₁), e₁ ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_2792 h_mem_hyp_1824 g,
    e₂ ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_7504 (CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_6 hI h₂) g⟩

theorem MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z) :
    ∃ B : WittSubspaceNs122, B.Is E ∧ B.IsConvexMeasureLePred66 Z := by
  obtain ⟨h_step_hyp_4140, ⟨I, hI⟩, -⟩ := id h
  have := CombinatoricsGraphNs104.convex_measure_eq_lem_2012 E
  obtain ⟨E₀, J, hIJ, h_step_hyp_40588, matrix_eq_zero_lem_168⟩ := disjoint_exists_lem_62 Γ I
  have artinGaloisDef_1498 := CombinatoricsGraphNs104.card_eq_lem_652 matrix_eq_zero_lem_168
  obtain ⟨g, e₁, e₂⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (Loc.mvpoly_poly_eq_lem_28 ⟨J, artinGaloisDef_1498⟩ ⟨I, hI⟩) (Loc.mvpoly_poly_eq_lem_28 h_step_hyp_4140 ⟨I, hI⟩)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 (convex_measure_prop_of_disjoint_lem_2 artinGaloisDef_1498 hI hIJ.symm) h
      (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h_step_hyp_40588 hE) fun _ => rfl)
  exact ⟨WittSubspaceNs122.move g (WittSubspaceNs122.core_arithmetic_le_lem_6 J), e₁ ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_5722 matrix_eq_zero_lem_168 g,
    e₂ ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_7504 (CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_6 hIJ.symm hI) g⟩

theorem WittSubspaceNs122.supp_abs_exists_lem [Fintype Γ] [Fintype Δ] {B : WittSubspaceNs122} {E : towerBound → Γ} {E' : towerBound → Δ}
    (h : B.Is (mvpoly_poly_eq_lem_28 E E'))
    (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : ∃ B₁ B₂, B.MatrixLinearNs30 B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  obtain ⟨_, _⟩ : Nonempty Γ ∧ Nonempty Δ :=
      ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_2012 E, CombinatoricsGraphNs104.convex_measure_eq_lem_2012 E'⟩
  obtain ⟨E₁, J₁, -, u₁, h₁⟩ := disjoint_exists_lem_62 Γ ∅
  obtain ⟨E₂, J₂, matrix_eq_zero_lem_168, tensorLiouvilleDef_56, h₂⟩ := disjoint_exists_lem_62 Δ J₁
  have h₁₂ : (WittSubspaceNs122.core_arithmetic_le_lem_6 (J₁ ∪ J₂)).Is (mvpoly_poly_eq_lem_28 E₁ E₂) := by
    rw [CombinatoricsGraphNs104.convex_measure_iff_lem_158, CombinatoricsGraphNs104.convex_measure_eq_lem_2564,
      ← CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 h₁, ← CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 h₂]
    exact Setoid.ext fun _ _ => Prod.ext_iff
  have u₁₂ := convex_measure_iff_lem_102.2 ⟨u₁, tensorLiouvilleDef_56, convex_measure_prop_of_disjoint_lem_2
    (CombinatoricsGraphNs104.card_eq_lem_652 h₁) (CombinatoricsGraphNs104.card_eq_lem_652 h₂) matrix_eq_zero_lem_168⟩
  obtain ⟨g, e, c⟩ := CombinatoricsGraphNs104.convex_measure_eq_lem_752 h h₁₂ hu u₁₂
  have e₁ : convex_measure_eq_lem_1760 g E₁ = E := funext fun ω => congrArg Prod.fst (congrFun e ω)
  have e₂ : convex_measure_eq_lem_1760 g E₂ = E' := funext fun ω => congrArg Prod.snd (congrFun e ω)
  exact ⟨_, _, ⟨g * 1, J₁, J₂, matrix_eq_zero_lem_168, rfl, rfl, rfl, rfl,
    h ▸ e ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_5722 h₁₂ g, c.symm⟩,
    e₁ ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_5722 h₁ g, e₂ ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_5722 h₂ g⟩

theorem WittSubspaceNs122.Is.core_arithmetic_eq_lem_236 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) : Loc Z := by
  rw [← CombinatoricsGraphNs104.convex_measure_eq_lem_930 B.g Z]
  exact Loc.convex_measure_eq_lem_1760 ⟨B.I, CombinatoricsGraphNs104.card_eq_lem_652 (CombinatoricsGraphNs104.convex_measure_prop_lem_1814 h)⟩ B.g

private theorem combinatorics_graph_iff_lem_296 {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : ConvexMeasureTypeclass.size (val_iff_lem_8 q k) = q :=
  show q - 2 + 2 = q by omega

theorem convex_measure_lt_lem_230 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (WittSubspaceNs122.core_arithmetic_le_lem_6 {val_iff_lem_8 q l}).Is (artinGaloisDef_50 q l) := by
  refine CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 (Setoid.ext fun ω ω' => ?_)
  unfold coreArithmeticDef_826
  simp [artinGaloisDef_50, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (combinatorics_graph_iff_lem_296 hq _)), Fin.val_inj]

private theorem convex_measure_eq_lem_2626 {q : ℕ} (hq : 2 ≤ q) {σ : Type} [Fintype σ] (i : σ ↪ ℕ) :
    (WittSubspaceNs122.core_arithmetic_le_lem_6 (Finset.univ.image fun α => val_iff_lem_8 q (i α))).Is fun ω α => artinGaloisDef_50 q (i α) ω := by
  refine CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 (Setoid.ext fun ω ω' => ?_)
  unfold coreArithmeticDef_826
  simp [artinGaloisDef_50, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (combinatorics_graph_iff_lem_296 hq _)), Fin.val_inj]

theorem convex_measure_eq_lem_5760 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    MatrixLinearNs1134 fun ω α => artinGaloisDef_50 q (i α) ω := by
  refine CombinatoricsGraphNs104.convex_measure_prop_of_card_lem_18 (convex_measure_eq_lem_2626 hq i) ?_
  simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ ConvexMeasureTypeclass.size,
    Finset.prod_image (g := fun α => val_iff_lem_8 q (i α)) fun _ _ _ _ h => i.injective (Prod.mk.inj h).2]
  simp [combinatorics_graph_iff_lem_296 hq]

theorem WittSubspaceNs122.convex_measure_eq_of_zmod_lem_86 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : WittSubspaceNs122}
    {E : σ → towerBound → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : MatrixLinearNs1134 fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : convexMeasureDef_312, (∀ α, convex_measure_eq_lem_1760 g (artinGaloisDef_50 q (i α)) = E α) ∧
      (WittSubspaceNs122.mk g (Finset.univ.image fun α => val_iff_lem_8 q (i α))).polynomial_rings_iff_lem_290 = B.polynomial_rings_iff_lem_290 := by
  obtain ⟨g, hg, hcov⟩ := CombinatoricsGraphNs104.convex_measure_eq_lem_752 hB (convex_measure_eq_lem_2626 hq i) hE
      (convex_measure_eq_lem_5760 hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, by
      simpa [WittSubspaceNs122.move, WittSubspaceNs122.core_arithmetic_le_lem_6] using hcov⟩

end PlacedTensorLiouville.MatrixLinearNs370

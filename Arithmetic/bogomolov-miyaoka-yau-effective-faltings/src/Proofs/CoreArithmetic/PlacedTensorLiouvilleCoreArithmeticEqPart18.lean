module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart3

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem ConvexMeasureNs1716.core_arithmetic_eq_lem_4864 (f : A → B) (w : ConvexMeasureNs1716 R A ι) :
    ∃ w' : ConvexMeasureNs1716 R B ι, ∀ (M : CoreArithmeticNs170.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.tensorLiouvilleDef_10 t) (hw M U)⟩

private theorem ConvexMeasureNs1716.core_arithmetic_eq_lem_21166 (w : ConvexMeasureNs1716 R A ι) (κ : Type) [Fintype κ] : ∃ w' : ConvexMeasureNs1716 R A (ι × κ),
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.coreArithmeticDef_34 fun _ : κ => w.eval U := by
  have key : ∀ s : Finset κ, ∃ w' : ConvexMeasureNs1716 R A (ι × κ), ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(ConvexMeasureNs1716.bot Unit).comap 0, fun _ _ => matrix_abs_lt_lem _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (IsCoreArithmeticExistsPred526 R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [submodule_eq_lem_2] using key Finset.univ

private theorem ConvexMeasureNs1716.core_arithmetic_eq_lem_9366 (w : ConvexMeasureNs1716 R A ι) (w' : ConvexMeasureNs1716 R A κ) : ∃ p : ConvexMeasureNs1716 R A (ι × κ),
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).convexMeasureDef_624 (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_21166.{u} w κ
  obtain ⟨b, hb⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_21166.{u} w' ι
  refine ⟨a.inf (b.comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [convexMeasureDef_624, ← ha, ← hb]
  rfl

theorem ConvexMeasureNs1716.core_arithmetic_eventually_lem_116 {I : Type*} {l : Filter I} {M : I → CoreArithmeticNs170.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, CoreArithmeticNs170.Closed2 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : ConvexMeasureNs1716 R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem ConvexMeasureNs826.core_arithmetic_prop_of_tendsto_lem_6 {I : Type*} {l : Filter I} [l.NeBot] {M : I → ConvexMeasureNs826.{u} R} {N : ConvexMeasureNs826.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 R A ι), Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M i) (w.eval (U i))) l
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := N) (w.eval V))))
    {𝒱 prop_fld_496 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, CoreArithmeticNs170.Closed2 (𝒱 i)) (c' : ∀ i, CoreArithmeticNs170.Closed2 (prop_fld_496 i))
    (h : ∀ i, (M i).Indep (𝒱 i) (prop_fld_496 i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ prop_fld_496 i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : CoreArithmeticNs170.ConvexMeasureNs104 (Set.range fun a : Subtype p => V a) ι S) (hT : CoreArithmeticNs170.ConvexMeasureNs104 (Set.range fun a : Subtype p' => V a) κ T) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := N) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T := by
  obtain ⟨w, rfl⟩ := (CoreArithmeticNs170.convex_measure_eq_lem_716 _ _).1 hS
  obtain ⟨w', rfl⟩ := (CoreArithmeticNs170.convex_measure_eq_lem_716 _ _).1 hT
  obtain ⟨s, hs⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_4864.{u} Subtype.val w
  obtain ⟨t, ht⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_4864.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_9366.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [ConvexMeasureNs1716.core_arithmetic_eventually_lem_116 c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w,
    ConvexMeasureNs1716.core_arithmetic_eventually_lem_116 c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']

end PlacedTensorLiouville

module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart7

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
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.inf v v', fun M U => by simp only [ConvexMeasureNs1716.eval, core_arithmetic_eq_lem_15176, hv']⟩
  | sup _ _ h h' =>
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.sup v v', fun M U => by simp only [ConvexMeasureNs1716.eval, core_arithmetic_eq_lem_15176, hv']⟩
  | map t _ h =>
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h
    exact ⟨.map t v, fun M U => by simp only [ConvexMeasureNs1716.eval, core_arithmetic_eq_lem_15176]⟩
  | comap t _ h =>
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h
    exact ⟨.comap t v, fun M U => by simp only [ConvexMeasureNs1716.eval, core_arithmetic_eq_lem_15176]⟩

private theorem ConvexMeasureNs1716.core_arithmetic_eq_lem_22144 {J : Type} (s : Finset J) (w : J → ConvexMeasureNs1716 R A ι) : ∃ w' : ConvexMeasureNs1716 R A ι,
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.comap 0 (.bot Unit), fun M U => by simp only [ConvexMeasureNs1716.eval, matrix_abs_lt_lem, Finset.inf_empty]⟩
  | insert j s _ h =>
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h
    exact ⟨.inf (w j) v, fun M U => by simp only [ConvexMeasureNs1716.eval, core_arithmetic_eq_lem_15176, Finset.inf_insert]⟩

private theorem ConvexMeasureNs1716.core_arithmetic_eq_lem_21166 (w : ConvexMeasureNs1716 R A ι) (κ : Type) [Fintype κ] : ∃ w' : ConvexMeasureNs1716 R A (ι × κ),
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.coreArithmeticDef_34 fun _ : κ => w.eval U := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_22144 (Finset.univ : Finset κ) fun j => .comap (IsCoreArithmeticExistsPred526 R fun i => (i, j)) w
  exact ⟨v, fun M U => by rw [core_arithmetic_eq_lem_15176, Sub.submodule_eq_lem_2]; rfl⟩

open Classical in
private theorem ConvexMeasureNs1716.core_arithmetic_eq_lem_9366 (w : ConvexMeasureNs1716 R A ι) (w' : ConvexMeasureNs1716 R A κ) : ∃ p : ConvexMeasureNs1716 R A (ι × κ),
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).convexMeasureDef_624 (w'.eval U) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_21166 w κ
  obtain ⟨v', hv'⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_21166 w' ι
  exact ⟨.inf v (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v'),
    fun M U => by rw [Sub.convexMeasureDef_624, ← core_arithmetic_eq_lem_15176, ← hv']; rfl⟩

theorem ConvexMeasureNs1716.core_arithmetic_eventually_lem_116 {I : Type*} {l : Filter I} {M : I → CoreArithmeticNs170.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, CoreArithmeticNs170.Closed2 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : ConvexMeasureNs1716 R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact Eventually.of_forall fun i => (c i).bot ι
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
  obtain ⟨w, rfl⟩ := (CoreArithmeticNs170.convex_measure_eq_lem_716 _ S).1 hS
  obtain ⟨w', rfl⟩ := (CoreArithmeticNs170.convex_measure_eq_lem_716 _ T).1 hT
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_4864 Subtype.val w
  obtain ⟨v', hv'⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_4864 Subtype.val w'
  obtain ⟨q, hq⟩ := ConvexMeasureNs1716.core_arithmetic_eq_lem_9366 v v'
  have e := ConvexMeasureNs1716.core_arithmetic_eventually_lem_116 c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w
  have e' := ConvexMeasureNs1716.core_arithmetic_eventually_lem_116 c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'
  have key : ∀ᶠ i in l, ConvexMeasureNs826.matrixLinearDef_900 (M := M i) (q.eval (U i)) = ConvexMeasureNs826.matrixLinearDef_900 (v.eval (U i)) * ConvexMeasureNs826.matrixLinearDef_900 (v'.eval (U i)) :=
    (e.and e').mono fun i hi => by rw [hq, core_arithmetic_eq_lem_15176, hv']; exact h i _ hi.1 _ hi.2
  have := tendsto_nhds_unique ((lim q).congr' key) ((lim v).mul (lim v'))
  rwa [hq, core_arithmetic_eq_lem_15176, hv'] at this

end PlacedTensorLiouville

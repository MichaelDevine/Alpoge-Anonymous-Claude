import Proofs.PolynomialRings.PolynomialRingsNs1144LinearRecurrenceIff
set_option autoImplicit false
namespace CoreArithmeticNs192.PolynomialRingsNs1144
open Set MatrixLinearNs2372.F
variable {A G ι : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

def PolynomialRingsNs104 (X : Set A) (𝓕 : Set (A → ℂ)) (T : ι → Set A → Prop) (V : Set A) : Prop := ∃ 𝒰 : Set ι, 𝒰.Finite ∧
  ∀ W, Optimal X 𝓕 (fun S => ∃ i, T i S) V W → ∃ i ∈ 𝒰, ∃ S, T i S ∧ IsLeast {S | (∃ i, T i S) ∧ W ⊆ S} S

variable (c : CombinatoricsGraphNs30 a Λ X 𝓕 𝓕') (n1 : WittSubspaceWeightNs10) (n : ArtinGaloisStruct628 X 𝓕) {T T' : ι → Set A → Prop}
  (t1 : ∀ i γ, ∃ i', ∀ S, T i S → T i' (a γ '' S)) (t2 : ∀ i S', T' i S' ↔ ∃ S, T i S ∧ S' = MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ S)
  (witt_subspace_eq_lem_2272 : IsAbsExistsPred300 X 𝓕 fun S => ∃ i, T i S)
include c n1 n t1 t2 witt_subspace_eq_lem_2272
theorem CombinatoricsGraphNs30.polynomial_rings_prop_lem_664 {W : Set A} (w : Subvariety X 𝓕 W) :
    defect X 𝓕' (fun S => ∃ i, T' i S) (MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ W) = defect X 𝓕 (fun S => ∃ i, T i S) W :=
  core_arithmetic_eq_lem_14884 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 (fun S ⟨i, h⟩ γ _ => (t1 i γ).imp fun _ u => u S h) (fun S' =>
    ⟨fun ⟨i, h⟩ => ((t2 i S').1 h).imp fun _ u => ⟨⟨i, u.1⟩, u.2⟩, fun ⟨S, ⟨i, h⟩, e⟩ => ⟨i, (t2 i S').2 ⟨S, h, e⟩⟩⟩) witt_subspace_eq_lem_2272 w
theorem CombinatoricsGraphNs30.core_arithmetic_prop_lem_350 (h : ∀ V, Subvariety X 𝓕 V → PolynomialRingsNs104 X 𝓕 T V) (V' : Set A) (v' : Subvariety X 𝓕' V') :
    PolynomialRingsNs104 X 𝓕' T' V' := by
  obtain ⟨V, v, rfl⟩ := core_arithmetic_exists_lem_490 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 v'
  refine (h V v).imp fun 𝒰 u => ⟨u.1, fun W' ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ => ?_⟩
  obtain ⟨W, w, l, rfl⟩ := core_arithmetic_exists_lem_46 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 abelianHeightsDef_260 v.1 complexAnalyticDef_38
  obtain ⟨i, hi, S, b, ⟨-, mvpoly_poly_eq_lem_1986⟩, polynomial_rings_eq_lem_4406⟩ := u.2 W ⟨w, l, fun Z z y x => by
    rw [← c.polynomial_rings_prop_lem_664 n1 n t1 t2 witt_subspace_eq_lem_2272 w, ← c.polynomial_rings_prop_lem_664 n1 n t1 t2 witt_subspace_eq_lem_2272 z]
    exact complexAnalyticDef_128 _ (c.core_arithmetic_prop_lem_12 z) (core_arithmetic_prop_lem_124 n1 n c.act c.polynomial_rings_eq_lem_4466 w z y) (core_arithmetic_subset_lem_8 x)⟩
  have polynomial_rings_eq_lem_3516 := (t2 i _).2 ⟨S, b, rfl⟩
  refine ⟨i, hi, _, polynomial_rings_eq_lem_3516, ⟨⟨i, polynomial_rings_eq_lem_3516⟩, core_arithmetic_subset_lem_8 mvpoly_poly_eq_lem_1986⟩, fun S' ⟨⟨j, p⟩, q⟩ => ?_⟩
  obtain ⟨R, r, rfl⟩ := (t2 j S').1 p
  have r' := (witt_subspace_eq_lem_2272.1 R ⟨j, r⟩).1
  obtain ⟨γ, t, e⟩ := core_arithmetic_exists_lem_74 n1 n c.polynomial_rings_eq_lem_4466 w r' ((core_arithmetic_subset_lem_70 c.act (core_arithmetic_subset_lem_24 w.1)).trans q)
  exact (core_arithmetic_subset_lem_8 (polynomial_rings_eq_lem_4406 ⟨(t1 j γ).imp fun _ u => u R r, e⟩)).trans (core_arithmetic_eq_lem_1602 c.act t (core_arithmetic_subset_lem_24 r')).subset
theorem CombinatoricsGraphNs30.core_arithmetic_prop_lem_1764 (h : ∀ V, Subvariety X 𝓕' V → PolynomialRingsNs104 X 𝓕' T' V) (V₀ : Set A) (v₀ : Subvariety X 𝓕 V₀) :
    PolynomialRingsNs104 X 𝓕 T V₀ := by
  by_contra schemes_curves_prop_lem_1272
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | Subvariety X 𝓕 V ∧ ¬ PolynomialRingsNs104 X 𝓕 T V} ⟨V₀, v₀, schemes_curves_prop_lem_1272⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have matrixLinearDef_1370 := fun {W} (w : Subvariety X 𝓕 W) => core_arithmetic_subset_lem_70 c.act (core_arithmetic_subset_lem_24 w.1)
  have polynomial_rings_prop_lem_664 := fun {W} (w : Subvariety X 𝓕 W) => c.polynomial_rings_prop_lem_664 n1 n t1 t2 witt_subspace_eq_lem_2272 w
  have := c.fin
  obtain ⟨𝒰, u1, core_arithmetic_eq_lem_20322⟩ := h _ (c.core_arithmetic_prop_lem_12 v)
  choose τ hτ using t1
  have f := ((c.polynomial_rings_eq_lem_4466 V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => {Z | Maximal (fun Z => Subvariety X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z})
    fun Y ⟨⟨γ, _, e⟩, _⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1
  choose! 𝒱 f1 f2 using fun V₁ (u : V₁ ∈ f.toFinset) => (mem_iUnion₂.1 (f.mem_toFinset.1 u)).elim fun Y y =>
    y.elim fun y b => (by_contra fun z => y.2 ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans
      (b.1.2.trans inter_subset_right)) : PolynomialRingsNs104 X 𝓕 T V₁)
  refine hV ⟨_, (u1.image2 (fun i (q : G ⧸ Λ) => τ i q.out) finite_univ).union (f.toFinset.finite_toSet.biUnion f1),
    fun W ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ => ?_⟩
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hW
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := (un _ linear_recurrence_eq_lem_486 fun _ u => u.1.1.1).2 W abelianHeightsDef_260 ((subset_inter complexAnalyticDef_38 mvpoly_poly_eq_lem_1986).trans linear_recurrence_eq_lem_500.subset)
    have linear_recurrence_eq_lem_372 := f.mem_toFinset.2 (mem_biUnion ⟨⟨γ, trivial, rfl⟩, polynomial_rings_eq_lem_4406⟩ linear_recurrence_eq_lem_320)
    exact (f2 V₁ linear_recurrence_eq_lem_372 W ⟨abelianHeightsDef_260, linear_recurrence_eq_lem_844, fun W' x y z => complexAnalyticDef_128 W' x y (z.trans (linear_recurrence_eq_lem_320.1.2.trans inter_subset_left))⟩).imp
      fun _ u => ⟨.inr (mem_biUnion linear_recurrence_eq_lem_372 u.1), u.2⟩
  obtain ⟨j, hj, _, p, ⟨-, p1⟩, p2⟩ := core_arithmetic_eq_lem_20322 _ ⟨c.core_arithmetic_prop_lem_12 abelianHeightsDef_260, core_arithmetic_subset_lem_8 complexAnalyticDef_38, fun W' x y z => by
    obtain ⟨Y, core_arithmetic_le_lem_1694, y2, rfl⟩ := core_arithmetic_exists_lem_46 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 x v.1 z
    obtain ⟨γ, t, b⟩ := core_arithmetic_exists_lem_74 n1 n c.polynomial_rings_eq_lem_4466 abelianHeightsDef_260 core_arithmetic_le_lem_1694.1 ((matrixLinearDef_1370 abelianHeightsDef_260).trans y.1)
    have h_val_hyp_172 := core_arithmetic_prop_lem_1472 c.act c.polynomial_rings_eq_lem_4466 t core_arithmetic_le_lem_1694
    have e := core_arithmetic_eq_lem_1602 c.act t (core_arithmetic_subset_lem_24 core_arithmetic_le_lem_1694.1)
    have mvpoly_poly_eq_lem_1986 : a γ '' V ⊆ V := c.strict n.wf v.1 (core_arithmetic_prop_lem_1472 c.act c.polynomial_rings_eq_lem_4466 t v)
      (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
    rw [← e, polynomial_rings_prop_lem_664 abelianHeightsDef_260, polynomial_rings_prop_lem_664 h_val_hyp_172]
    exact complexAnalyticDef_128 _ h_val_hyp_172 ⟨b, fun l => y.2 (e.superset.trans (core_arithmetic_subset_lem_8 l))⟩ ((image_mono y2).trans mvpoly_poly_eq_lem_1986)⟩
  obtain ⟨R, r, rfl⟩ := (t2 j _).1 p
  have r' := witt_subspace_eq_lem_2272.1 R ⟨j, r⟩
  obtain ⟨γ, t, e⟩ := core_arithmetic_exists_lem_74 n1 n c.polynomial_rings_eq_lem_4466 abelianHeightsDef_260 r'.1 ((matrixLinearDef_1370 abelianHeightsDef_260).trans p1)
  obtain ⟨S, ⟨⟨k, s⟩, mvpoly_poly_eq_lem_1986⟩, polynomial_rings_eq_lem_4406⟩ := witt_subspace_eq_lem_2272.2 W abelianHeightsDef_260
  have l := polynomial_rings_eq_lem_4406 ⟨⟨_, hτ j γ R r⟩, e⟩
  refine ⟨_, .inl ⟨j, hj, γ, trivial, rfl⟩, S, ?_, ⟨⟨k, s⟩, mvpoly_poly_eq_lem_1986⟩, polynomial_rings_eq_lem_4406⟩
  rw [l.antisymm (c.strict n.wf (witt_subspace_eq_lem_2272.1 S ⟨k, s⟩).1 (core_arithmetic_prop_lem_1472 c.act c.polynomial_rings_eq_lem_4466 t r') l fun _ ⟨x, u, e⟩ =>
    p2 ⟨⟨k, (t2 k _).2 ⟨S, s, rfl⟩⟩, core_arithmetic_subset_lem_8 mvpoly_poly_eq_lem_1986⟩ ⟨γ, t, x, u, e.symm⟩), ← c.core_arithmetic_eq_zero_lem_8 r'.1]
  exact hτ j _ R r

end CoreArithmeticNs192.PolynomialRingsNs1144

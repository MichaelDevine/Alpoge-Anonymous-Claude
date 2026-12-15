import Proofs.CoreArithmetic.PolynomialRingsNs1144CoreArithmeticMem
set_option autoImplicit false
namespace CoreArithmeticNs192.PolynomialRingsNs1144
open Set MatrixLinearNs2372.F
variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

theorem linear_recurrence_iff_lem_94 {W : Set A} : Closed2 X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨_, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun _ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun z => c ⟨f, t hf, z, fun _ u => (e.subset u).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ h => h.1, Subset.antisymm (fun x u => ⟨h1 u, fun _ h => h.2 x u⟩)
    fun x u => by_contra fun n => let ⟨f, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h2 x u.1 n; polynomial_rings_eq_lem_4406 (u.2 f ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516⟩)⟩⟩
theorem abs_mem_lem_168 {ι : Type} {I : Set ι} {W : ι → Set A} (h : ∀ i ∈ I, Closed2 X 𝓕 (W i)) :
    Closed2 X 𝓕 {x ∈ X | ∀ i ∈ I, x ∈ W i} := linear_recurrence_iff_lem_94.2 ⟨fun _ u => u.1, fun x u n => by
  obtain ⟨i, hi, b⟩ : ∃ i ∈ I, x ∉ W i := by_contra fun c => n ⟨u, fun i hi => by_contra fun z => c ⟨i, hi, z⟩⟩
  obtain ⟨f, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (linear_recurrence_iff_lem_94.1 (h i hi)).2 x u b
  exact ⟨f, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, fun σ v => polynomial_rings_eq_lem_3516 σ (v.2 i hi)⟩⟩
def IsPolynomialRingsExistsPred466 (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
def GeneralPosition (X : Set A) (𝓕 : Set (A → ℂ)) : Prop := ∀ V, Subvariety X 𝓕 V → ∀ 𝒵 : Set (Set A), 𝒵.Countable →
  (∀ Z ∈ 𝒵, Closed2 X 𝓕 Z) → V ⊆ ⋃₀ 𝒵 → ∃ Z ∈ 𝒵, V ⊆ Z
theorem polynomial_rings_iff_lem_64 : IsPolynomialRingsExistsPred466 X 𝓕 ↔ WellFoundedLT {W // Closed2 X 𝓕 W} := by
  refine ⟨fun h => WellFounded.wellFounded_iff_has_min.2 fun s hs => ?_, fun h 𝒞 ⟨Y, hY⟩ hc => ?_⟩
  · obtain ⟨_, ⟨Y, hY, rfl⟩, m⟩ := h (Subtype.val '' s) (hs.image _) (forall_mem_image.2 fun Y _ => Y.2)
    exact ⟨Y, hY, fun Z IsConvexMeasureExistsPred82 l => l.not_ge (m ⟨Z, IsConvexMeasureExistsPred82, rfl⟩ l.le)⟩
  · obtain ⟨Z, IsConvexMeasureExistsPred82, m⟩ := WellFounded.has_min h {Z | Z.1 ∈ 𝒞} ⟨⟨Y, hc Y hY⟩, hY⟩
    exact ⟨Z.1, IsConvexMeasureExistsPred82, fun W hW l => by_contra fun n => m ⟨W, hc W hW⟩ hW (lt_of_le_not_ge l n)⟩

structure CombinatoricsGraphNs30 (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ)) : Prop where
  act : IsCoreArithmeticMemPred40 a ⊤ X
  fin : Λ.FiniteIndex
  empty : Closed2 X 𝓕 ∅
  union : ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → Closed2 X 𝓕 (Y ∪ Z)
  mv : ∀ W, Closed2 X 𝓕 W → ∀ γ, Closed2 X 𝓕 (a γ '' W)
  inv : ∀ W, Closed2 X 𝓕 W → ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W
  cl : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ IsAbsExistsPred10 a ⊤ W = W

variable (c : CombinatoricsGraphNs30 a Λ X 𝓕 𝓕') {W : Set A}
include c
theorem CombinatoricsGraphNs30.mul (δ γ : G) (h : W ⊆ X) : a (δ * γ) '' W = a δ '' (a γ '' W) := by
  rw [image_image]
  exact image_congr fun x u => ((c.act x (h u)).2 γ trivial).2 δ trivial
theorem CombinatoricsGraphNs30.core_arithmetic_eq_zero_lem_8 (h : Closed2 X 𝓕 W) (γ : G) : a (γ : G ⧸ Λ).out '' W = a γ '' W := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  have w := core_arithmetic_subset_lem_24 h
  rw [hs, c.mul _ _ w]
  exact congrArg _ (Subset.antisymm (image_subset_iff.2 (c.inv W h s s.2)) fun x u =>
    image_mono (image_subset_iff.2 (c.inv W h _ (inv_mem s.2))) ((core_arithmetic_eq_lem_952 c.act trivial w).superset u))
theorem CombinatoricsGraphNs30.polynomial_rings_eq_lem_4466 : IsAbsExistsPred64 a ⊤ X 𝓕 := fun W h =>
  have := c.fin
  ⟨(finite_range fun q : G ⧸ Λ => a q.out '' W).subset fun _ ⟨γ, _, e⟩ => ⟨γ, (c.core_arithmetic_eq_zero_lem_8 h γ).trans e.symm⟩,
    fun γ _ => c.mv W h γ⟩
theorem CombinatoricsGraphNs30.IsAbsExistsPred10 (h : Closed2 X 𝓕 W) : Closed2 X 𝓕' (IsAbsExistsPred10 a ⊤ W) := by
  refine (c.cl _).2 ⟨?_, core_arithmetic_eq_lem_5028 c.act (core_arithmetic_subset_lem_24 h)⟩
  have k : ∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) → Closed2 X 𝓕 (⋃₀ 𝒞) := fun 𝒞 f => by
    induction 𝒞, f using Set.Finite.induction_on with
    | empty => exact fun _ => sUnion_empty.symm ▸ c.empty
    | insert _ _ ih =>
      exact fun u => sUnion_insert _ _ ▸ c.union _ _ (forall_mem_insert.1 u).1 (ih (forall_mem_insert.1 u).2)
  rw [abs_exists_lem_480]
  exact k _ (c.polynomial_rings_eq_lem_4466 W h).1 fun _ ⟨γ, _, e⟩ => e ▸ c.mv W h γ
theorem CombinatoricsGraphNs30.polynomial_rings_eq_lem_6392 (h : IsPolynomialRingsExistsPred466 X 𝓕') : IsPolynomialRingsExistsPred466 X 𝓕 := by
  have := c.fin
  have := polynomial_rings_iff_lem_64.1 h
  let Φ : {W // Closed2 X 𝓕 W} → Set (G ⧸ Λ) → {W // Closed2 X 𝓕' W} := fun W I =>
    ⟨_, c.IsAbsExistsPred10 (abs_mem_lem_168 (I := I) fun q _ => c.mv W.1 W.2 q.out)⟩
  have m : Monotone Φ := fun W W' l I => core_arithmetic_subset_lem_8 fun x u => ⟨u.1, fun q hq => image_mono l (u.2 q hq)⟩
  refine polynomial_rings_iff_lem_64.2 (StrictMono.wellFoundedLT (f := Φ) fun W W' l => lt_of_le_not_ge (m l.le) fun e => l.not_ge fun x hx => ?_)
  have w := core_arithmetic_subset_lem_24 W.2
  have w' := core_arithmetic_subset_lem_24 W'.2
  obtain ⟨δ, -, y, ⟨-, hy⟩, rfl⟩ := e {q | x ∈ a q.out '' W'.1} (core_arithmetic_subset_lem_70 c.act (fun _ u => u.1) ⟨w' hx, fun _ u => u⟩)
  have one : ∀ V : {W // Closed2 X 𝓕 W}, a ((1 : G) : G ⧸ Λ).out '' V.1 = V.1 := fun V =>
    (c.core_arithmetic_eq_zero_lem_8 V.2 1).trans ((image_congr fun x u => (c.act x (core_arithmetic_subset_lem_24 V.2 u)).1).trans (image_id' _))
  have k : {q : G ⧸ Λ | a δ y ∈ a q.out '' W.1} = {q | a δ y ∈ a q.out '' W'.1} :=
    eq_of_subset_of_ncard_le (fun q u => image_mono l.le u) (ncard_le_ncard_of_injOn (δ • ·) (fun q hq => by
      have := c.core_arithmetic_eq_zero_lem_8 W.2 (δ * q.out)
      rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_eq_mul, c.mul _ _ w] at this
      exact this.superset ⟨y, hy q hq, rfl⟩) (MulAction.injective δ).injOn)
  exact (one W).subset (k.superset ((one W').superset hx))
theorem CombinatoricsGraphNs30.strict (h : IsPolynomialRingsExistsPred466 X 𝓕) {Y Z : Set A} (hY : Closed2 X 𝓕 Y) (IsConvexMeasureExistsPred82 : Subvariety X 𝓕 Z) (l : Y ⊆ Z)
    (u : Z ⊆ MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ Y) : Z ⊆ Y := by
  obtain ⟨_, ⟨γ, -, rfl⟩, u⟩ := core_arithmetic_exists_lem_1148 c.empty c.union IsConvexMeasureExistsPred82 (c.polynomial_rings_eq_lem_4466 Y hY).1
    (fun _ ⟨γ, _, e⟩ => e ▸ c.mv Y hY γ) (abs_exists_lem_480 (a := a) (Γ := ⊤) Y ▸ u)
  have y := core_arithmetic_subset_lem_24 hY
  have z := core_arithmetic_subset_lem_24 IsConvexMeasureExistsPred82.1
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ => a δ '' Z) (range_nonempty _) (forall_mem_range.2 (c.mv Z IsConvexMeasureExistsPred82.1))
  have b : a (δ * γ⁻¹) '' Z ⊆ a δ '' Y := by
    rw [c.mul _ _ z]
    exact image_mono ((image_mono u).trans (core_arithmetic_eq_lem_1604 c.act trivial y).subset)
  exact (core_arithmetic_eq_lem_1604 c.act (γ := δ) trivial z).superset.trans
    ((image_mono ((m ⟨_, rfl⟩ (b.trans (image_mono l))).trans b)).trans (core_arithmetic_eq_lem_1604 c.act trivial y).subset)
theorem CombinatoricsGraphNs30.core_arithmetic_prop_lem_12 (h : Subvariety X 𝓕 W) : Subvariety X 𝓕' (MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ W) :=
  have s := core_arithmetic_subset_lem_70 c.act (core_arithmetic_subset_lem_24 h.1)
  ⟨c.IsAbsExistsPred10 h.1, h.2.1.mono s, fun Y Z y z u => (h.2.2 Y Z ((c.cl Y).1 y).1 ((c.cl Z).1 z).1 (s.trans u)).imp
    (fun l => (core_arithmetic_subset_lem_8 l).trans ((c.cl Y).1 y).2.subset) fun l => (core_arithmetic_subset_lem_8 l).trans ((c.cl Z).1 z).2.subset⟩
theorem CombinatoricsGraphNs30.polynomial_rings_prop_lem_686 (h : IsPolynomialRingsExistsPred466 X 𝓕') (b : BddAbove (chains_2 X 𝓕' X)) : ArtinGaloisStruct628 X 𝓕 :=
  ⟨c.empty, c.union, c.polynomial_rings_eq_lem_6392 h, BddAbove.mono (s := chains_2 X 𝓕 X) (t := chains_2 X 𝓕' X) (fun _ ⟨f, f1, f2⟩ => Exists.intro (fun i => MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ (f i)) ⟨
    fun i j l => lt_of_le_not_ge (core_arithmetic_subset_lem_8 (f1 l).le) fun u => (f1 l).not_ge (c.strict (c.polynomial_rings_eq_lem_6392 h) (f2 i).1.1 (f2 j).1
      (f1 l).le ((core_arithmetic_subset_lem_70 c.act (f2 j).2).trans u)), fun i => ⟨c.core_arithmetic_prop_lem_12 (f2 i).1, core_arithmetic_subset_lem_18 c.act (f2 i).2⟩⟩) b⟩
theorem CombinatoricsGraphNs30.gen (n1 : WittSubspaceWeightNs10) (n : ArtinGaloisStruct628 X 𝓕) (h : GeneralPosition X 𝓕') : GeneralPosition X 𝓕 := fun V v 𝒵 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 u => by
  have i := fun Z IsConvexMeasureExistsPred82 => (n1 A X 𝓕 n).1 V Z v.1 (matrix_linear_ne_zero_lem_38 Z IsConvexMeasureExistsPred82)
  obtain ⟨_, ⟨Z, IsConvexMeasureExistsPred82, rfl⟩, b⟩ := h _ (c.core_arithmetic_prop_lem_12 v) _ (matrix_linear_mem_lem_1776.image fun Z => MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ (V ∩ Z))
    (forall_mem_image.2 fun Z IsConvexMeasureExistsPred82 => c.IsAbsExistsPred10 (i Z IsConvexMeasureExistsPred82))
    fun _ ⟨γ, t, x, hx, e⟩ => let ⟨Z, IsConvexMeasureExistsPred82, m⟩ := u hx; ⟨_, ⟨Z, IsConvexMeasureExistsPred82, rfl⟩, γ, t, x, ⟨hx, m⟩, e⟩
  exact ⟨Z, IsConvexMeasureExistsPred82, (c.strict n.wf (i Z IsConvexMeasureExistsPred82) v inter_subset_left
    ((core_arithmetic_subset_lem_70 c.act (core_arithmetic_subset_lem_24 v.1)).trans b)).trans inter_subset_right⟩
theorem CombinatoricsGraphNs30.opt (n1 : WittSubspaceWeightNs10) (n : ArtinGaloisStruct628 X 𝓕) {PolynomialRingsNs272 h_step_hyp_12926 : Set A → Prop} (s1 : ∀ S, PolynomialRingsNs272 S → ∀ γ ∈ (⊤ : Subgroup G), PolynomialRingsNs272 (a γ '' S))
    (s2 : ∀ S', h_step_hyp_12926 S' ↔ ∃ S, PolynomialRingsNs272 S ∧ S' = MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ S) (witt_subspace_eq_lem_2272 : IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272) (h : IsAbsEqPred30 X 𝓕' h_step_hyp_12926) :
    IsAbsEqPred30 X 𝓕 PolynomialRingsNs272 := fun V₀ v₀ => by
  by_contra schemes_curves_prop_lem_1272
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | Subvariety X 𝓕 V ∧ ¬ {W | Optimal X 𝓕 PolynomialRingsNs272 V W}.Finite} ⟨V₀, v₀, schemes_curves_prop_lem_1272⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have matrixLinearDef_1370 := fun {W} (w : Subvariety X 𝓕 W) => core_arithmetic_subset_lem_70 c.act (core_arithmetic_subset_lem_24 w.1)
  have polynomial_rings_prop_lem_664 := fun {W} (w : Subvariety X 𝓕 W) => core_arithmetic_eq_lem_14884 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 s1 s2 witt_subspace_eq_lem_2272 w
  have f1 := (h _ (c.core_arithmetic_prop_lem_12 v)).biUnion fun W' u => (cp W' ((c.cl W').1 u.1.1).1).1
  have f2 := ((c.polynomial_rings_eq_lem_4466 V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => ⋃ V₁ ∈ {Z | Maximal (fun Z => Subvariety X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z}, {W | Optimal X 𝓕 PolynomialRingsNs272 V₁ W})
    fun Y ⟨⟨γ, _, e⟩, u⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1.biUnion fun V₁ b => by_contra fun z =>
      u ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans (b.1.2.trans inter_subset_right))
  refine hV ((f1.union f2).subset fun W ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ => ?_)
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hW
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := (un _ linear_recurrence_eq_lem_486 fun _ u => u.1.1.1).2 W abelianHeightsDef_260 ((subset_inter complexAnalyticDef_38 mvpoly_poly_eq_lem_1986).trans linear_recurrence_eq_lem_500.subset)
    exact .inr (mem_biUnion ⟨⟨γ, trivial, rfl⟩, polynomial_rings_eq_lem_4406⟩ (mem_biUnion linear_recurrence_eq_lem_320 ⟨abelianHeightsDef_260, linear_recurrence_eq_lem_844, fun W' x y z =>
      complexAnalyticDef_128 W' x y (z.trans (linear_recurrence_eq_lem_320.1.2.trans inter_subset_left))⟩))
  refine .inl (mem_biUnion (x := MatrixLinearNs2372.F.IsAbsExistsPred10 a ⊤ W) ⟨c.core_arithmetic_prop_lem_12 abelianHeightsDef_260, core_arithmetic_subset_lem_8 complexAnalyticDef_38, fun W' x y z => ?_⟩
    ⟨⟨abelianHeightsDef_260, matrixLinearDef_1370 abelianHeightsDef_260⟩, fun Z u l => c.strict n.wf abelianHeightsDef_260.1 u.1 l u.2⟩)
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, rfl⟩ := core_arithmetic_exists_lem_46 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 x v.1 z
  obtain ⟨γ, t, b⟩ := core_arithmetic_exists_lem_74 n1 n c.polynomial_rings_eq_lem_4466 abelianHeightsDef_260 core_arithmetic_le_lem_1694.1 ((matrixLinearDef_1370 abelianHeightsDef_260).trans y.1)
  have h_val_hyp_172 := core_arithmetic_prop_lem_1472 c.act c.polynomial_rings_eq_lem_4466 t core_arithmetic_le_lem_1694
  have e := core_arithmetic_eq_lem_1602 c.act t (core_arithmetic_subset_lem_24 core_arithmetic_le_lem_1694.1)
  have mvpoly_poly_eq_lem_1986 : a γ '' V ⊆ V := c.strict n.wf v.1 (core_arithmetic_prop_lem_1472 c.act c.polynomial_rings_eq_lem_4466 t v)
    (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
  rw [← e, polynomial_rings_prop_lem_664 abelianHeightsDef_260, polynomial_rings_prop_lem_664 h_val_hyp_172]
  exact complexAnalyticDef_128 _ h_val_hyp_172 ⟨b, fun l => y.2 (e.superset.trans (core_arithmetic_subset_lem_8 l))⟩ ((image_mono y2).trans mvpoly_poly_eq_lem_1986)

omit c
theorem submodule_lt_lem {PolynomialRingsNs272 : Set A → Prop} (h : GeneralPosition X 𝓕) (matrix_linear_le_lem_368 : {S | PolynomialRingsNs272 S}.Countable) (s1 : ∀ S, PolynomialRingsNs272 S → Subvariety X 𝓕 S)
    (s2 : ∀ p ∈ X, ∃ S, IsLeast {S | PolynomialRingsNs272 S ∧ p ∈ S} S) : IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272 := ⟨s1, fun W w => by
  obtain ⟨p, hp, n⟩ := not_subset.1 fun u => (h W w {S | PolynomialRingsNs272 S ∧ ¬ W ⊆ S} (matrix_linear_le_lem_368.mono fun _ v => v.1)
    (fun S v => (s1 S v.1).1) u).elim fun _ v => v.1.2 v.2
  obtain ⟨S, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := s2 p (core_arithmetic_subset_lem_24 w.1 hp)
  exact ⟨S, ⟨mvpoly_poly_eq_lem_1986.1, by_contra fun z => n ⟨S, ⟨mvpoly_poly_eq_lem_1986.1, z⟩, mvpoly_poly_eq_lem_1986.2⟩⟩, fun T t => polynomial_rings_eq_lem_4406 ⟨t.1, t.2 hp⟩⟩⟩
theorem ideal_prime_eq_zero_lem (n1 : WittSubspaceWeightNs10) (n : ArtinGaloisStruct628 X 𝓕) (h : GeneralPosition X 𝓕) {D S : Set A} (s1 : Closed2 X 𝓕 S) (s2 : D ⊆ S)
    (witt_subspace_eq_lem_2272 : ∀ x ∈ S, ∃ y ∈ D, ∀ Z, Closed2 X 𝓕 Z → (x ∈ Z ↔ y ∈ Z)) (e : Closed2 D 𝓕' ∅)
    (un : ∀ Y Z, Closed2 D 𝓕' Y → Closed2 D 𝓕' Z → Closed2 D 𝓕' (Y ∪ Z)) (cl : ∀ W, Closed2 D 𝓕' W → Closed2 D 𝓕 W) :
    IsPolynomialRingsExistsPred466 D 𝓕' ∧ GeneralPosition D 𝓕' := by
  let k : Set A → Set A := fun W => {x ∈ X | ∀ f ∈ {f ∈ 𝓕 | ∀ y ∈ W, f y = 0}, f x = 0}
  have linear_recurrence_eq_lem_486 : ∀ W, Closed2 X 𝓕 (k W) := fun W => ⟨_, fun _ u => u.1, rfl⟩
  have linear_recurrence_eq_lem_500 : ∀ W, Closed2 D 𝓕' W → W ⊆ k W := fun W w x u =>
    ⟨core_arithmetic_subset_lem_24 s1 (s2 (core_arithmetic_subset_lem_24 w u)), fun _ v => v.2 x u⟩
  have linear_recurrence_eq_lem_320 : ∀ W, Closed2 D 𝓕' W → ∀ x ∈ D, x ∈ k W → x ∈ W := fun W w x u v => by_contra fun z =>
    let ⟨f, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (linear_recurrence_iff_lem_94.1 (cl W w)).2 x u z
    polynomial_rings_eq_lem_4406 (v.2 f ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516⟩)
  refine ⟨polynomial_rings_iff_lem_64.2 ?_, fun V v 𝒵 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 u => ?_⟩
  · have := polynomial_rings_iff_lem_64.1 n.wf
    exact StrictMono.wellFoundedLT (f := fun W : {W // Closed2 D 𝓕' W} => (⟨_, linear_recurrence_eq_lem_486 W.1⟩ : {W // Closed2 X 𝓕 W}))
      fun W W' l => lt_of_le_not_ge (fun x u => ⟨u.1, fun f v => u.2 f ⟨v.1, fun y t => v.2 y (l.le t)⟩⟩)
        fun b => l.not_ge fun x u => linear_recurrence_eq_lem_320 _ W.2 x (core_arithmetic_subset_lem_24 W'.2 u) (b (linear_recurrence_eq_lem_500 _ W'.2 u))
  obtain ⟨i, cp, -⟩ := n1 A X 𝓕 n
  obtain ⟨c1, c2⟩ := cp _ (i _ _ (linear_recurrence_eq_lem_486 V) s1)
  have b : ∀ Y ∈ {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ k V ∩ S) Y}, ∃ Z ∈ 𝒵, Y ⊆ k Z := fun Y y =>
    exists_mem_image.1 (h Y y.1.1 _ (matrix_linear_mem_lem_1776.image k) (forall_mem_image.2 fun Z _ => linear_recurrence_eq_lem_486 Z) fun x t => by
      obtain ⟨p, p1, p2⟩ := witt_subspace_eq_lem_2272 x (y.1.2 t).2
      obtain ⟨Z, IsConvexMeasureExistsPred82, m⟩ := u (linear_recurrence_eq_lem_320 V v.1 p p1 ((p2 _ (linear_recurrence_eq_lem_486 V)).1 (y.1.2 t).1))
      exact ⟨_, ⟨Z, IsConvexMeasureExistsPred82, rfl⟩, (p2 _ (linear_recurrence_eq_lem_486 Z)).2 (linear_recurrence_eq_lem_500 Z (matrix_linear_ne_zero_lem_38 Z IsConvexMeasureExistsPred82) m)⟩)
  choose! Z mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using b
  obtain ⟨_, ⟨Y, y, rfl⟩, t⟩ := core_arithmetic_exists_lem_1148 e un v (c1.image Z)
    (forall_mem_image.2 fun Y y => matrix_linear_ne_zero_lem_38 _ (mvpoly_poly_eq_lem_1986 Y y)) fun x t => by
      have d := core_arithmetic_subset_lem_24 v.1 t
      obtain ⟨Y, y, m⟩ := c2.subset ⟨linear_recurrence_eq_lem_500 V v.1 t, s2 d⟩
      exact ⟨_, ⟨Y, y, rfl⟩, linear_recurrence_eq_lem_320 _ (matrix_linear_ne_zero_lem_38 _ (mvpoly_poly_eq_lem_1986 Y y)) x d (polynomial_rings_eq_lem_4406 Y y m)⟩
  exact ⟨_, mvpoly_poly_eq_lem_1986 Y y, t⟩
theorem polynomial_rings_prop_lem_1614 (p2 : BinaryPolynomial) {κ : Type} [Fintype κ] {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : ArtinGaloisNs80 X θ 𝒯) :
    GeneralPosition X (polynomial_rings_iff_lem_218 θ) := fun V v 𝒵 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 u => by
  by_contra n
  have b : ∀ Z ∈ 𝒵, ∃ P : MvPolynomial κ ℂ, (∃ k, P.IsHomogeneous k) ∧ (∃ x ∈ V, MvPolynomial.eval (θ x) P ≠ 0) ∧
      ∀ y ∈ Z, MvPolynomial.eval (θ y) P = 0 := fun Z IsConvexMeasureExistsPred82 => by
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := not_subset.1 fun l => n ⟨Z, IsConvexMeasureExistsPred82, l⟩
    obtain ⟨_, ⟨k, P, mvpoly_poly_eq_lem_1986, -, rfl⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (linear_recurrence_iff_lem_94.1 (matrix_linear_ne_zero_lem_38 Z IsConvexMeasureExistsPred82)).2 x (core_arithmetic_subset_lem_24 v.1 x1) core_arithmetic_le_lem_5742
    exact ⟨P, ⟨k, mvpoly_poly_eq_lem_1986⟩, ⟨x, x1, polynomial_rings_eq_lem_4406⟩, polynomial_rings_eq_lem_3516⟩
  choose! P mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using b
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 m).1 V _ v (matrix_linear_mem_lem_1776.biUnion fun Z _ => countable_range fun d => (P Z).coeff d)
  obtain ⟨Z, IsConvexMeasureExistsPred82, t⟩ := u hp
  obtain ⟨k, hk⟩ := mvpoly_poly_eq_lem_1986 Z IsConvexMeasureExistsPred82
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := polynomial_rings_eq_lem_4406 Z IsConvexMeasureExistsPred82
  exact core_arithmetic_le_lem_5742 ((l x1).2 _ ⟨k, P Z, hk, fun d => mem_biUnion IsConvexMeasureExistsPred82 ⟨d, rfl⟩, rfl⟩ (polynomial_rings_eq_lem_3516 Z IsConvexMeasureExistsPred82 p t))

end CoreArithmeticNs192.PolynomialRingsNs1144

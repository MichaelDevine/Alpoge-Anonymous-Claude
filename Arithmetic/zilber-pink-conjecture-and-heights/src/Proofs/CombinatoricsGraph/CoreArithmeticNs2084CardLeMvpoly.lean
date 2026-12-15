import Proofs.PolynomialRings.MatrixLinearNs44CutOutIn

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44.CoreArithmeticNs2084
open Set MatrixLinearNs2372.F CoreArithmeticNs192.PolynomialRingsNs1144

theorem card_le_of_mvpoly_poly_lem_20 {α I : Type} [Fintype I] {S : I → Set α} {c : ℕ} (h : ∀ i, (S i).encard ≤ c) {T : Set α} (k : ∀ x ∈ T, ∃ i, x ∈ S i) :
    T.encard ≤ (Fintype.card I * c : ℕ) := by
  classical
  have : ∀ s : Finset I, (⋃ i ∈ s, S i).encard ≤ (s.card * c : ℕ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s n ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem n, add_one_mul, add_comm, Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (h i) ih)
  exact (encard_le_encard fun x u => let ⟨i, v⟩ := k x u; mem_biUnion (Finset.mem_univ i) v).trans (this .univ)

variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X V W Y : Set A} {𝓕 𝓕' : Set (A → ℂ)} {PolynomialRingsNs272 h_step_hyp_12926 : Set A → Prop}
variable (a V) in
def IsMatrixLinearExistsPred212 (q : G ⧸ Λ) : Set A := a q.out '' V
variable (a V) in
def convexMeasureDef_660 (s : Set (G ⧸ Λ)) : Set A := V ∩ ⋂ q ∈ s, IsMatrixLinearExistsPred212 a V q
variable (c : CombinatoricsGraphNs30 a Λ X 𝓕 𝓕')
include c
theorem abs_le_of_sum_lem (v : MatrixLinearNs2372.F.Closed2 X 𝓕 V) {γ} (w : W ⊆ V) (b : W ⊆ a γ '' Y) (y : Y ⊆ convexMeasureDef_660 a V {q : G ⧸ Λ | W ⊆ IsMatrixLinearExistsPred212 a V q}) : a γ '' Y ⊆ V := by
  have := c.fin
  have artin_galois_eq_lem_1714 : ∀ q : G ⧸ Λ, W ⊆ IsMatrixLinearExistsPred212 a V q → a γ '' Y ⊆ IsMatrixLinearExistsPred212 a V (γ • q) := fun q u => by
    rw [← MulAction.Quotient.mk_smul_out, IsMatrixLinearExistsPred212, c.core_arithmetic_eq_zero_lem_8 v, smul_eq_mul, c.mul _ _ (core_arithmetic_subset_lem_24 v)]
    exact image_mono fun x m => mem_iInter₂.1 (y m).2 q u
  have o : IsMatrixLinearExistsPred212 a V ((1 : G) : G ⧸ Λ) = V := (c.core_arithmetic_eq_zero_lem_8 v 1).trans ((image_congr fun x u => (c.act x (core_arithmetic_subset_lem_24 v u)).1).trans (image_id' V))
  have m : MapsTo (γ • ·) {q : G ⧸ Λ | W ⊆ IsMatrixLinearExistsPred212 a V q} {q : G ⧸ Λ | W ⊆ IsMatrixLinearExistsPred212 a V q} := fun q u => b.trans (artin_galois_eq_lem_1714 q u)
  obtain ⟨q, u, f⟩ := (((toFinite _).injOn_iff_bijOn_of_mapsTo m).1 (MulAction.injective γ).injOn).surjOn (w.trans o.superset)
  exact (artin_galois_eq_lem_1714 q u).trans ((congrArg (IsMatrixLinearExistsPred212 a V) f).trans o).subset
variable (n1 : WittSubspaceWeightNs10) (n : ArtinGaloisStruct628 X 𝓕) (polynomial_rings_prop_lem_664 : ∀ {W}, MatrixLinearNs2372.F.Subvariety X 𝓕 W → MatrixLinearNs2372.F.defect X 𝓕' h_step_hyp_12926 (IsAbsExistsPred10 a ⊤ W) = MatrixLinearNs2372.F.defect X 𝓕 PolynomialRingsNs272 W)
include n1 n
theorem statement_type_bridge (w : MatrixLinearNs2372.F.Subvariety X 𝓕 W) (y : MatrixLinearNs2372.F.Subvariety X 𝓕 Y) (e : IsAbsExistsPred10 a ⊤ Y = IsAbsExistsPred10 a ⊤ W) : ∃ q : G ⧸ Λ, IsMatrixLinearExistsPred212 a Y q = W := by
  obtain ⟨δ, t, l⟩ := core_arithmetic_exists_lem_74 n1 n c.polynomial_rings_eq_lem_4466 w y.1 ((core_arithmetic_subset_lem_70 c.act (core_arithmetic_subset_lem_24 w.1)).trans e.superset)
  refine ⟨δ, (c.core_arithmetic_eq_zero_lem_8 y.1 δ).trans ((c.strict n.wf w.1 (core_arithmetic_prop_lem_1472 c.act c.polynomial_rings_eq_lem_4466 t y) l ?_).antisymm l)⟩
  rintro _ ⟨x, u, rfl⟩
  exact e.subset ⟨δ, t, x, u, rfl⟩
include polynomial_rings_prop_lem_664
theorem deriv_norm_integral_le_lem_2 (v : MatrixLinearNs2372.F.Closed2 X 𝓕' V) (w : MatrixLinearNs2372.F.Optimal X 𝓕' h_step_hyp_12926 V W) : ∃ Y, MatrixLinearNs2372.F.Optimal X 𝓕 PolynomialRingsNs272 V Y ∧ IsAbsExistsPred10 a ⊤ Y = W := by
  obtain ⟨Y, y, rfl⟩ := core_arithmetic_exists_lem_490 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 w.1
  refine ⟨Y, ⟨y, (core_arithmetic_subset_lem_70 c.act (core_arithmetic_subset_lem_24 y.1)).trans w.2.1, fun Z z l u => ?_⟩, rfl⟩
  rw [← polynomial_rings_prop_lem_664 y, ← polynomial_rings_prop_lem_664 z]
  exact w.2.2 _ (c.core_arithmetic_prop_lem_12 z) (core_arithmetic_prop_lem_124 n1 n c.act c.polynomial_rings_eq_lem_4466 y z l) ((core_arithmetic_subset_lem_8 u).trans ((c.cl V).1 v).2.subset)
theorem up (v : MatrixLinearNs2372.F.Closed2 X 𝓕 V) (v' : MatrixLinearNs2372.F.Closed2 X 𝓕 (convexMeasureDef_660 a V {q : G ⧸ Λ | W ⊆ IsMatrixLinearExistsPred212 a V q})) (w : MatrixLinearNs2372.F.Optimal X 𝓕 PolynomialRingsNs272 V W) :
    MatrixLinearNs2372.F.Optimal X 𝓕' h_step_hyp_12926 (IsAbsExistsPred10 a ⊤ (convexMeasureDef_660 a V {q : G ⧸ Λ | W ⊆ IsMatrixLinearExistsPred212 a V q})) (IsAbsExistsPred10 a ⊤ W) := by
  refine ⟨c.core_arithmetic_prop_lem_12 w.1, core_arithmetic_subset_lem_8 (subset_inter w.2.1 (subset_iInter₂ fun _ u => u)), fun W' x y z => ?_⟩
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, rfl⟩ := core_arithmetic_exists_lem_46 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 x v' z
  obtain ⟨γ, t, b⟩ := core_arithmetic_exists_lem_74 n1 n c.polynomial_rings_eq_lem_4466 w.1 core_arithmetic_le_lem_1694.1 ((core_arithmetic_subset_lem_70 c.act (core_arithmetic_subset_lem_24 w.1.1)).trans y.1)
  have h_val_hyp_172 := core_arithmetic_prop_lem_1472 c.act c.polynomial_rings_eq_lem_4466 t core_arithmetic_le_lem_1694
  have e := core_arithmetic_eq_lem_1602 c.act t (core_arithmetic_subset_lem_24 core_arithmetic_le_lem_1694.1)
  rw [← e, polynomial_rings_prop_lem_664 w.1, polynomial_rings_prop_lem_664 h_val_hyp_172]
  exact w.2.2 _ h_val_hyp_172 ⟨b, fun l => y.2 (e.superset.trans (core_arithmetic_subset_lem_8 l))⟩ (abs_le_of_sum_lem c v w.2.1 b y2)

omit c n1 n polynomial_rings_prop_lem_664 in
theorem polynomial_rings_iff_lem_290 : IsPolynomialRingsEqPred1328 := fun n1 A G _ a Λ X 𝓕 𝓕' PolynomialRingsNs272 h_step_hyp_12926 c n s1 s2 witt_subspace_eq_lem_2272 => by
  have polynomial_rings_prop_lem_664 := fun {W} (w : MatrixLinearNs2372.F.Subvariety X 𝓕 W) => core_arithmetic_eq_lem_14884 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 (fun S u γ _ => s1 S u γ) s2 witt_subspace_eq_lem_2272 w
  refine ⟨fun V v => le_trans (encard_le_encard fun W => deriv_norm_integral_le_lem_2 c n1 n polynomial_rings_prop_lem_664 v) (encard_image_le (IsAbsExistsPred10 a ⊤) _), fun b => ?_⟩
  have := c.fin
  have := Fintype.ofFinite (Set (G ⧸ Λ) × (G ⧸ Λ))
  choose! rep r1 r2 using fun W (w : MatrixLinearNs2372.F.Subvariety X 𝓕' W) => core_arithmetic_exists_lem_490 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 w
  refine ⟨Fintype.card (Set (G ⧸ Λ) × (G ⧸ Λ)) * b, fun 𝒦 k V v => ?_⟩
  have m : ∀ s : Set (G ⧸ Λ), convexMeasureDef_660 a V s ∈ 𝒦 := fun s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [convexMeasureDef_660, biInter_empty, inter_univ]
    | insert _ _ ih => rw [convexMeasureDef_660, biInter_insert, inter_left_comm]; exact (k _ ((k V v).2.1 _)).2.2.1 _ ih
  refine card_le_of_mvpoly_poly_lem_20 (S := fun i : Set (G ⧸ Λ) × (G ⧸ Λ) => (fun W => IsMatrixLinearExistsPred212 a (rep W) i.2) '' {W | MatrixLinearNs2372.F.Optimal X 𝓕' h_step_hyp_12926 (IsAbsExistsPred10 a ⊤ (convexMeasureDef_660 a V i.1)) W})
    (fun i => (encard_image_le _ _).trans (k _ (m i.1)).2.2.2) fun W w => ?_
  obtain ⟨q, e⟩ := statement_type_bridge c n1 n w.1 (r1 _ (c.core_arithmetic_prop_lem_12 w.1)) (r2 _ (c.core_arithmetic_prop_lem_12 w.1))
  exact ⟨(_, q), _, up c n1 n polynomial_rings_prop_lem_664 (k V v).1 (k _ (m _)).1 w, e⟩

end PureShimura.MatrixLinearNs44.CoreArithmeticNs2084

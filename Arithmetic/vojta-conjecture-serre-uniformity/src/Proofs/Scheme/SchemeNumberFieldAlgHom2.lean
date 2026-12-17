module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry AuxNs4306

private theorem aux_lem_3804 {k : Type} [Field k] (V : AuxNs4306 k)
    (U : V.X.Opens) (s : Γ(V.X, U)) (hη : genericPoint V.X ∈ U) {x : V.X} (hx : x ∈ U) :
    AuxNs1037 x (V.X.presheaf.germ U (genericPoint V.X) hη s) := by
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  exact ⟨V.X.presheaf.germ U x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hx s⟩

private theorem aux_mem_lem_2562 {k : Type} [Field k] (V : AuxNs4306 k)
    (y : V.K) : ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ ∀ x ∈ U, AuxNs1037 x y := by
  obtain ⟨U, hU, s, rfl⟩ := V.X.presheaf.exists_germ_eq y
  exact ⟨U, hU, fun x hx => aux_lem_3804 V U s hU hx⟩

private theorem alg_hom_of_number_field_lem_5 {k : Type} [Field k] [NumberField k]
    (V : AuxNs4306 k) (x : V.X) (q : ℚ) : AuxNs1037 x (algebraMap ℚ V.K q) := by
  have h : algebraMap ℚ V.K q =
      V.X.presheaf.germ ⊤ (genericPoint V.X) trivial (V.const (q : k)) := by
    rw [eq_ratCast (algebraMap ℚ V.K) q, ← map_ratCast (algebraMap k V.K) q, V.algebraMap_eq]
    rfl
  rw [h]
  exact aux_lem_3804 V ⊤ _ trivial trivial

theorem aux_lem_2908 : numberFieldSubalgebraDef := by
  intro k _ _ V A hA
  obtain ⟨s, rfl⟩ := hA
  choose U h_step_14036 hU using aux_mem_lem_2562 V
  refine ⟨⟨⋃ y ∈ s, ((U y : Set V.X))ᶜ,
    isClosed_biUnion_finset fun y _ => (U y).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ ((⊤ : TopologicalSpace.Closeds V.X) : Set V.X) := trivial
    rw [← h] at hη
    obtain ⟨y, _, hy⟩ := Set.mem_iUnion₂.mp hη
    exact hy (h_step_14036 y)
  · intro x hx a ha
    have hxU : ∀ y ∈ s, x ∈ U y := fun y hy => by
      by_contra hn
      exact hx (Set.mem_iUnion₂.mpr ⟨y, hy, hn⟩)
    induction ha using Algebra.adjoin_induction with
    | mem y hy => exact hU y x (hxU y hy)
    | algebraMap q => exact alg_hom_of_number_field_lem_5 V x q
    | add y z _ _ hy hz => exact (algebraMap (V.X.presheaf.stalk x) V.K).range.add_mem hy hz
    | mul y z _ _ hy hz => exact (algebraMap (V.X.presheaf.stalk x) V.K).range.mul_mem hy hz

end aux_sym_5167.V.aux_sym_956

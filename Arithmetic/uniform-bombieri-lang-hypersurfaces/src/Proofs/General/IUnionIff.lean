module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

namespace aux_sym_5167.AuxNs416

open AlgebraicGeometry TopologicalSpace aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs965

variable {k : Type} [Field k] {V : AuxNs4790 k}

private theorem aux_iff_lem_65 (Z : Closeds V.X) : Z ≠ ⊤ ↔ genericPoint V.X ∉ Z := by
  constructor
  · intro aux_sym_5944 hη
    refine aux_sym_5944 (eq_top_iff.2 fun x _ => ?_)
    exact ((genericPoint_spec V.X).specializes (Set.mem_univ x)).mem_closed Z.isClosed hη
  · rintro hη rfl
    exact hη trivial

private theorem aux_ne_zero_lem_169 (f : V.K) :
    ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ (f ≠ 0 → ∀ y ∈ U, AuxNs5534 y f) := by
  obtain ⟨U₁, h₁, hU₁⟩ := aux_mem_lem_2562 (aux_sym_8540 (X := V.X) f)
  obtain ⟨U₂, h₂, hU₂⟩ := aux_mem_lem_2562 (aux_sym_8540 (X := V.X) f⁻¹)
  exact ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, fun hf y hy => ⟨hf, hU₁ y hy.1, hU₂ y hy.2⟩⟩

private theorem aux_sym_112 (Φ : Set V.K) (hΦ : Φ.Finite) (h0 : 0 ∉ Φ) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, AuxNs5534 x f := by
  choose U h_step_14036 hU using aux_ne_zero_lem_169 (V := V)
  refine ⟨⟨⋃ f ∈ Φ, ((U f : Set V.X))ᶜ,
    hΦ.isClosed_biUnion fun f _ => (U f).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · refine (aux_iff_lem_65 _).2 fun hη => ?_
    obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hη
    exact hf (h_step_14036 f)
  · intro x hx f hf
    refine hU f (fun h => h0 (h ▸ hf)) x ?_
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨f, hf, hn⟩)

private theorem aux_decl_382 (D : V.AuxNs84) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.aux_decl_382 ⊆ Z := by
  obtain ⟨U, h_step_14036, hU⟩ := D.locally (genericPoint V.X)
  obtain ⟨U', h_step_23881, hU'⟩ := aux_ne_zero_lem_169 (D.eqn (genericPoint V.X))
  refine ⟨⟨((U ⊓ U' : V.X.Opens) : Set V.X)ᶜ, (U ⊓ U').isOpen.isClosed_compl⟩, ?_, ?_⟩
  · exact (aux_iff_lem_65 _).2 fun hη => hη ⟨h_step_14036, h_step_23881⟩
  · intro y hy hyU
    apply hy
    have h₁ := hU y hyU.1
    have h₂ := hU' (D.aux_ne_zero_lem_859 _) y hyU.2
    have hy0 := D.aux_ne_zero_lem_859 y
    have h_step_25833 := D.aux_ne_zero_lem_859 (genericPoint V.X)
    have heq : D.eqn y = D.eqn (genericPoint V.X) * (D.eqn (genericPoint V.X) / D.eqn y)⁻¹ := by
      field_simp
    rw [heq]
    exact h₂.mul h₁.aux_decl_130

private theorem aux_lem_9 (ι : Type) [Finite ι] (Z : ι → Closeds V.X) (aux_sym_5944 : ∀ i, Z i ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z' := by
  refine ⟨⟨⋃ i, (Z i : Set V.X), isClosed_iUnion_of_finite fun i => (Z i).isClosed⟩, ?_, ?_⟩
  · refine (aux_iff_lem_65 _).2 fun hη => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hη
    exact (aux_iff_lem_65 _).1 (aux_sym_5944 i) hi
  · intro i x hx
    exact Set.mem_iUnion.mpr ⟨i, hx⟩

end AuxNs965

open AuxNs965 in
theorem aux_lem_10486 : AuxNs965 := fun _ _ _ =>
  ⟨aux_sym_112, aux_decl_382, aux_lem_9⟩

end aux_sym_5167.AuxNs416

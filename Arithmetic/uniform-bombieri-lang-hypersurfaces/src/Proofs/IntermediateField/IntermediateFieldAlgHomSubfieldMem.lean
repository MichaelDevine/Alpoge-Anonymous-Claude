import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomMem
import Proofs.IntermediateField.IntermediateFieldPolySubmoduleEq
import Proofs.Galois.GaloisIntermediateFieldMvpoly

set_option autoImplicit false
namespace aux_sym_9017.AuxNs4804
open IntermediateField GT Set AuxNs5970
variable {q k F K L : Type} [Field q] [Field k] [Field F] [Field K] [Field L]

theorem aux_sym_1916 [Algebra F L] {T : Set L} {a : L} (h : a ∈ adjoin F T) :
    ∃ s : Set F, s.Finite ∧ ∀ E : Subfield L, (∀ c ∈ s, algebraMap F L c ∈ E) → T ⊆ E → a ∈ E := by
  induction h using adjoin_induction with
  | mem x m => exact ⟨∅, finite_empty, fun _ _ t => t m⟩
  | algebraMap c => exact ⟨{c}, finite_singleton c, fun _ t _ => t c rfl⟩
  | add _ _ _ _ a b =>
    obtain ⟨s, f, a⟩ := a
    obtain ⟨s', f', b⟩ := b
    exact ⟨s ∪ s', f.union f', fun E t u => add_mem (a E (fun c m => t c (.inl m)) u) (b E (fun c m => t c (.inr m)) u)⟩
  | inv _ _ a => exact a.imp fun s a => ⟨a.1, fun E t u => inv_mem (a.2 E t u)⟩
  | mul _ _ _ _ a b =>
    obtain ⟨s, f, a⟩ := a
    obtain ⟨s', f', b⟩ := b
    exact ⟨s ∪ s', f.union f', fun E t u => mul_mem (a E (fun c m => t c (.inl m)) u) (b E (fun c m => t c (.inr m)) u)⟩

theorem aux_lem_24467 (q : Type) [Field q] [Algebra q k] [Algebra k L] {A : Set L} (f : A.Finite) :
    ∃ (M : Subfield L) (k₀ : IntermediateField q k), A ⊆ M ∧ AuxNs15 q k₀ ∧ ∀ x, x ∈ k₀ ↔ algebraMap k L x ∈ M := by
  let _ : Algebra q L := ((algebraMap k L).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨k₀, h⟩ : ∃ k₀ : IntermediateField q k, ∀ x, x ∈ k₀ ↔ algebraMap k L x ∈ adjoin q A := ⟨(adjoin q A).comap (IsScalarTower.toAlgHom q k L), fun _ => Iff.rfl⟩
  refine ⟨(adjoin q A).toSubfield, k₀, subset_adjoin q A, ?_, h⟩
  have l : k₀.map (IsScalarTower.toAlgHom q k L) ≤ adjoin q A := by
    rintro _ ⟨x, m, rfl⟩
    exact (h x).1 m
  have := essFiniteType_iff.2 (GT.GaloisIntermediateFieldNs7.of_intermediate_field_lem_37 l (fg_adjoin_of_finite f))
  exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective (k₀.equivMap (IsScalarTower.toAlgHom q k L)).symm.toAlgHom (AlgEquiv.surjective _))

theorem of_intermediate_field_alg_hom_lem_11 [IsAlgClosed k] [Algebra q k] [Algebra k L] [Algebra k K] (α : K →ₐ[k] L) {M : Subfield L} {k₀ : IntermediateField q k}
    (h : ∀ x, x ∈ k₀ ↔ algebraMap k L x ∈ M) {T : Set K} (t : ∀ a ∈ T, α a ∈ M) : AuxNs360 k₀ (adjoin k₀ T) := fun a al => by
  obtain ⟨x, hx⟩ := minpoly.mem_range_of_degree_eq_one k (a : K)
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ((al.algebraMap (A := K)).tower_top k).isIntegral))
  have m : α a ∈ M := aux_lem_16176 α.toRingHom M (fun c => (α.commutes c.1).symm ▸ (h c.1).1 c.2 : ∀ c : k₀, α (algebraMap k K c.1) ∈ M) t a.2
  rw [← hx, α.commutes] at m
  exact mem_bot.2 ⟨⟨x, (h x).2 m⟩, Subtype.ext hx⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
theorem eq_of_alg_hom_lem_294 (j : K →ₐ[k] L) (T : Set K) : adjoin F (j '' adjoin k T) = adjoin F (j '' T) := by
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (image_mono (subset_adjoin k T)))
  rintro _ ⟨a, m, rfl⟩
  refine aux_lem_16176 j.toRingHom (adjoin F (j '' T)).toSubfield (fun c => ?_) (fun a m => subset_adjoin _ _ ⟨a, m, rfl⟩) m
  change j (algebraMap k K c) ∈ adjoin F (j '' T)
  rw [j.commutes, IsScalarTower.algebraMap_apply k F L]
  exact IntermediateField.algebraMap_mem _ _

theorem aux_lem_32289 [CharZero k] (down : AuxNs5791) (j : K →ₐ[k] L) (f : AuxNs15 k K) (fr : aux_sym_311 F j) (F₀ : IntermediateField k F) (W : IntermediateField F L) (gt : auxDef_13048 F W)
    {g : Set W} (fg : g.Finite) (top : adjoin F g = ⊤) (tr : Algebra.trdeg F W = Algebra.trdeg F₀ (adjoin F₀ g)) (m : ∀ w ∈ g, (w : L) ∈ adjoin F₀ (range j))
    (r : ∀ (L₀ : IntermediateField F₀ L) (j₀ : K →ₐ[k] L₀), aux_sym_311 F₀ j₀ → ∀ W₀ : IntermediateField F₀ L₀, auxDef_13048 F₀ W₀ →
      ∃ C : IntermediateField k K, W₀ = adjoin F₀ (j₀ '' C)) : ∃ C : IntermediateField k K, W = adjoin F (j '' C) := by
  obtain ⟨σ, _, z, hz⟩ := AuxNs6253.aux_exists_lem_105 f
  obtain ⟨L₀, j₀, e₀, hj, t₀, d₀⟩ := AuxNs2027.aux_sym_60 j hz (of_alg_hom_lem_135 fr hz).1 F₀
  rw [e₀] at m
  have h : ∀ a : adjoin F₀ g, a.1.1 ∈ L₀ := fun a => aux_lem_16176 W.val.toRingHom L₀.toSubfield (fun c => L₀.algebraMap_mem c) m a.2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : adjoin F₀ g →ₐ[F₀] L₀, ∀ a, (ψ a : L) = a.1.1 :=
    ⟨⟨⟨⟨⟨fun a => ⟨a.1.1, h a⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨e⟩ : Nonempty (adjoin F₀ g ≃ₐ[F₀] ψ.fieldRange) := ⟨AlgEquiv.ofInjectiveField ψ⟩
  have := aux_sym_7755 k F₀
  have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := F₀) fg)
  obtain ⟨C, hC⟩ := r L₀ j₀ ⟨t₀, d₀⟩ ψ.fieldRange (down F₀ F W ψ.fieldRange ((adjoin F₀ g).val.comp e.symm.toAlgHom)
    (fg_top_iff.2 (Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective))
    ⟨top_unique (top.ge.trans (adjoin.mono _ _ _ fun a m => ⟨e ⟨a, subset_adjoin _ _ m⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩)), tr.trans e.trdeg_eq⟩ gt)
  refine ⟨C, le_antisymm (fun a n => ?_) (adjoin_le_iff.2 ?_)⟩
  · refine aux_lem_16176 W.val.toRingHom (adjoin F (j '' C)).toSubfield (fun c => IntermediateField.algebraMap_mem (adjoin F (j '' C)) c) (fun w n => ?_) (top.ge (mem_top (x := ⟨a, n⟩)))
    have := aux_lem_16176 L₀.val.toRingHom (adjoin F (j '' C)).toSubfield (fun c : F₀ => IntermediateField.algebraMap_mem (adjoin F (j '' C)) c.1)
      (fun b n => n.elim fun c n => subset_adjoin _ _ ⟨c, n.1, (hj c).symm.trans (congrArg Subtype.val n.2)⟩) (hC.le ⟨⟨w, subset_adjoin _ _ n⟩, rfl⟩)
    exact (hψ ⟨w, subset_adjoin _ _ n⟩ ▸ this : (⟨w, subset_adjoin _ _ n⟩ : adjoin F₀ g).1.1 ∈ adjoin F (j '' C))
  · rintro _ ⟨c, n, rfl⟩
    obtain ⟨a, aux_sym_10896⟩ := hC.ge (subset_adjoin _ _ ⟨c, n, rfl⟩)
    rw [← hj, ← show ψ a = j₀ c from aux_sym_10896, hψ]
    exact a.1.2
end aux_sym_9017.AuxNs4804

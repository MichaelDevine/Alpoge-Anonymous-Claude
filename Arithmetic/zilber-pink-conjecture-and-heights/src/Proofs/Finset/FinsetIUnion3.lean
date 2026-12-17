import Proofs.Finset.SubgroupFinsetCard
import Proofs.Matrix.MatrixSubmoduleSubgroupDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankSubset

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.G
open aux_sym_6671 aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_9538 Set
open AuxNs383.aux_sym_5238 (aux_subset_lem_65)

theorem aux_lem_18042 (v : aux_sym_6649) {D : AuxStruct54} {Γ} (ar : AuxNs326 D.L D.y₀ Γ) {C : ℕ → ℕ} (h : AuxNs6479 D.L D.y₀ Γ C) : finsetCardIUnionDef D.L D.y₀ Γ C :=
    fun δ V u => by
  classical
  have a := aux_sym_5190 v ar
  obtain ⟨c1, c2, aux_sym_10146⟩ := (h V (u.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ => And.right, t.2⟩)).2 δ u
  have k : ∀ 𝒲 ⊆ {W | auxDef_1201 D.L D.y₀ Γ V W}, auxDef_1314 D.L D.y₀ Γ (C δ) 𝒲 := fun 𝒲 l =>
    ⟨c1.subset l, (ncard_le_ncard l c1).trans c2, fun W w => aux_sym_10146 W (l w)⟩
  unfold auxDef_1201 aux_sym_3781 at k
  unfold dim aux_decl_20 auxDef_14139 at k ⊢
  rw [a.e] at k ⊢
  change ∀ 𝒲 ⊆ {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_3597 D Γ) (AuxNs5216 D.L D.y₀ Γ) V W}, _ at k
  refine ⟨k _ fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩, fun S (w : aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Γ) V) s => ?_⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := aux_le_lem_2222 (X := D.X) (𝓕 := aux_sym_3597 D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨aux_sym_3261 v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [aux_lem_29336 v.n1 a.n t]
    omega
  have f := k {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_3597 D Γ) (AuxNs5216 D.L D.y₀ Γ) V W ∧ W ⊂ V} fun _ => And.left
  have o : ∀ T, AuxNs5216 D.L D.y₀ Γ T → aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) V + aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) T < aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) S →
      V ∩ T ⊆ ⋃₀ {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_3597 D Γ) (AuxNs5216 D.L D.y₀ Γ) V W ∧ W ⊂ V} := fun T t d J j => by
    obtain ⟨W, x1, aux_sym_9368, aux_sym_9616⟩ := U.IntermediateFieldMvpolyNs37.aux_le_lem_9893 v.n1 a.n (AuxNs5216 D.L D.y₀ Γ) (a.aux_sym_283 (aux_subset_lem_65 w.1 j.1)).1
      (a.aux_subset_lem_149 w.1 (singleton_subset_iff.2 j.1))
    refine ⟨W, ⟨aux_sym_9368, aux_sym_9368.2.1, fun z => ?_⟩, x1 (subset_of_subgroup_lem_4 _ _ rfl)⟩
    have := aux_le_lem_2222 (X := D.X) (𝓕 := aux_sym_3597 D Γ) t (a.aux_subset_lem_149 ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [aux_sym_9368.2.1.antisymm z, aux_lem_29336 v.n1 a.n s] at aux_sym_9616
    omega
  refine ⟨⟨_, f, fun _ => And.right, o⟩, fun (d : aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) V = 1) => ⟨f.1.toFinset.image fun Y => Classical.epsilon (· ∈ Y),
    Finset.card_image_le.trans ((ncard_eq_toFinset_card _ f.1).ge.trans f.2.1),
    fun T t (l : aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) T + 2 ≤ aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) S) J j => ?_⟩⟩
  obtain ⟨Y, y, m⟩ := o T t (by omega) j
  have := ((v.n1 _ _ _ a.n).2.2.2.2 Y y.1.1).2 V w y.2
  obtain ⟨γ, g, _, rfl, z⟩ := (aux_sym_3261 v.n1 a.n (a.aux_sym_283 (aux_subset_lem_65 w.1 j.1)).1 y.1.1
    (a.aux_subset_lem_149 y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
  exact ⟨γ, g, Finset.mem_image.2 ⟨Y, f.1.mem_toFinset.2 y, z⟩⟩
theorem aux_sym_9519 (v : aux_sym_6649) (h : auxDef_3690) : AuxNs4497 := fun n L J Γ s m a i =>
  aux_lem_18042 (D := ⟨n, L, J, m⟩) v ⟨i.1, i.2.elim fun T t => ⟨T, T.finite_toSet, t.2⟩⟩ (h n L J Γ s m a i)

end aux_sym_4729.G

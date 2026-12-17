import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe11
import Proofs.Submodule.SubmoduleAlgHomFilterNeZero
set_option autoImplicit false

open Set AuxNs5267.aux_sym_2504.J

namespace aux_sym_9017.AuxNs5219

theorem aux_sym_10110 (aux_sym_8626 : aux_sym_9017.auxDef_10968) (ch : aux_sym_9017.auxDef_11963) : aux_sym_9017.auxDef_5825 := by
  intro F K _ _ _ _ fg κ _ _ y D aux_sym_4243 m m0 a a0 n g hg
  obtain ⟨Z₀, aux_sym_5944⟩ := id fg
  obtain ⟨M, x, b, X, u, h1, h2, h3⟩ := SubmoduleAlgHomNs4.aux_decl_61 (F := F) (α := (l : ℕ) × (Fin l → K) × (κ → K) × (Fin l → ℤ))
    (fun O _ _ _ s => AuxNs1749.prod_le_of_finset_lem_28 O s) (fun u => AuxStruct76 (Option.elim · 1 u.2.1) a 1 u.2.1 u.2.2.1 u.2.2.2 ∧ aux_sym_7980 D u.2.2.1 ≠ 0)
    (fun u => range u.2.1 ∪ range fun j => g j / aux_sym_6360 D u.2.1 u.2.2.1 ^ m) (fun _ => (finite_range _).union (finite_range _)) (fun O o => by
      obtain ⟨v, aux_sym_6589, k⟩ := SubmoduleAlgHomNs4.aux_sym_9131 O (aux_sym_7980 D) g fun j => aux_sym_8626 F K fg κ y D aux_sym_4243 m m0 _ (aux_iff_lem_279.1 (hg j)) O o
      obtain ⟨l, e, h, δ, c, aux_sym_2833, aux_sym_3336, q⟩ := ch F K fg κ y D aux_sym_4243 O o a a0 v aux_sym_6589
      exact ⟨⟨l, e, h, δ⟩, ⟨c, aux_sym_3336⟩, union_subset (range_subset_iff.2 aux_sym_2833) (range_subset_iff.2 (k _ q))⟩)
    ((finite_range y).union Z₀.finite_toSet)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => (u i).1
  choose e e1 e2 aux_sym_7858 using fun i => SubmoduleAlgHomNs4.aux_sym_287 (hL i) (u i).2.1
  choose δ hδ using fun i => aux_sym_7858 i (u i).2.2.2
  refine ⟨M, x, (insert_subset_insert subset_union_left).trans h1, top_le_iff.1 (aux_sym_5944.ge.trans (IntermediateField.adjoin.mono _ _ _
    ((subset_union_right.trans (subset_insert _ _)).trans h1))), b, L, X, e, fun i => (u i).2.2.1, δ, fun i => ?_, h3⟩
  obtain ⟨⟨c, aux_sym_3336⟩, x0, t⟩ := h2 i
  refine ⟨⟨⟨x0, fun j => ?_⟩, ⟨mul_one (X i) ▸ t 1 (.inl rfl), fun j => t _ (insert_subset_insert subset_union_left (e1 i j))⟩,
    c.mon.1.trans (hδ i), fun r => ?_⟩, aux_sym_3336, fun j => ?_⟩
  · rcases e1 i j with z | ⟨r, z⟩
    · exact z ▸ one_ne_zero
    · exact z ▸ c.ne.2 r
  · obtain ⟨A, hA⟩ := c.mon.2 r
    exact (aux_sym_7858 i A).imp fun _ z => hA.trans z
  · rw [mul_div_assoc, aux_sym_6360, e2]
    exact t _ (.inr (.inr ⟨j, rfl⟩))

end aux_sym_9017.AuxNs5219

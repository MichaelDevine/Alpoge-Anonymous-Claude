import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom8

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal

theorem aux_lem_29423 : auxDef_8783 := by
  intro F M σ τ _ _ _ _ _ z y hz h
  have hi : (AlgebraicIndependent.matroid F M).Indep (range z) := hz.to_subtype_range
  have := (hi.encard_le_eRk_of_subset (X := (AlgebraicIndependent.matroid F M).closure (range y)) (by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact isAlgebraic_adjoin_iff.1 (h i))).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [← image_univ, ← image_univ, hz.injective.encard_image] at this
  have := this.trans (encard_image_le _ _)
  rw [encard_univ, encard_univ, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at this
  exact_mod_cast this

theorem aux_lem_7719 : AuxNs2262 := by
  intro hE F M _ _ _
  refine ⟨fun ⟨S, hS⟩ => ?_, fun m x y hx hy => ⟨hy, ?_⟩⟩
  · have : Algebra.IsAlgebraic (Algebra.adjoin F (S : Set M)) M :=
      ⟨fun z => isAlgebraic_adjoin_iff.1 (aux_lem_4536 (hS ▸ mem_top))⟩
    obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := F) (S : Set M)
    have := (S.finite_toSet.subset ht).fintype
    refine ⟨_, Subtype.val ∘ (Fintype.equivFin t).symm, hb.1.comp _ (Equiv.injective _), ?_⟩
    rw [(Equiv.surjective _).range_comp]
    refine aux_lem_27069 S.finite_toSet (eq_top_iff.2 fun z _ => (aux_iff_lem_1368 _ _ z).2 ?_)
      fun z _ => hb.isAlgebraic_field.1 z
    exact adjoin.mono F _ _ subset_union_right (hS ▸ mem_top)
  · obtain ⟨T, hT⟩ := hx.aux_sym_1281
    refine aux_lem_27069 ((finite_range x).union T.finite_toSet)
      (eq_top_iff.2 fun z _ => (aux_iff_lem_1368 _ _ z).2 (adjoin.mono F _ _ subset_union_right (hT ▸ mem_top)))
      fun z _ => by_contra fun hz => ?_
    simpa using hE F M _ _ _ x (option_lem_13 hy hz) fun _ => hx.aux_sym_299 _

theorem aux_lem_30364 : auxDef_593 := by
  intro hE F M E _ _ _ _ _ _ _ r x S z hx hz hm u u' hu
  by_contra hu'
  have h1 := option_lem_13 hz (u := algebraMap M E u) fun h => hu ((aux_iff_lem_217 _ _ _).1 h)
  have h2 := option_lem_13 h1 (u := algebraMap M E u') fun h => hu' (by
    rwa [option_eq_lem_4, aux_iff_lem_217, ← union_assoc, ← aux_iff_lem_217] at h)
  have hM : ∀ c, IsAlgebraic (adjoin (adjoin F S) (range (algebraMap M E ∘ x))) (algebraMap M E c) := fun c => by
    rw [aux_iff_lem_217, range_comp]
    exact aux_lem_18200 subset_union_right (aux_lem_2838 (IsScalarTower.toAlgHom F M E) (hx.aux_sym_299 c))
  have := hE _ E _ _ _ (algebraMap M E ∘ x) h2 (by
    rintro (_ | _ | j)
    exacts [hM _, hM _, aux_lem_25379 hM (fun w hw => aux_lem_4536
      ((aux_iff_lem_1368 _ _ _).2 (subset_adjoin _ _ (.inl hw)))) (hm j)])
  simp at this

theorem aux_lem_27274 : auxDef_10226 := by
  intro F M E _ _ _ _ _ _ _ σ τ x W hx hW
  have hs := aux_lem_27694 (hx.free.sumElim_comp hW.free) (range .inl) .inr Sum.inr_injective (by simp)
  rw [← range_comp] at hs
  refine ⟨hs, ?_⟩
  obtain ⟨T, hT⟩ := hx.aux_sym_1281
  let f := IsScalarTower.toAlgHom F M E
  have hr : (range fun i => algebraMap M E (x i)) = f '' range x := range_comp f x
  rw [aux_iff_lem_1517, hr]
  refine aux_lem_27069 (T.finite_toSet.image f) (eq_top_iff.2 fun z _ => (aux_iff_lem_1368 _ _ z).2 ?_) ?_
  · have hz : z ∈ adjoin M (range W) := hW.top ▸ mem_top
    refine (Subfield.closure_le (t := (adjoin F _).toSubfield)).2 ?_ hz
    rintro _ (⟨c, rfl⟩ | hc)
    · refine adjoin.mono F _ _ ?_ (aux_mem_lem_1837 f (z := c) (hT ▸ mem_top))
      rw [union_assoc, image_union]
      exact subset_union_right
    · exact subset_adjoin _ _ (.inl (.inl hc))
  · rintro _ ⟨c, -, rfl⟩
    exact aux_lem_18200 subset_union_right (aux_lem_2838 f (hx.aux_sym_299 c))

theorem aux_lem_23379 : auxDef_11919 := by
  intro hB hR hF F M E _ _ _ _ _ _ _ m x W A hx hW hA
  have h := (hB _ E).2 m _ _ (hR F M E _ _ x W hx hW) (hF F M E m x W A hx hW hA)
  refine ⟨aux_lem_21537 (hW.free.restrictScalars (algebraMap F M).injective) h.free, ?_⟩
  rw [aux_sym_283, Sum.elim_range, ← aux_iff_lem_1517]
  exact h.fin

end aux_sym_5167.AuxNs727.AuxNs266

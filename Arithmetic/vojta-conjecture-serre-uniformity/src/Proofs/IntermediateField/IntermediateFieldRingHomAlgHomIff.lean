module
public import Proofs.IntermediateField.IntermediateFieldFinrankRingHom3

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace aux_sym_6463.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [aux_sym_6047 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [aux_sym_6047 k'' G]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem alg_hom_iff_lem_62 (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L] (t : F) :
    FiniteDimensional k⟮t⟯ L ↔ FiniteDimensional k⟮algebraMap F L t⟯ L := by
  have h : k⟮t⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let e := ((k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).trans (equivOfEq h)).toRingEquiv
  refine ⟨fun _ => Module.Finite.of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun _ => rfl),
    fun _ => Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl L) (RingHom.ext fun x => ?_)⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rfl

theorem aux_sym_328.aux_sym_369 {m : aux_sym_328 k F k' E} (h : m.aux_sym_377 = 1) : m.AuxNs454 ∧ Function.Bijective m.aux_sym_81 ∧
    aux_sym_2928 k F = aux_sym_2928 k' E ∧ (∀ Q, m.pull (aux_sym_283 (m.aux_sym_81 Q)) = aux_sym_283 Q) ∧
    ∀ D, aux_sym_284 (m.pull D) = aux_sym_284 D := by
  classical
  have aux_sym_4369 : m.AuxNs454 := fun Q => by
    have s := m.sum_eq_lem_221 (m.aux_sym_81 Q)
    have f := m.aux_lem_16053 (m.aux_sym_81 Q)
    rw [h, show (∑ᶠ (Q') (_ : m.aux_sym_81 Q' = m.aux_sym_81 Q), m.e Q') = ∑ Q' ∈ f.toFinset, m.e Q' from
      finsum_mem_eq_finite_toFinset_sum _ f] at s
    have := Finset.single_le_sum (f := m.e) (s := f.toFinset) (fun i _ => (m.aux_sym_1729 i).le)
      (show Q ∈ f.toFinset by simp)
    have := m.aux_sym_1729 Q
    omega
  have inj : Function.Injective m.aux_sym_81 := fun Q Q' e => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((aux_sym_4369.card (m.aux_sym_81 Q')).trans h)
    exact (Set.mem_singleton_iff.1 (ha.le e)).trans (Set.mem_singleton_iff.1 (ha.le rfl)).symm
  have aux_sym_625 := m.aux_iff_lem_962.1 h
  have hh : ∀ D, aux_sym_284 (m.pull D) = aux_sym_284 D := fun D => by
    let j : aux_sym_2217 D →+ aux_sym_2217 (m.pull D) :=
      { toFun := fun f => ⟨m.φ f, (m.aux_iff_lem_1037 D f).2 f.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have aux_sym_8152 : Function.Bijective j := ⟨fun a b e => Subtype.ext (m.φ.injective (congrArg Subtype.val e)),
      fun g => (aux_sym_625 g).elim fun f hf => ⟨⟨f, (m.aux_iff_lem_1037 D f).1 (hf ▸ g.2)⟩, Subtype.ext hf⟩⟩
    exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv m.σ (AddEquiv.ofBijective j aux_sym_8152) m.σ.bijective
      fun r f => Subtype.ext (by
        change m.φ (r • f.1) = m.σ r • m.φ f.1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, m.comm])).symm
  refine ⟨aux_sym_4369, ⟨inj, m.aux_surjective_lem_15⟩, ?_, fun Q => Finsupp.ext fun Q' => ?_, hh⟩
  · obtain ⟨N, hN⟩ := aux_lem_13607 (k := k') (F := E)
    refine (AuxNs3968.eq ⟨N, fun D hD => ?_⟩).symm
    have e : (m.pull D).degree = D.degree := by rw [m.aux_eq_lem_4986, h, Nat.cast_one, one_mul]
    rw [← hh, ← e]
    exact hN _ (e ▸ hD)
  · rw [m.aux_eq_lem_14644, aux_sym_4369 Q', one_mul, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr inj.eq_iff rfl rfl

theorem aux_sym_328.aux_eq_lem_12325 {m n : aux_sym_328 k F k' E} (hσ : m.σ = n.σ) (h : {Q | m.aux_sym_81 Q = n.aux_sym_81 Q}.Infinite) :
    m = n := by
  refine aux_sym_328.ext (RingHom.ext fun f => ?_) hσ
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  by_contra c
  refine h ((((aux_lem_573 (k := k') ((map_ne_zero m.φ).2 hf)).union
    (aux_lem_573 (k := k') ((map_ne_zero n.φ).2 hf))).union
    (aux_lem_573 (k := k') (sub_ne_zero.2 c))).subset fun Q hQ => ?_)
  by_contra q
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
  have a := Q.aux_lem_12156 q.1.1.le
  have b := Q.aux_lem_12156 q.1.2.le
  rw [m.aux_lem_7174, hσ, show m.aux_sym_81 Q = n.aux_sym_81 Q from hQ, ← n.aux_lem_7174] at a
  have := Q.1.map_sub_lt a b
  rw [sub_sub_sub_cancel_right, q.2] at this
  exact this.false

theorem aux_sym_6047.aux_sym_60 (L : IntermediateField k F) (hL : L ≠ ⊥) : aux_sym_6047 k L := by
  obtain ⟨t, t1, t2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hL)
  have tr : Transcendental k t := alg_hom_iff_lem_7.2 fun e => t2 (IntermediateField.mem_bot.2 e)
  have := (alg_hom_iff_lem_62 (k := k) F (⟨t, t1⟩ : L)).2 (aux_lem_9664 tr)
  exact ⟨⟨t, t1⟩, (transcendental_algebraMap_iff (algebraMap L F).injective).1 tr,
    Module.Finite.of_injective (IsScalarTower.toAlgHom _ L F).toLinearMap (algebraMap L F).injective⟩

omit [IsAlgClosed k] in
theorem aux_sym_6047.ext (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] : aux_sym_6047 k L := by
  obtain ⟨t, t1, t2⟩ := aux_sym_6047.ex (k := k) (F := F)
  exact ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 t1,
    (alg_hom_iff_lem_62 L t).1 (Module.Finite.trans F L)⟩

end aux_sym_6463.V

end

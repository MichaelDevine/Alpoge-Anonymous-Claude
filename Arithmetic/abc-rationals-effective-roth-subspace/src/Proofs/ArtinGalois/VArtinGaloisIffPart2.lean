module
public import Proofs.ArtinGalois.VArtinGaloisNe

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace ArtinGaloisNs1868.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [CoreArithmeticNs2252 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [CoreArithmeticNs2252 k'' G]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_iff_lem_766 (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L] (t : F) :
    FiniteDimensional k⟮t⟯ L ↔ FiniteDimensional k⟮algebraMap F L t⟯ L := by
  have h : k⟮t⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let e := ((k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).trans (equivOfEq h)).toRingEquiv
  refine ⟨fun _ => Module.Finite.of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun _ => rfl),
    fun _ => Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl L) (RingHom.ext fun x => ?_)⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rfl

theorem ArtinGaloisNs82.prime_spectrum_ideal_norm_ideal_le_lem_2 {m : ArtinGaloisNs82 k F k' E} (h : m.deg_ne_lem = 1) : m.ArtinGaloisNs90 ∧ Function.Bijective m.tensor_liouville_le_lem_2 ∧
    genus k F = genus k' E ∧ (∀ Q, m.pull (IsConvexMeasureExistsPred2 (m.tensor_liouville_le_lem_2 Q)) = IsConvexMeasureExistsPred2 Q) ∧
    ∀ D, tensorLiouvilleDef_12 (m.pull D) = tensorLiouvilleDef_12 D := by
  classical
  have measurableDef_2 : m.ArtinGaloisNs90 := fun Q => by
    have s := m.sum_eq_lem_652 (m.tensor_liouville_le_lem_2 Q)
    have f := m.abs_eq_lem_744 (m.tensor_liouville_le_lem_2 Q)
    rw [h, show (∑ᶠ (Q') (_ : m.tensor_liouville_le_lem_2 Q' = m.tensor_liouville_le_lem_2 Q), m.e Q') = ∑ Q' ∈ f.toFinset, m.e Q' from
      finsum_mem_eq_finite_toFinset_sum _ f] at s
    have := Finset.single_le_sum (f := m.e) (s := f.toFinset) (fun i _ => (m.polynomial_rings_lt_lem_40 i).le)
      (show Q ∈ f.toFinset by simp)
    have := m.polynomial_rings_lt_lem_40 Q
    omega
  have inj : Function.Injective m.tensor_liouville_le_lem_2 := fun Q Q' e => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((measurableDef_2.card (m.tensor_liouville_le_lem_2 Q')).trans h)
    exact (Set.mem_singleton_iff.1 (ha.le e)).trans (Set.mem_singleton_iff.1 (ha.le rfl)).symm
  have artin_galois_eq_of_matrix_lem := m.finrank_surj_iff_lem.1 h
  have hh : ∀ D, tensorLiouvilleDef_12 (m.pull D) = tensorLiouvilleDef_12 D := fun D => by
    let j : matrixDef_200 D →+ matrixDef_200 (m.pull D) :=
      { toFun := fun f => ⟨m.φ f, (m.artin_galois_iff_lem_396 D f).2 f.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have norm_exists_lem_166 : Function.Bijective j := ⟨fun a b e => Subtype.ext (m.φ.injective (congrArg Subtype.val e)),
      fun g => (artin_galois_eq_of_matrix_lem g).elim fun f hf => ⟨⟨f, (m.artin_galois_iff_lem_396 D f).1 (hf ▸ g.2)⟩, Subtype.ext hf⟩⟩
    exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv m.σ (AddEquiv.ofBijective j norm_exists_lem_166) m.σ.bijective
      fun r f => Subtype.ext (by
        change m.φ (r • f.1) = m.σ r • m.φ f.1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, m.comm])).symm
  refine ⟨measurableDef_2, ⟨inj, m.surj_eq_lem_14⟩, ?_, fun Q => Finsupp.ext fun Q' => ?_, hh⟩
  · obtain ⟨N, hN⟩ := matrix_linear_eq_lem_5728 (k := k') (F := E)
    refine (Genus.eq ⟨N, fun D hD => ?_⟩).symm
    have e : (m.pull D).degree = D.degree := by rw [m.matrix_linear_eq_lem_4196, h, Nat.cast_one, one_mul]
    rw [← hh, ← e]
    exact hN _ (e ▸ hD)
  · rw [m.core_arithmetic_eq_lem_22726, measurableDef_2 Q', one_mul, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr inj.eq_iff rfl rfl

theorem ArtinGaloisNs82.artin_galois_eq_of_abs_lem_22 {m n : ArtinGaloisNs82 k F k' E} (hσ : m.σ = n.σ) (h : {Q | m.tensor_liouville_le_lem_2 Q = n.tensor_liouville_le_lem_2 Q}.Infinite) :
    m = n := by
  refine ArtinGaloisNs82.ext (RingHom.ext fun f => ?_) hσ
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  by_contra c
  refine h ((((convex_measure_lt_lem_4 (k := k') ((map_ne_zero m.φ).2 hf)).union
    (convex_measure_lt_lem_4 (k := k') ((map_ne_zero n.φ).2 hf))).union
    (convex_measure_lt_lem_4 (k := k') (sub_ne_zero.2 c))).subset fun Q hQ => ?_)
  by_contra q
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
  have a := Q.schemes_curves_le_lem_178 q.1.1.le
  have b := Q.schemes_curves_le_lem_178 q.1.2.le
  rw [m.witt_subspace_eq_lem_746, hσ, show m.tensor_liouville_le_lem_2 Q = n.tensor_liouville_le_lem_2 Q from hQ, ← n.witt_subspace_eq_lem_746] at a
  have := Q.1.map_sub_lt a b
  rw [sub_sub_sub_cancel_right, q.2] at this
  exact this.false

theorem CoreArithmeticNs2252.core_arithmetic_prop_lem_12 (L : IntermediateField k F) (hL : L ≠ ⊥) : CoreArithmeticNs2252 k L := by
  obtain ⟨t, t1, t2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hL)
  have tr : Transcendental k t := artin_galois_iff_lem_116.2 fun e => t2 (IntermediateField.mem_bot.2 e)
  have := (artin_galois_iff_lem_766 (k := k) F (⟨t, t1⟩ : L)).2 (separable_exists_lem_6 tr)
  exact ⟨⟨t, t1⟩, (transcendental_algebraMap_iff (algebraMap L F).injective).1 tr,
    Module.Finite.of_injective (IsScalarTower.toAlgHom _ L F).toLinearMap (algebraMap L F).injective⟩

omit [IsAlgClosed k] in
theorem CoreArithmeticNs2252.ext (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] : CoreArithmeticNs2252 k L := by
  obtain ⟨t, t1, t2⟩ := CoreArithmeticNs2252.ex (k := k) (F := F)
  exact ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 t1,
    (artin_galois_iff_lem_766 L t).1 (Module.Finite.trans F L)⟩

end ArtinGaloisNs1868.V

end

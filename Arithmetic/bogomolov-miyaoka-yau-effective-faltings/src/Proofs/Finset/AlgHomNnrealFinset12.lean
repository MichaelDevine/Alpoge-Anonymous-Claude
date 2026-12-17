import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_11232 : auxDef_7858 := by
  intro cl hK hN hI hF k F _ _ _ _ X hg E E' i s hs hs0
  obtain ⟨hloc, aux_sym_6199⟩ := hK k F X
  obtain ⟨r, u, q, hu, hq, h_step_15817, h_step_49614, rfl⟩ := hN k F F _ _ s hs.1
  have := cl.fld_2430 k F
  obtain ⟨l₀, -⟩ := Finset.nonempty_of_sum_ne_zero hs0
  obtain ⟨Q, hQ⟩ := (Set.finite_iUnion fun l => cl.fld_2726 k F _ (hq.ne_zero l)).exists_notMem
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hQ
  have hg0 : ∑ l, Q.val (q l) • u l ≠ 0 := fun h =>
    (Q.aux_iff_lem_31 cl (hq.ne_zero l₀) (Or.inr (hQ l₀).ge)).2 (hQ l₀) (Fintype.linearIndependent_iff.1 hu _ h l₀)
  obtain ⟨P, hP⟩ := (((Set.finite_iUnion fun l => cl.fld_2726 k F _ (hu.ne_zero l)).union
    (cl.fld_2726 k F _ hg0)).insert Q).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not] at hP
  obtain ⟨σ, hσ, T, hT, hfix⟩ := hI k F X hg P Q hP.1
  have aux_sym_8600 : Algebra.TensorProduct.productMap (AlgHom.id k F) (σ : F →ₐ[k] F) (∑ l, u l ⊗ₜ[k] q l) =
      ∑ l, u l * σ (q l) := by simp
  have h0 : ∑ l, u l * σ (q l) ≠ 0 := fun h => by
    have : P.aux_decl_218 1 (∑ l, u l * σ (q l) - ∑ l, Q.val (q l) • u l) := by
      rw [← Finset.sum_sub_distrib]
      refine P.sum_mem_of_finset_lem_38 cl.aux_sym_3120 _ _ _ fun l _ => ?_
      have h1 : P.aux_decl_218 1 (σ (q l - algebraMap k F (Q.val (q l)))) :=
        (Q.alg_hom_lem_99 cl (Or.inr (hQ l).ge)).imp (fun h => by rw [h, map_zero]) fun h => by rwa [hσ]
      have h2 := P.aux_sym_1014 cl.aux_sym_7194 (Or.inr (hP.2.1 l).ge) h1
      rwa [zero_add, map_sub, σ.commutes, mul_sub, mul_comm _ (algebraMap k F _), ← Algebra.smul_def] at h2
    rw [h, zero_sub, P.aux_iff_lem_967 (neg_ne_zero.2 hg0), P.aux_sym_285 cl.aux_sym_7194, hP.2.2] at this
    omega
  let φ : AuxNs1877 k F F := ⟨σ.toRingEquiv, .refl k, σ.commutes⟩
  let τ := Equiv.ofBijective _ (aux_sym_9762.aux_bijective_lem_27 φ)
  have tr : ∀ R f, (τ R).aux_sym_61 (σ f) = R.aux_sym_61 f := fun R f => (cl.fld_2163 k F F φ R f).1
  have mem : ∑ l, u l * σ (q l) ∈ aux_sym_2217 k (E + E'.equivMapDomain τ) := sum_mem fun l _ =>
    (aux_sym_6199 E).2.1 _ _ (h_step_15817 l) _ ((cl.aux_sym_3971 k F _ _).2 fun R => by
      obtain ⟨R, rfl⟩ := τ.surjective R
      rw [Finsupp.equivMapDomain_apply, τ.symm_apply_apply]
      exact Or.inr (tr R _ ▸ (R.aux_iff_lem_967 (hq.ne_zero l)).1 ((cl.aux_sym_3971 k F _ _).1 (h_step_49614 l) R)))
  have bound := (aux_sym_6199 _).2.2.2.2.2.1 _ mem h0 T
  have deg : AuxNs84.aux_sym_377 (E'.equivMapDomain τ) = E'.aux_sym_377 := Finsupp.sum_equivMapDomain _ _ _
  rw [aux_lem_25787, deg] at bound
  refine le_trans ?_ ((Finset.card_nsmul_le_sum T _ (i : ℤ) fun R hR => ?_).trans bound)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
  · have e : τ R = R := aux_eq_lem_1796 (by
      ext f
      obtain ⟨f, rfl⟩ := σ.surjective f
      rw [cl.aux_sym_1768, cl.aux_sym_1768, aux_sym_9762.aux_decl_218, aux_sym_9762.aux_decl_218, tr, hfix R hR])
    have := hF k F X σ R (-E R) (-E' R) i (hfix R hR) _ ⟨aux_lem_19508
      (fun f hf => (hloc _ _ _).2 ((cl.aux_sym_3971 k F _ _).1 hf R))
      (fun f hf => (hloc _ _ _).2 ((cl.aux_sym_3971 k F _ _).1 hf R)) hs.1, hs.2⟩
    rw [aux_sym_8600, R.aux_iff_lem_967 h0] at this
    rw [Finsupp.add_apply, Finsupp.equivMapDomain_apply, τ.symm_apply_eq.2 e.symm]
    omega

end aux_sym_5167.AuxNs6291.AuxNs417

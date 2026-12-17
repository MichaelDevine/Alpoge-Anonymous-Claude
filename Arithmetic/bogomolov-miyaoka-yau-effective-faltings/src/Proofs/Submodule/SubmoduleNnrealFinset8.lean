import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_14087 : auxDef_5589 := by
  intro cl hK k F _ _ _ _ X A B M h_step_5088 hbase aux_sym_8921 f hf
  have hinf : Infinite k := by
    have := (‹AuxNs699 k F›).fld_2218
    exact Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : Infinite (aux_sym_9762 k F) := cl.fld_2430 k F
  obtain ⟨P0⟩ : Nonempty (aux_sym_9762 k F) := inferInstance
  obtain ⟨s, h_step_35520, hs0, -⟩ := hbase P0
  have hsA := h_step_5088 h_step_35520
  have h_step_44731 : {P : aux_sym_9762 k F | P.aux_sym_61 s + A P ≠ 0}.Finite := by
    refine ((cl.fld_2726 k F s hs0).union A.support.finite_toSet).subset fun P hP => ?_
    simp only [Set.mem_setOf_eq] at hP
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h
    obtain ⟨h1, h2⟩ := h
    exact hP (by omega)
  let p : Option (aux_sym_9762 k F) → Submodule k M := fun i =>
    i.elim ⊥ fun P => (aux_sym_2217 k (A - Finsupp.single P 1)).comap M.subtype
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | P)
    · intro h
      have hmem : (⟨s, h_step_35520⟩ : M) ∈ p none := by
        rw [h]
        exact Submodule.mem_top
      change (⟨s, h_step_35520⟩ : M) ∈ (⊥ : Submodule k M) at hmem
      rw [Submodule.mem_bot] at hmem
      exact hs0 (congrArg Subtype.val hmem)
    · intro h
      obtain ⟨s', h_step_36971, h_step_44136, h_step_34201⟩ := hbase P
      have hmem : (⟨s', h_step_36971⟩ : M) ∈ p (some P) := by
        rw [h]
        exact Submodule.mem_top
      change s' ∈ aux_sym_2217 k (A - Finsupp.single P 1) at hmem
      rw [cl.aux_sym_3971] at hmem
      have h1 := (P.aux_iff_lem_967 h_step_44136).1 (hmem P)
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h1
      omega
  have hcard : (((insert none (h_step_44731.toFinset.map Function.Embedding.some)).card : ℕ) : ℕ∞) < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.coe_lt_top _
  obtain ⟨t, -, ht⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt _ p hp hcard)
  have ht' : ∀ i ∈ insert none (h_step_44731.toFinset.map Function.Embedding.some), t ∉ p i :=
    fun i hi hti => ht (Set.mem_iUnion₂.2 ⟨i, hi, hti⟩)
  have aux_sym_9449 : (t : F) ≠ 0 := by
    intro h0
    apply ht' none (Finset.mem_insert_self _ _)
    change t ∈ (⊥ : Submodule k M)
    rw [Submodule.mem_bot]
    exact Subtype.ext h0
  have htA := h_step_5088 t.2
  have h_step_4691 : ∀ P : aux_sym_9762 k F, P.aux_sym_61 s + A P = 0 ∨ P.aux_sym_61 (t : F) + A P = 0 := by
    intro P
    by_cases hP : P.aux_sym_61 s + A P = 0
    · exact Or.inl hP
    right
    have h_step_8033 : P ∈ h_step_44731.toFinset := h_step_44731.mem_toFinset.2 hP
    have hn : (t : F) ∉ aux_sym_2217 k (A - Finsupp.single P 1) := fun hmem => ht' (some P)
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h_step_8033)) hmem
    rw [cl.aux_sym_3971] at hn
    obtain ⟨Q, hQ⟩ := not_forall.1 hn
    have h_step_19624 := htA
    rw [cl.aux_sym_3971] at h_step_19624
    have hQP : Q = P := by
      by_contra aux_sym_8036
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm aux_sym_8036] using h_step_19624 Q
    subst hQP
    have h1 := (Q.aux_iff_lem_967 aux_sym_9449).1 (h_step_19624 Q)
    have h2 : ¬ (-((A - Finsupp.single Q 1 : AuxNs84 k F) Q) ≤ Q.aux_sym_61 (t : F)) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := cl.fld_2876 k F A B s t hsA htA hs0 aux_sym_9449 h_step_4691 aux_sym_8921 f hf
  exact Submodule.add_mem _ (Submodule.mul_mem_mul h_step_35520 hu) (Submodule.mul_mem_mul t.2 aux_sym_6589)

end aux_sym_5167.AuxNs6291.AuxNs417

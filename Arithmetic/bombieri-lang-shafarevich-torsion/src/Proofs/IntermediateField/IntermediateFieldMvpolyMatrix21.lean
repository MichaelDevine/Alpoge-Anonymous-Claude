import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq21
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq18
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq8
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly8
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero8
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixNe
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace aux_sym_10004.AuxNs6173
open MvPolynomial hiding funext
open IntermediateField Matrix aux_sym_10583
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
theorem aux_lem_24002 : auxDef_692 := fun k ι _ _ _ _ _ k₀ d e l F G hc hF aux_sym_7933 hG ⟨g, G', aux_sym_6713, h1, h2, h3⟩ => by
  refine hF.aux_decl_209 hc aux_sym_6713 fun c ⟨a, b, lt, p⟩ i => hc.aux_sym_208 fun D hD => ?_
  have z : ∀ j, aux_decl_368 D (G' j) = 0 := fun j => MvPolynomial.ext _ _ fun α => (coeff_eq_of_mvpoly_lem_38 D _ α).trans (hD _ (h2 j α))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_7933.ne'
  have q : Function.IsPeriodicPt (AuxNs283 F) n ((AuxNs283 F)^[b] (g *ᵥ c)) := (Function.iterate_add_apply _ _ _ _).symm.trans p
  exact h1.aux_sym_10941 D z c ((AuxStruct28.conj aux_sym_6713 h3 c).1 ⟨n + b, b, lt, by
    rw [hG, ← Function.iterate_mul, ← Function.iterate_mul, mul_add, Function.iterate_add_apply, add_one_mul l b,
      Function.iterate_add_apply]
    exact (q.apply_iterate _).const_mul _⟩) i

section
variable {τ Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {x : ι → Ω} {φ : Ω →ₐ[k] Ω} {v : τ → Ω}
theorem Lift.aux_decl_209 [Nontrivial ι] (l : Lift F x φ) (h : aux_sym_328 d F) (hc : AuxNs2883 k₀)
    (aux_sym_6589 : ∀ r ∈ aux_sym_138 x, IsAlgebraic (adjoin k (Set.range v)) r) (H : ∀ D, aux_sym_9773 k₀ D → ∃ E : aux_sym_10287 Ω,
      (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ((∀ c, (aux_sym_4629 (RingEquiv.ofBijective φ (l.aux_lem_472 h)) E - E)
        (algebraMap k Ω c) = 0) → ∀ i, (aux_sym_4629 (RingEquiv.ofBijective φ (l.aux_lem_472 h)) E - E) (v i) = 0)) : auxDef_3446 k₀ d F := by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine h.desc' hc fun D hD => ?_
  obtain ⟨E, e1, e2⟩ := H D hD
  have aux_sym_7858 : ∀ c, (aux_sym_4629 (RingEquiv.ofBijective φ (l.aux_lem_472 h)) E - E) (algebraMap k Ω c) = 0 := fun c => (aux_lem_15953 _ _ _ _).2 (by
    rw [zero_add]
    show E (φ (algebraMap k Ω c)) = φ (E (algebraMap k Ω c))
    rw [φ.commutes, e1, φ.commutes])
  obtain ⟨u, u1, aux_sym_8753⟩ := l.aux_sym_3958 h D E e1 fun r hr => by
    have := (aux_lem_15953 _ _ _ _).1 (aux_decl_178 _ aux_sym_7858 (Set.forall_mem_range.2 (e2 aux_sym_7858)) (aux_sym_6589 r hr))
    rw [zero_add] at this
    exact this
  obtain ⟨η, h1, h2⟩ := h.aux_decl_80 _ (fun i => of_mvpoly_lem_367 D (h.hom i)) u u1 aux_sym_8753
  exact h.aux_sym_6598 D η h1 h2
end

theorem aux_lem_1821 : auxDef_12274 := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l aux_sym_6589 hp => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine l.aux_decl_209 h hc aux_sym_6589 fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun _ i => (aux_lem_15953 _ _ _ _).2 ?_⟩
  rw [show E (v i) = 0 from e.2 (.inl i), add_zero, map_zero]
  exact e.2 (.inr i)

theorem aux_lem_10590 : auxDef_13449 := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l aux_sym_6589 hp hk ht ⟨s, s0, hs⟩ => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  by_cases c : ∀ ξ : aux_sym_10287 Ω, (∀ c, ξ (algebraMap k Ω c) = 0) → (∀ i, ∃ c : k, ξ (v i) = c • v i) → ∀ i, ξ (v i) = 0
  · refine .inl (l.aux_decl_209 h hc aux_sym_6589 fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun z => c _ z fun i => ?_⟩)
    obtain ⟨j, a, ha⟩ := hk i
    refine ⟨D a / a, (aux_lem_15953 _ _ _ _).2 ?_⟩
    have a0 : D a / a * a = D a := div_mul_cancel_of_imp fun z => by rw [z, map_zero]
    rw [e.2 i, add_zero]
    show E (φ (v i)) = φ ((D a / a) • v i)
    have m : φ ((D a / a) • v i) = (D a / a) • φ (v i) := φ.toLinearMap.map_smul _ _
    rw [m, ha, smul_smul, a0, Algebra.smul_def, Algebra.smul_def, E.leibniz, e.2, e.1, smul_zero, zero_add,
      smul_eq_mul, mul_comm]
  push Not at c
  obtain ⟨ξ, x1, aux_sym_9368, i₀, aux_sym_9616⟩ := c
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_5382 ht s s0 hs ξ x1 aux_sym_9368 i₀ aux_sym_9616
  exact .inr ⟨u, u1, aux_sym_8753, aux_sym_10939 (RingEquiv.ofBijective φ (l.aux_lem_472 h)) (.refl k) φ.commutes hk, aux_sym_10939⟩

end
end aux_sym_10004.AuxNs6173

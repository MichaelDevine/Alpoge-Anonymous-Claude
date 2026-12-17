import Proofs.IntermediateField.IntermediateFieldMvpolyTraceDefs
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly28
import Proofs.MvPolynomial.MvpolyLocalRingPrime
set_option autoImplicit false

noncomputable section
namespace AuxNs5267.aux_sym_9203
open IsLocalRing Filter aux_sym_10583 AuxNs AuxNs5267.aux_sym_9203.M
open AuxNs5267.aux_sym_2504 (aux_sym_4713)
open AuxNs5267.aux_sym_2504.M (aux_decl_298 aux_eq_lem_2952 aux_sym_208 aux_sym_5818 eq_zero_of_alg_hom_comap_lem_2)
theorem M.aux_lem_440 {V : ℕ → ValuationSubring aux_sym_7787} (hV : ∀ p : ℕ, p.Prime → (V p).valuation p < 1) : auxDef_10920 V := fun σ _ P i => by
  have := Fintype.ofFinite σ
  obtain ⟨n, n0, h⟩ := of_mvpoly_lem_190 i
  refine (eventually_gt_atTop n).mono fun p l q t e => ?_
  obtain ⟨t', e1, e2⟩ := mvpoly_local_ring_eq_of_coeff_lem (V p) P fun m => by rw [← e, MvPolynomial.coeff_map]; exact (t.coeff m).2
  rw [MvPolynomial.map_injective _ Subtype.val_injective (e.trans e1.symm), e2]
  exact h p q (Nat.not_dvd_of_pos_of_lt n0 l) _ (hV p q)
theorem M.aux_sym_5923 (k K : Type) [Field k] [Field K] [Algebra k K] [r : aux_sym_7723 k K] : aux_sym_9784 k K := ⟨r.fg, r.reg⟩
theorem aux_lem_87 {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] : auxDef_229 k := by
  obtain ⟨_, V, _, _, hV⟩ := aux_sym_4392 k
  refine ⟨fun K _ _ => aux_sym_4396 k V K, aux_decl_298 (.of_forall fun p q => (aux_sym_3824 aux_sym_8562 q (hV p q)).1.lt),
    fun K _ _ _ a => aux_decl_298 ((aux_sym_208 (aux_lem_4668 (aux_sym_5923 k K)).2 a).mono fun p h q => h _ (aux_sym_3824 (aux_sym_5923 k K) q (hV p q)).1),
    fun K K' _ _ _ _ _ _ α => aux_decl_298 ((ring_hom_prime_lt_of_alg_hom_lem (aux_sym_5923 k K) (aux_lem_440 hV) (aux_sym_5923 k K') α).mono fun p h q => h q (hV p q)),
    fun K K' ι _ _ _ _ _ _ _ _ _ g hg => aux_decl_298 ?_, fun K ι _ _ _ _ z hz => aux_decl_298 ?_⟩
  · obtain ⟨f, b⟩ := aux_lem_4668 (aux_sym_5923 k K')
    have := Fintype.ofFinite ι
    filter_upwards [alg_hom_eventually_le_of_lin_indep_lem (aux_sym_5923 k K') (aux_lem_440 hV) b (aux_sym_5923 k K) hg, eventually_all.2 fun i => aux_sym_208 b (g i)] with p h m q o
    have G := aux_sym_3824 (aux_sym_5923 k K') q (hV p q)
    lift g to ι → aux_sym_4396 k V K' p using fun i => m i _ G.1
    exact Fintype.linearIndependent_iff.2 fun c e => eq_zero_of_alg_hom_comap_lem_2 o.aux_sym_2756.1 (β := o.β) (fun a k => ((congrArg o.β (aux_eq_lem_2952 _ a)).symm.trans
      (o.aux_sym_2756.2 a)).trans (aux_eq_lem_2952 _ ⟨_, k⟩)) (fun c _ l i => (h _ G c i).trans_lt l) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (aux_eq_lem_2952 _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := aux_lem_4668 (aux_sym_5923 k K)
    filter_upwards [aux_sym_5818 b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (aux_sym_3824 (aux_sym_5923 k K) q (hV p q)).1
    lift z to ι → aux_sym_4396 k V K p using h.mem
    rw [show (aux_sym_4713 (aux_sym_4396 k V K p) ∘ fun i => (z i : K)) = _ from funext fun i => aux_eq_lem_2952 _ (z i)]
    let _ : Algebra (ResidueField (aux_sym_4396 k V k p)) (ResidueField (aux_sym_4396 k V K p)) := o.β.toAlgebra
    exact aux_lem_33319 h _
end AuxNs5267.aux_sym_9203

import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs7
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq6
import Proofs.IntermediateField.IntermediateFieldValuationDerivation14
set_option autoImplicit false

noncomputable section
namespace AuxNs5267.aux_sym_2504
open MvPolynomial Filter IsLocalRing aux_sym_10583 AuxNs M
theorem M.aux_lem_440 : auxDef_10920 := aux_lem_10234 fun σ _ P i => by
  have := Fintype.ofFinite σ
  refine (of_mvpoly_lem_190 i).imp fun n h => ⟨h.1, fun p q l V v => (congrArg Irreducible ?_).mp (h.2 p q l V v)⟩
  rw [mvpolyCoeffSumDef_10, support_map_of_injective _ (Int.castRingHom aux_sym_7787).injective_int]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_monomial, coeff_map]
  exact congrArg _ ((dif_pos (intCast_mem V _)).trans (map_intCast (residue V) _))
theorem M.aux_sym_5923 (K : Type) [Field K] [r : aux_sym_7723 K] : SubfieldStruct2 K := aux_lem_2419 r.fg r.reg
theorem M.aux_eq_lem_2952 {K : Type} [Field K] (O : ValuationSubring K) (a : O) : aux_sym_4713 O a = residue O a := dif_pos a.2
theorem M.aux_decl_298 {P : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → P p) : ∀ᶠ p in aux_sym_8188, P p := eventually_inf_principal.2 h
theorem aux_lem_87 : auxDef_229 := by
  refine ⟨@W, aux_decl_298 (.of_forall fun p q => (aux_sym_7356 aux_lem_17346 q).lt), fun K _ _ a => aux_decl_298 ((aux_sym_208 (aux_lem_24375 (aux_sym_5923 K)).2 a).mono fun p h q => h _ (aux_sym_7356 (aux_sym_5923 K) q)),
    fun K K' _ _ _ _ α => aux_decl_298 (of_ring_hom_lem_53 (aux_sym_5923 K) aux_lem_440 (aux_sym_5923 K') α), fun K K' ι _ _ _ _ _ _ g hg => aux_decl_298 ?_, fun K ι _ _ _ z hz => aux_decl_298 ?_⟩
  · obtain ⟨f, b⟩ := aux_lem_24375 (aux_sym_5923 K')
    have := Fintype.ofFinite ι
    filter_upwards [aux_sym_294 (aux_sym_5923 K') aux_lem_440 b (aux_sym_5923 K) hg, eventually_all.2 fun i => aux_sym_208 b (g i)] with p h m q o
    lift g to ι → W K' p using fun i => m i _ (aux_sym_7356 (aux_sym_5923 K') q)
    exact Fintype.linearIndependent_iff.2 fun c e => eq_zero_of_alg_hom_comap_lem_2 o.aux_sym_2756.1 (β := o.β) (fun a k => ((congrArg o.β (aux_eq_lem_2952 _ a)).symm.trans
      (o.aux_sym_2756.2 a)).trans (aux_eq_lem_2952 _ ⟨_, k⟩)) (h _ (aux_sym_7356 (aux_sym_5923 K') q)) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (aux_eq_lem_2952 _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := aux_lem_24375 (aux_sym_5923 K)
    filter_upwards [aux_sym_5818 b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (aux_sym_7356 (aux_sym_5923 K) q)
    lift z to ι → W K p using h.mem
    rw [show (aux_sym_4713 (W K p) ∘ fun i => (z i : K)) = _ from funext fun i => aux_eq_lem_2952 _ (z i)]
    exact @aux_sym_4881.aux_sym_81 _ _ _ _ _ _ h _ (aux_sym_7356 aux_lem_17346 q).aux_sym_6144 o.β.toAlgebra
end AuxNs5267.aux_sym_2504

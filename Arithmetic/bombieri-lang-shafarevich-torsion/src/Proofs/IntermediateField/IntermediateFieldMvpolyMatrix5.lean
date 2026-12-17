import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix24
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly42
import Proofs.Galois.GaloisIntermediateFieldValuationExists
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial IntermediateField AuxNs Matrix
open aux_sym_10583 (aux_sym_138 aux_sym_79 aux_sym_407 Over auxDef_1495)
noncomputable section

theorem aux_lem_17230 : algHomPrimeDef_11 := by
  refine ⟨fun κ _ _ N f => ⟨fun p hp => ?_, fun a b h => of_ring_hom_lem_182 f.pull.toRingHom f.aux_injective_lem_156 f.aux_lem_32796 h⟩,
    fun κ Ω _ _ _ _ _ _ f _ x hx alg => ?_⟩
  · haveI := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    obtain ⟨q, hq, hq'⟩ := (Ideal.comap_isPrime f.pull.toRingHom (Ideal.span {p})).exists_mem_prime_of_ne_bot (by
      obtain ⟨χ, hm, h⟩ := f.aux_lem_32796 p
      obtain ⟨i, h1, h2⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem hp.ne_zero (Ideal.mem_span_singleton_self p)
        hm.ne_zero h
      exact fun e => h1 (e.le h2))
    have h1 : p ∣ f.pull q := Ideal.mem_span_singleton.1 hq
    have h2 : ∀ a, p ∣ f.pull a ↔ q ∣ a := fun a => ⟨fun h => by_contra fun hn => hp.not_unit
      (of_ring_hom_lem_182 f.pull.toRingHom f.aux_injective_lem_156 f.aux_lem_32796 (hq'.irreducible.isRelPrime_iff_not_dvd.2 hn) h1 h),
      fun h => h1.trans (map_dvd _ h)⟩
    refine ⟨q, hq', fun h => ?_, h2⟩
    obtain ⟨U, hU, hU'⟩ := f.aux_lem_240 h
    exact hU.aux_sym_339 ((h2 U).1 hU')
  · obtain ⟨τ, hτ⟩ := aux_sym_10583.D.aux_decl_416 (k := κ) (y := x) (y' := f.aux_sym_387 x) (by
      rw [aux_sym_407, aux_sym_407, (RingHom.injective_iff_ker_eq_bot _).1 hx, eq_comm, eq_bot_iff]
      exact fun A hA => (map_eq_zero_iff _ f.aux_injective_lem_156).1 (hx.eq_zero_of_aeval_eq_zero _ ((f.aeval_eq_lem_87 x A).trans hA)))
    refine ⟨τ, τ.bijective, fun l => ⟨hx, alg, ?_⟩⟩
    induction l with
    | zero => exact fun i => (aeval_X x i).symm
    | succ l ih =>
      intro i
      rw [pow_succ, AlgHom.mul_apply, show (τ : Ω →ₐ[κ] Ω) (x i) = aeval x (f.F i) from congrFun hτ i, comp_aeval_apply,
        funext ih]
      exact ((f.pow l).aeval_eq_lem_87 x (f.F i)).symm

end
end aux_sym_10004.AuxNs3998

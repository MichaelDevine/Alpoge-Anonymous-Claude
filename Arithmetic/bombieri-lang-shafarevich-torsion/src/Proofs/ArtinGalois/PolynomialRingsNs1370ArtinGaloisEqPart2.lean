import Proofs.ArtinGalois.PolynomialRingsNs1370ConvexMeasureNs2114
import Proofs.ArtinGalois.PolynomialRingsNsPrimeDvd10
import Proofs.ArtinGalois.DMatrixLinearEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial IntermediateField PolynomialRingsNs Matrix
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polyIdealPrimeDef Over IsMvpolyPolyPropPred34)
noncomputable section

theorem artin_galois_eq_lem_5380 : PrimeBijStruct := by
  refine ⟨fun κ _ _ N f => ⟨fun p hp => ?_, fun a b h => prime_prop_of_inj_lem f.pull.toRingHom f.inj_eq_lem_200 f.matrix_linear_eq_lem_13818 h⟩,
    fun κ Ω _ _ _ _ _ _ f _ x hx alg => ?_⟩
  · haveI := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    obtain ⟨q, hq, hq'⟩ := (Ideal.comap_isPrime f.pull.toRingHom (Ideal.span {p})).exists_mem_prime_of_ne_bot (by
      obtain ⟨χ, hm, h⟩ := f.matrix_linear_eq_lem_13818 p
      obtain ⟨i, h1, h2⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem hp.ne_zero (Ideal.mem_span_singleton_self p)
        hm.ne_zero h
      exact fun e => h1 (e.le h2))
    have h1 : p ∣ f.pull q := Ideal.mem_span_singleton.1 hq
    have h2 : ∀ a, p ∣ f.pull a ↔ q ∣ a := fun a => ⟨fun h => by_contra fun hn => hp.not_unit
      (prime_prop_of_inj_lem f.pull.toRingHom f.inj_eq_lem_200 f.matrix_linear_eq_lem_13818 (hq'.irreducible.isRelPrime_iff_not_dvd.2 hn) h1 h),
      fun h => h1.trans (map_dvd _ h)⟩
    refine ⟨q, hq', fun h => ?_, h2⟩
    obtain ⟨U, hU, hU'⟩ := f.convex_measure_prop_lem_2 h
    exact hU.polynomial_rings_eq_lem_88 ((h2 U).1 hU')
  · obtain ⟨τ, hτ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (k := κ) (y := x) (y' := f.matrix_linear_exists_lem_20 x) (by
      rw [polyIdealPrimeDef, polyIdealPrimeDef, (RingHom.injective_iff_ker_eq_bot _).1 hx, eq_comm, eq_bot_iff]
      exact fun A hA => (map_eq_zero_iff _ f.inj_eq_lem_200).1 (hx.eq_zero_of_aeval_eq_zero _ ((f.matrix_linear_eq_lem_7390 x A).trans hA)))
    refine ⟨τ, τ.bijective, fun l => ⟨hx, alg, ?_⟩⟩
    induction l with
    | zero => exact fun i => (aeval_X x i).symm
    | succ l ih =>
      intro i
      rw [pow_succ, AlgHom.mul_apply, show (τ : Ω →ₐ[κ] Ω) (x i) = aeval x (f.F i) from congrFun hτ i, comp_aeval_apply,
        funext ih]
      exact ((f.pow l).matrix_linear_eq_lem_7390 x (f.F i)).symm

end
end ArtinGaloisNs2890.PolynomialRingsNs1370

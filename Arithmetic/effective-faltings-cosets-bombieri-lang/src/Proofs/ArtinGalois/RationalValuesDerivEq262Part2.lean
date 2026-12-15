module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing
public import Proofs.ArtinGalois.RationalValuesArtinGaloisMem
public import Proofs.PolynomialRings.RationalValuesArtinGaloisEq
public import Proofs.ArtinGalois.RationalValuesArtinGaloisEqPart3

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace ArtinGaloisNs1356

theorem deriv_eq_lem_262 {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (k : A →ₐ[R] B) (a b : A) (p : R[X][X]) :
    k (aevalAeval a b p) = aevalAeval (k a) (k b) p := by
  have : k.comp (aevalAeval a b) = aevalAeval (k a) (k b) := by
    apply (aevalAevalEquiv R B).symm.injective
    simp
  exact DFunLike.congr_fun this p

theorem matrix_linear_prop_lem_1370 {Ω : Type} [Field Ω] [Algebra E Ω] (O : ValuationSubring Ω)
    (hE : ∀ c : E, algebraMap E Ω c ∈ O) {x : Ω} (hx : x ∉ O) : Transcendental E x := by
  intro halg
  have hO : IsIntegral O x := by
    simpa using halg.isIntegral.map_of_comp_eq (T := O) ((algebraMap E Ω).codRestrict O hE)
      (RingHom.id Ω) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hO
  exact hx (hy ▸ y.2)

theorem combinatorics_graph_eq_lem_5820 {Ω : Type} [Field Ω] (f : BinaryPolynomial) (j k : E →+* Ω) (h : j (ι f) = k (ι f))
    (c : E) (hc : c ∈ ℚ⟮ι f⟯) : j c = k c := by
  have hle : (ℚ⟮ι f⟯).toSubfield ≤ j.eqLocusField k := by
    refine IntermediateField.adjoin_le_subfield (F := ℚ) (S := {ι f}) ?_ ?_
    · rintro _ ⟨q, rfl⟩
      change j _ = k _
      simp
    · simpa using h
  exact hle hc

theorem artin_galois_eq_zero_lem_962 {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (R : K[X][X]) (hR : R ≠ 0)
    (t w : Ω) (ht : t ≠ 0) (h : aevalAeval t w R = 0) :
    ∃ R' : K[X][X], ¬ C X ∣ R' ∧ aevalAeval t w R' = 0 := by
  have hp : Prime (C X : K[X][X]) := Polynomial.prime_C_iff.mpr Polynomial.prime_X
  obtain ⟨n, R', hR', rfl⟩ := WfDvdMonoid.max_power_factor' hR hp.not_isUnit
  refine ⟨R', hR', ?_⟩
  rw [map_mul, map_pow, aevalAeval_X] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)

end ArtinGaloisNs1356

open ArtinGaloisNs1356 in
theorem artin_galois_eq_lem_9512 : ArtinGaloisNs1356 := by
  intro f φ hm hd hφ Ω _ _ _ _ O x ρ hE hx hρ
  have hxE : Transcendental E x := matrix_linear_prop_lem_1370 O hE hx
  have hinj := inj_prop_of_nat_deg_lem f hd x ρ hxE hρ
  let j : E →+* Ω := IsFractionRing.lift (g := (aevalAeval (R := ℚ) x ρ).toRingHom) hinj
  have hj : ∀ g, j (ι g) = aevalAeval x ρ g := fun g => IsFractionRing.lift_algebraMap _ _
  have h_lt_hyp_4 : ∀ c ∈ ℚ⟮ι f⟯, j c = algebraMap E Ω c :=
    combinatorics_graph_eq_lem_5820 f j (algebraMap E Ω) (by rw [hj, hρ])
  have h_step_hyp_38690 : j (ι (C X)) = x := by rw [hj, aevalAeval_X]
  have h_le_hyp_8720 : IsSubmoduleEqPred28 f (O.comap j) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [ValuationSubring.mem_comap, h_lt_hyp_4 c hc]; exact hE c
    · rw [ValuationSubring.mem_comap, h_step_hyp_38690]; exact hx
  have hw : aevalAeval x ρ φ / x ∈ O := by
    have := hφ _ h_le_hyp_8720
    rwa [ValuationSubring.mem_comap, map_div₀, hj, h_step_hyp_38690] at this
  obtain ⟨R, h_step_hyp_14068, hR⟩ := mvpoly_poly_tot_deg_ne_zero_lem_24 f φ hm hd
  let combinatoricsGraphDef_230 : E →ₐ[ℚ⟮ι f⟯] Ω := { j with commutes' := fun c => h_lt_hyp_4 c c.2 }
  have h_step_hyp_17280 : aevalAeval x⁻¹ (aevalAeval x ρ φ / x) R = 0 := by
    have := congrArg combinatoricsGraphDef_230 hR
    have h1 : combinatoricsGraphDef_230 (ι (C X))⁻¹ = x⁻¹ := by
      change j _ = _
      rw [map_inv₀, h_step_hyp_38690]
    have h2 : combinatoricsGraphDef_230 (ι φ / ι (C X)) = aevalAeval x ρ φ / x := by
      change j _ = _
      rw [map_div₀, hj, h_step_hyp_38690]
    rwa [map_zero, deriv_eq_lem_262, h1, h2] at this
  have hx1 : 1 < O.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  obtain ⟨R', hR', h_step_hyp_32862⟩ := artin_galois_eq_zero_lem_962 R h_step_hyp_14068 x⁻¹ _ (inv_ne_zero hx0) h_step_hyp_17280
  have ht : O.valuation x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx1
  exact artin_galois_prop_of_mvpoly_poly_lem_246 (K := ℚ⟮ι f⟯) O (fun c => hE c) x⁻¹ _ ht hw R' hR' h_step_hyp_32862

end Arithmetic2.Deduction.RationalValues

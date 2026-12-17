module
public import Proofs.MvPolynomial.MvpolyMatrixDet101

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4786
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs4550

theorem aeval_lem_13 {σ R S : Type} [CommRing R] [CommRing S] [Algebra R S] {w : σ → ℕ} {m : ℕ}
    {G : MvPolynomial σ R} (hG : G.IsWeightedHomogeneous w m) (t : S) {x z : σ → S}
    (hx : ∀ i, x i = t ^ w i * z i) : aeval x G = t ^ m * aeval z G := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hG (mem_support_iff.mp hd)
  have aux_sym_8200 : ∏ i ∈ d.support, x i ^ d i = t ^ (∑ i ∈ d.support, d i * w i) * ∏ i ∈ d.support, z i ^ d i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hx i]
    ring
  have hm : ∑ i ∈ d.support, d i * w i = m := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    rfl
  rw [aux_sym_8200, hm]
  ring

theorem aux_sym_8037 {σ R S : Type} [CommRing R] [Field S] [Algebra R S] (O : ValuationSubring S)
    (hR : ∀ r : R, algebraMap R S r ∈ O) {z : σ → S} (hz : ∀ i, z i ∈ O) (G : MvPolynomial σ R) :
    aeval z G ∈ O := by
  induction G using MvPolynomial.induction_on
  next r => rw [aeval_C]; exact hR r
  next G H hG hH => rw [map_add]; exact add_mem hG hH
  next G i hG => rw [map_mul, aeval_X]; exact mul_mem hG (hz i)

theorem mem_of_poly_ring_hom_lem_4 {R S : Type} [CommRing R] [Field S] (O : ValuationSubring S) (φ : R →+* S)
    {q : Polynomial R} (hq : q.Monic) (hc : ∀ i, φ (q.coeff i) ∈ O) {u : S} (hu : q.eval₂ φ u = 0) :
    u ∈ O := by
  by_contra hO
  rw [← O.valuation_le_one_iff, not_le] at hO
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, hq.leadingCoeff,
    map_one, one_mul] at hu
  have hn : q.natDegree ≠ 0 := by
    intro h
    rw [h, Finset.sum_range_zero, pow_zero, zero_add] at hu
    exact one_ne_zero hu
  have hle : O.valuation (u ^ q.natDegree) ≤ O.valuation u ^ (q.natDegree - 1) := by
    have h_step_51652 : u ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, φ (q.coeff i) * u ^ i := by
      linear_combination hu
    rw [h_step_51652, Valuation.map_neg]
    refine Valuation.map_sum_le _ fun i hi => ?_
    rw [map_mul, map_pow, ← one_mul (O.valuation u ^ (q.natDegree - 1))]
    exact mul_le_mul' ((O.valuation_le_one_iff _).2 (hc i))
      (pow_le_pow_right₀ hO.le (by rw [Finset.mem_range] at hi; omega))
  rw [map_pow] at hle
  exact absurd hle (not_le.mpr (pow_lt_pow_right₀ hO (by omega)))

end AuxNs4550

open AuxNs4550

public theorem aux_lem_10438 : algHomPrimeDef_13 := by
  intro p _ S _ _ O t
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [O.valuation_le_one_iff]
  have ht : IsIntegral (ZMod p) t := Algebra.IsIntegral.isIntegral t
  refine mem_of_poly_ring_hom_lem_4 O ((algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S).comp (algebraMap (ZMod p) _))
    (minpoly.monic ht) (fun i => ?_) ?_
  · rw [RingHom.comp_apply, ← ZMod.natCast_zmod_val ((minpoly (ZMod p) t).coeff i), map_natCast, map_natCast]
    exact natCast_mem O _
  · rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

public theorem aux_lem_25000 : AuxNs4550 := by
  intro 𝒞 g 𝓗 b p _ P hP S _ _ O x ξ a hI h_step_15736 hR l f e
  obtain ⟨ht, hR⟩ := hR
  simp only [Function.comp_apply] at ht hR
  have hK : ∀ r : aux_sym_4249.aux_sym_1256.aux_sym_7932 p, algebraMap _ S r ∈ O :=
    fun r => (O.valuation_le_one_iff _).1 (aux_lem_10438 p S O r)
  have aux_sym_5944 : ∀ r : ℤ, algebraMap ℤ S r ∈ O := fun r => by rw [eq_intCast]; exact intCast_mem O r
  let z : 𝒞.θ ⊕ 𝒞.η → S := fun i => x i / x (.inl a) ^ 𝒞.aux_sym_257 i
  have hxz : ∀ i, x i = x (.inl a) ^ 𝒞.aux_sym_257 i * z i := fun i => by
    simp only [z]
    field_simp
  have h_step_25123 : ∀ c, z (.inl c) ∈ O := fun c => by
    simpa [z, Cone.aux_sym_257] using (hR c).1
  have hzI : ∀ G ∈ 𝒞.I, aeval z G = 0 := by
    intro G hG
    rw [← sum_weightedHomogeneousComponent 𝒞.aux_sym_257 G,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    have h0 : aeval x (weightedHomogeneousComponent 𝒞.aux_sym_257 m G) = 0 := hI _ (𝒞.aux_sym_6678 G hG m)
    rw [aeval_lem_13 (weightedHomogeneousComponent_isWeightedHomogeneous (w := 𝒞.aux_sym_257) m G) _ hxz] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ ht)
  have h_step_4295 : ∀ y, z (.inr y) ∈ O := by
    intro y
    obtain ⟨q, hq, h_step_22709⟩ := 𝒞.integral y
    have h : (aeval z).toRingHom (q.eval₂ (rename Sum.inl).toRingHom (X (.inr y))) = 0 := hzI _ h_step_22709
    rw [Polynomial.hom_eval₂] at h
    have hc : ∀ i, ((aeval z).toRingHom.comp (rename Sum.inl).toRingHom) (q.coeff i) ∈ O := fun i => by
      show aeval z (rename Sum.inl (q.coeff i)) ∈ O
      rw [aeval_rename]
      exact aux_sym_8037 O aux_sym_5944 (fun c => h_step_25123 c) _
    simpa using mem_of_poly_ring_hom_lem_4 O _ hq hc h
  have hz : ∀ i, z i ∈ O := by
    rintro (c | y)
    · exact h_step_25123 c
    · exact h_step_4295 y
  have hconst := aeval_lem_13 (hP l f e).1 (x (.inl a)) hxz
  have aux_sym_8385 := fun c => aeval_lem_13 ((hP l f e).2 c) (x (.inl a)) hxz
  have he := h_step_15736 l f e
  have key : ∀ c, aeval x (P.lin l f e c) * ξ c = x (.inl a) ^ (p * (𝒞.k₁ + 1) + b) *
      (aeval z (P.lin l f e c) * ((x (.inl a) ^ p * ξ c - x (.inl c) ^ p * ξ a) / x (.inl a) ^ (2 * p))) +
      ξ a / x (.inl a) ^ p * (aeval x (P.lin l f e c) * x (.inl c) ^ p) := by
    intro c
    rw [aux_sym_8385 c]
    field_simp
    ring
  have aux_sym_1515 : P.aux_sym_42 x ξ l f e = x (.inl a) ^ (p * (𝒞.k₁ + 1) + b) * (aeval z (P.const l f e) +
      ∑ c, aeval z (P.lin l f e c) * ((x (.inl a) ^ p * ξ c - x (.inl c) ^ p * ξ a) / x (.inl a) ^ (2 * p))) := by
    have hs : ∑ c, ξ a / x (.inl a) ^ p * (aeval x (P.lin l f e c) * x (.inl c) ^ p) = 0 := by
      rw [← Finset.mul_sum, he, mul_zero]
    rw [aux_sym_3661.AuxNs1227.aux_sym_42, hconst, Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib, hs, add_zero,
      ← Finset.mul_sum]
    ring
  rw [aux_sym_1515, map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (add_mem (aux_sym_8037 O hK hz _)
    (sum_mem fun c _ => mul_mem (aux_sym_8037 O hK hz _) (hR c).2)))

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4786

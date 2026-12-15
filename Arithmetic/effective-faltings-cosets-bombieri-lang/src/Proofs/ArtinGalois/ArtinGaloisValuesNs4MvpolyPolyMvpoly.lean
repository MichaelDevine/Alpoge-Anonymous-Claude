module
public import Proofs.WittSubspace.LogCotangentSchemesCurvesNs168
public import Proofs.MatrixLinear.MatrixLinearNs2124LinIndep88

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisValuesNs4
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def mvpolyPolyMvpolyDef_186 (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
  ∑ l, h l • pderiv l

theorem deriv_sum_eq_of_mvpoly_poly_lem_124 (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (y : MvPolynomial (Fin (r + 1)) k) :
    mvpolyPolyMvpolyDef_186 h y = ∑ l, h l * pderiv l y := by
  rw [mvpolyPolyMvpolyDef_186, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp [Derivation.coeFn_coe, Derivation.smul_apply]

theorem artin_galois_eq_of_mvpoly_poly_lem_210 (D : Derivation k K K) {x : Fin (r + 1) → K}
    {h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} (hh : ∀ l, aeval x (h l) = D (x l))
    (y : MvPolynomial (Fin (r + 1)) k) : aeval x (mvpolyPolyMvpolyDef_186 h y) = D (aeval x y) := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_124, MatrixLinearNs1930.mvpoly_poly_eq_lem_6, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, hh, smul_eq_mul, mul_comm]

theorem convex_measure_prop_lem_20 (Φ : ω.SchemesCurvesNs168 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ i l,
      aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b) := by
  have := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at this
  choose h hh using this
  exact ⟨h, hh⟩

theorem artin_galois_eq_lem_5116 (Φ : ω.SchemesCurvesNs168 o ξ) {b : Fin (r + 1)} (h_mem_hyp_2296 : ξ b ≠ 0) :
    IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b) = ⊤ := by
  refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨l, rfl⟩
  have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
    rw [Φ.mvpolyPolyCardDef_18.2.1]
    field_simp
  rw [hl]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)

theorem artin_galois_exists_of_ideal_prime_lem_2 {S : Type} [CommRing S] [IsNoetherianRing S] {J p : Ideal S}
    (h_integral_hyp_2 : J.IsRadical) (hp : p ∈ J.minimalPrimes) : ∃ c, c ∉ p ∧ ∀ y ∈ p, c * y ∈ J := by
  classical
  haveI : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  have hc : ∃ c, c ∉ p ∧ ∀ q ∈ J.minimalPrimes, q ≠ p → c ∈ q := by
    by_contra hno
    push_neg at hno
    have hle : (hfin.toFinset.erase p).inf id ≤ p := fun c abs_eq_lem_1044 => by
      by_contra hcp
      obtain ⟨q, hq, hqp, h_le_hyp_2628⟩ := hno c hcp
      exact h_le_hyp_2628 ((Finset.inf_le (Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩) : _ ≤ id q) abs_eq_lem_1044)
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' ‹p.IsPrime›).1 hle
    obtain ⟨h_ne_zero_hyp_142, hqm⟩ := Finset.mem_erase.1 hq
    have h_eq_hyp_7160 := hfin.mem_toFinset.1 hqm
    exact h_ne_zero_hyp_142 (le_antisymm hqp (hp.2 h_eq_hyp_7160.1 hqp))
  obtain ⟨c, hcp, h_le_hyp_2628⟩ := hc
  refine ⟨c, hcp, fun y hy => ?_⟩
  have e : J = sInf J.minimalPrimes := by rw [Ideal.sInf_minimalPrimes, h_integral_hyp_2.radical]
  rw [e, Submodule.mem_sInf]
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_mem_left _ _ hy
  · exact Ideal.mul_mem_right _ _ (h_le_hyp_2628 q hq hqp)

private theorem artin_galois_mem_lem_132 {S : Type} [CommRing S] [Algebra k S] (δ : Derivation k S S) {p : Ideal S}
    [p.IsPrime] {c y : S} (hc : c ∉ p) (hy : y ∈ p) (h : δ (c * y) ∈ p) : δ y ∈ p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have h3 := sub_mem h (Ideal.mul_mem_right (δ c) _ hy)
  rw [add_sub_cancel_right] at h3
  exact (‹p.IsPrime›.mem_or_mem h3).resolve_left hc

theorem artin_galois_mem_of_ideal_prime_lem_20 {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {J p : Ideal S} (matrix_eq_zero_lem_168 : ∀ y ∈ J, δ y ∈ J) (h_integral_hyp_2 : J.IsRadical)
    (hp : p ∈ J.minimalPrimes) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  obtain ⟨c, hcp, hc⟩ := artin_galois_exists_of_ideal_prime_lem_2 h_integral_hyp_2 hp
  exact fun y hy => artin_galois_mem_lem_132 δ hcp hy (hp.1.2 (matrix_eq_zero_lem_168 _ (hc y hy)))

theorem artin_galois_mem_of_ideal_prime_lem_18 {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {P p : Ideal S} {s : S} (hP : ∀ y ∈ P, δ y ∈ P) (h_integral_hyp_2 : (P ⊔ Ideal.span {s}).IsRadical)
    (hp : p ∈ (P ⊔ Ideal.span {s}).minimalPrimes) (hs : δ s ∈ p) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  have h_step_hyp_17242 : P ⊔ Ideal.span {s} ≤ p := hp.1.2
  obtain ⟨c, hcp, hc⟩ := artin_galois_exists_of_ideal_prime_lem_2 h_integral_hyp_2 hp
  intro y hy
  obtain ⟨a, ha, t', ht', hat⟩ := Submodule.mem_sup.1 (hc y hy)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
  have mvpoly_poly_submodule_exists_lem_6 : s ∈ p := h_step_hyp_17242 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  refine artin_galois_mem_lem_132 δ hcp hy ?_
  rw [← hat, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (h_step_hyp_17242 (Ideal.mem_sup_left (hP a ha)))
    (add_mem (Ideal.mul_mem_left _ _ hs) (Ideal.mul_mem_right _ _ mvpoly_poly_submodule_exists_lem_6))

theorem artin_galois_prop_of_mvpoly_poly_lem_34 [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_mem_hyp_2296 : ξ b ≠ 0) {h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hh : ∀ i l, aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b))
    {s : MvPolynomial (Fin (r + 1)) k} (hs : aeval (fun l => ξ l / ξ b) s ≠ 0)
    (h_integral_hyp_2 : (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical)
    (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L) (hx : PolynomialRingsNs808 k (fun l => ξ l / ξ b) x)
    (hs0 : aeval x s = 0) (prop_fld_1244 : ∀ i, aeval x (mvpolyPolyMvpolyDef_186 (h i) s) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n := by
  classical
  have hδ : ∀ i y, aeval (fun l => ξ l / ξ b) (mvpolyPolyMvpolyDef_186 (h i) y) =
      Φ.D i (aeval (fun l => ξ l / ξ b) y) := fun i y => artin_galois_eq_of_mvpoly_poly_lem_210 (Φ.D i) (hh i) y
  have h_mem_hyp_578 : ∀ i, ∀ y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K),
      mvpolyPolyMvpolyDef_186 (h i) y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
    intro i y hy
    rw [RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)).IsPrime := RingHom.ker_isPrime _
  have h_le_hyp_6572 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s} ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L) :=
    sup_le (fun y hy => RingHom.mem_ker.2 (hx y (RingHom.mem_ker.1 hy)))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hs0))
  obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le h_le_hyp_6572
  haveI : p.IsPrime := hp.1.1
  have h_le_hyp_7176 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ p := le_sup_left.trans hp.1.2
  have mvpoly_poly_submodule_exists_lem_6 : s ∈ p := hp.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have h_step_hyp_26524 : s ∉ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := fun h' => hs (RingHom.mem_ker.1 h')
  have hnot : ¬ ∀ i, mvpolyPolyMvpolyDef_186 (h i) s ∈ p := by
    intro core_arithmetic_eq_lem_7230
    have hst : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
      rw [← deriv_sum_eq_of_mvpoly_poly_lem_124]
      exact artin_galois_mem_of_ideal_prime_lem_18 (mvpolyPolyMvpolyDef_186 (h i)) (h_mem_hyp_578 i) h_integral_hyp_2 hp (core_arithmetic_eq_lem_7230 i) y hy
    exact h_step_hyp_26524 (MatrixLinearNs2124.matrix_linear_prop_of_mvpoly_poly_lem_156 hρ Φ hb h_mem_hyp_2296 (fun i l => (hh i l).symm) p h_le_hyp_7176 hst mvpoly_poly_submodule_exists_lem_6)
  have h1 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (MatrixLinearNs2124.mvpolyPolyDef_30 p))) := by
    by_contra hle
    push_neg at hle
    apply hnot
    intro i
    have e := MatrixLinearNs2620.polynomial_rings_eq_zero_of_mvpoly_poly_lem_162 (MatrixLinearNs2124.mvpolyPolyDef_30 p) x
      (fun q hq => RingHom.mem_ker.1 (hpQ ((MatrixLinearNs2124.artin_galois_iff_of_mvpoly_poly_lem_32 p q).1 hq))) hle _ (prop_fld_1244 i)
    exact (MatrixLinearNs2124.artin_galois_iff_of_mvpoly_poly_lem_32 p _).1 e
  have h2 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (MatrixLinearNs2124.mvpolyPolyDef_30 p))) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) := by
    by_contra hle
    push_neg at hle
    exact h_step_hyp_26524 (RingHom.mem_ker.2 (MatrixLinearNs2620.polynomial_rings_eq_zero_of_mvpoly_poly_lem_162 (fun l => ξ l / ξ b)
      (MatrixLinearNs2124.mvpolyPolyDef_30 p)
      (fun q hq => (MatrixLinearNs2124.artin_galois_iff_of_mvpoly_poly_lem_32 p q).2 (h_le_hyp_7176 (RingHom.mem_ker.2 hq))) hle s
      ((MatrixLinearNs2124.artin_galois_iff_of_mvpoly_poly_lem_32 p s).2 mvpoly_poly_submodule_exists_lem_6)))
  have h3 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) = Φ.n := by
    obtain ⟨t, y', hy'⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := K) Φ.adjoin
    obtain ⟨b', -⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (K := K) hy'
    have core_arithmetic_eq_lem_4152 : t = Φ.n := by
      have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
      simpa using this
    rw [artin_galois_eq_lem_5116 Φ h_mem_hyp_2296, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin,
      core_arithmetic_eq_lem_4152]
  rw [h3] at h2
  obtain ⟨B, hB⟩ := Cardinal.lt_aleph0.1 (h2.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨A, hA⟩ := Cardinal.lt_aleph0.1 (h1.trans (h2.trans Cardinal.natCast_lt_aleph0))
  rw [hB] at h1 h2
  rw [hA] at h1 ⊢
  have h_eq_hyp_8490 : A < B := by exact_mod_cast h1
  have h2' : B < Φ.n := by exact_mod_cast h2
  exact_mod_cast (show A + 2 ≤ Φ.n by omega)

end Corollaries.LogCotangent.ArtinGaloisValuesNs4

import Proofs.ArtinGalois.ArtinGaloisNs2308TensorLiouville2

set_option autoImplicit false
namespace UniformBounds.PolynomialRingsNs554.ArtinGaloisNs912
open Polynomial UniformBounds.ArtinGaloisNs2308
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem val_exists_of_deriv_coeff_lem (O : ValuationSubring K) (θ : K) (χ : k[X]) (m : χ.Monic) (e : aeval θ χ = 0)
    (c : ∀ n, algebraMap k K (χ.coeff n) ∈ O) (d : O.valuation (aeval θ (derivative χ)) = 1) (top : IntermediateField.adjoin k {θ} = ⊤) :
    θ ∈ O ∧ (∀ n, algebraMap k K ((minpoly k θ).coeff n) ∈ O) ∧ O.valuation (aeval θ (derivative (minpoly k θ))) = 1 ∧
      ∀ Z : Subring K, θ ∈ Z → (∀ x ∈ Set.range (algebraMap k K), x ∈ O → x ∈ Z) → ∀ a ∈ O, ∃ q ∈ Z, O.valuation q = 1 ∧ a * q ∈ Z := by
  have pr := fun a => deriv_val_exists_of_mvpoly_poly_lem (k := k) O (a := a) (by
    have := IntermediateField.adjoin.finiteDimensional (K := k) (x := θ) ⟨χ, m, e⟩
    exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (R := k) (⟨a, top.ge trivial⟩ : IntermediateField.adjoin k {θ})))
  have hc : ∀ x : k, algebraMap k K x ∈ O ↔ x ∈ O.comap (algebraMap k K) := fun _ => Iff.rfl
  generalize O.comap (algebraMap k K) = A at pr hc
  have hA : ∀ x : A, algebraMap A K x ∈ O := fun x => (hc x).2 x.2
  have integrable_deriv_eq_of_cont_lem : IsIntegral k θ := ⟨χ, m, e⟩
  obtain ⟨χ₀, rfl, -, m₀⟩ := lifts_and_degree_eq_and_monic (f := algebraMap A k)
    ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, (hc _).1 (c j)⟩, rfl⟩) m
  have lift : ∀ g : k[X], (∀ i, IsIntegral A (g.coeff i)) → ∃ g₀ : A[X], g₀.map (algebraMap A k) = g := fun g hg =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => IsIntegrallyClosed.isIntegral_iff.1 (hg j))
  obtain ⟨q, hq⟩ := minpoly.dvd k θ e
  have mvpolyPolyMvpolyDef_106 : q.Monic := (minpoly.monic integrable_deriv_eq_of_cont_lem).of_mul_monic_left (hq ▸ m)
  have h_coeff_eq_hyp_56 := isIntegral_coeff_of_dvd χ₀ _ m₀ (minpoly.monic integrable_deriv_eq_of_cont_lem) ⟨q, hq⟩
  obtain ⟨μ₀, hμ⟩ := lift _ h_coeff_eq_hyp_56
  obtain ⟨q₀, rfl⟩ := lift _ (isIntegral_coeff_of_dvd χ₀ q m₀ mvpolyPolyMvpolyDef_106 ⟨_, hq.trans (mul_comm _ _)⟩)
  have hθ : θ ∈ O := artin_galois_mem_lem_808 hA ⟨χ₀, m₀, by rwa [aeval_map_algebraMap] at e⟩
  have E : ∀ Z : Subring K, θ ∈ Z → (∀ x : A, algebraMap A K x ∈ Z) → ∀ g : A[X], aeval θ g ∈ Z := fun Z t a g => by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by
      rw [Algebra.smul_def]
      exact mul_mem (a _) (pow_mem t _)
  have h_val_hyp_176 : O.valuation (aeval θ (derivative (minpoly k θ))) = 1 := by
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_mul, aeval_map_algebraMap] at d
    refine le_antisymm ?_ (d.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (E O.toSubring hθ hA q₀))))
    rw [← hμ, derivative_map, aeval_map_algebraMap]
    exact (O.valuation_le_one_iff _).2 (E O.toSubring hθ hA _)
  refine ⟨hθ, fun n => by rw [← hμ, coeff_map]; exact hA _, h_val_hyp_176, fun Z t z a ha => ?_⟩
  obtain ⟨p, combinatorics_graph_eq_lem_5482, i, pi⟩ := pr a
  let ψ : k[X] →ₐ[A] K := (aeval θ : k[X] →ₐ[k] K).restrictScalars A
  have h_mem_hyp_1194 : a ∈ ψ.range := by
    have : a ∈ (IntermediateField.adjoin k {θ}).toSubalgebra := top.ge trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic integrable_deriv_eq_of_cont_lem.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at this
    exact this
  let B : Subalgebra A K := integralClosure A K ⊓ ψ.range
  have : Algebra.IsIntegral A B := ⟨fun x => (isIntegral_algHom_iff B.val Subtype.val_injective).1 x.2.1⟩
  have G : ∀ y : B, aeval θ (derivative (minpoly k θ)) * y ∈ Z := fun y => by
    obtain ⟨g, hg, polynomial_rings_eq_lem_4404⟩ := exists_derivative_mul_eq_and_isIntegral_coeff (φ := ψ.rangeRestrict) ψ.rangeRestrict_surjective
      (minpoly.monic integrable_deriv_eq_of_cont_lem) h_coeff_eq_hyp_56 (Ideal.ext fun f => by
        rw [RingHom.mem_ker, Ideal.mem_span_singleton, minpoly.dvd_iff]
        exact Subtype.ext_iff) (y := ⟨y, y.2.2⟩) ((isIntegral_algHom_iff ψ.range.val Subtype.val_injective).1 y.2.1)
    obtain ⟨g₀, rfl⟩ := lift g polynomial_rings_eq_lem_4404
    have h : aeval θ (derivative (minpoly k θ)) * y = aeval θ (g₀.map (algebraMap A k)) := congrArg Subtype.val hg
    rw [h, aeval_map_algebraMap]
    exact E Z t (fun x => z _ ⟨x, rfl⟩ (hA x)) g₀
  obtain ⟨s, b, core_arithmetic_eq_lem_9548, hb⟩ := mvpoly_poly_exists_lem_126 (B := B) (O := O) (fun b => artin_galois_mem_lem_808 hA b.2.1) ha
    (fun c hc => ⟨⟨c * a, isIntegral_trans (A := B) _ hc, mul_mem c.2.2 h_mem_hyp_1194⟩, rfl⟩) _ (p.map (algebraMap A B)) le_rfl
    (by rw [aeval_map_algebraMap, combinatorics_graph_eq_lem_5482]) ⟨i, by rw [coeff_map, pi, map_one, map_one, map_one]⟩
  have hb' : (b : K) = s * a := hb
  have vs' : O.valuation (s : K) = 1 := core_arithmetic_eq_lem_9548
  refine ⟨_, G s, by rw [map_mul, h_val_hyp_176, vs', one_mul], ?_⟩
  rw [mul_comm a, mul_assoc, ← hb']
  exact G b

end UniformBounds.PolynomialRingsNs554.ArtinGaloisNs912

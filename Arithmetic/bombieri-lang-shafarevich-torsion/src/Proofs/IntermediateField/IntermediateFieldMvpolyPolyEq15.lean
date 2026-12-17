import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem8
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs1590
section
open Polynomial aux_sym_9017.IntermediateFieldValuationNs51
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem aux_decl_367 (O : ValuationSubring K) (θ : K) (χ : k[X]) (R : Subring K) (m : χ.Monic) (e : aeval θ χ = 0)
    (c : ∀ n, algebraMap k K (χ.coeff n) ∈ O) (d : O.valuation (aeval θ (derivative χ)) = 1) (hR : ∀ a : k, algebraMap k K a ∈ O → algebraMap k K a ∈ R) (h_step_23956 : θ ∈ R)
    (a : K) (aux_sym_9440 : a ∈ IntermediateField.adjoin k {θ}) (ha : a ∈ O) : ∃ s ∈ R, O.valuation s = 1 ∧ s * a ∈ R := by
  obtain ⟨p, aux_sym_9551, i, pi⟩ := aux_sym_168 (k := k) O (a := a) (by
    have := IntermediateField.adjoin.finiteDimensional (K := k) (x := θ) ⟨χ, m, e⟩
    exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (R := k) (⟨a, aux_sym_9440⟩ : IntermediateField.adjoin k {θ})))
  have hc : ∀ x : k, algebraMap k K x ∈ O ↔ x ∈ O.comap (algebraMap k K) := fun _ => Iff.rfl
  generalize O.comap (algebraMap k K) = A at p aux_sym_9551 pi hc
  have hA : ∀ x : A, algebraMap A K x ∈ O := fun x => (hc x).2 x.2
  have aux_sym_10199 : IsIntegral k θ := ⟨χ, m, e⟩
  obtain ⟨χ₀, rfl, -, m₀⟩ := lifts_and_degree_eq_and_monic (f := algebraMap A k)
    ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, (hc _).1 (c j)⟩, rfl⟩) m
  have lift : ∀ g : k[X], (∀ i, IsIntegral A (g.coeff i)) → ∃ g₀ : A[X], g₀.map (algebraMap A k) = g := fun g hg =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => IsIntegrallyClosed.isIntegral_iff.1 (hg j))
  obtain ⟨q, hq⟩ := minpoly.dvd k θ e
  have aux_sym_3042 : q.Monic := (minpoly.monic aux_sym_10199).of_mul_monic_left (hq ▸ m)
  have h_step_51669 := isIntegral_coeff_of_dvd χ₀ _ m₀ (minpoly.monic aux_sym_10199) ⟨q, hq⟩
  obtain ⟨μ₀, hμ⟩ := lift _ h_step_51669
  obtain ⟨q₀, rfl⟩ := lift _ (isIntegral_coeff_of_dvd χ₀ q m₀ aux_sym_3042 ⟨_, hq.trans (mul_comm _ _)⟩)
  have hθ : θ ∈ O := aux_lem_19358 hA ⟨χ₀, m₀, by rwa [aeval_map_algebraMap] at e⟩
  have E := ev hA hθ 0 fun _ => zero_mem O
  have E' : ∀ g : A[X], aeval θ g ∈ R := fun g => by
    rw [aeval_eq_sum_range]
    exact sum_mem fun n _ => by
      rw [Algebra.smul_def]
      exact mul_mem (hR _ (hA (g.coeff n))) (pow_mem h_step_23956 n)
  have h_step_28504 : O.valuation (aeval θ (derivative (minpoly k θ))) = 1 := by
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_mul, aeval_map_algebraMap] at d
    refine le_antisymm ?_ (d.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (E q₀).1)))
    rw [← hμ, derivative_map, aeval_map_algebraMap]
    exact (O.valuation_le_one_iff _).2 (E _).1
  let ψ : k[X] →ₐ[A] K := (aeval θ : k[X] →ₐ[k] K).restrictScalars A
  have h_step_14709 : a ∈ ψ.range := by
    have : a ∈ (IntermediateField.adjoin k {θ}).toSubalgebra := aux_sym_9440
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic aux_sym_10199.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at this
    exact this
  let B : Subalgebra A K := integralClosure A K ⊓ ψ.range
  have : Algebra.IsIntegral A B := ⟨fun x => (isIntegral_algHom_iff B.val Subtype.val_injective).1 x.2.1⟩
  have G : ∀ y : B, aeval θ (derivative (minpoly k θ)) * y ∈ R := fun y => by
    obtain ⟨g, hg, aux_sym_6690⟩ := exists_derivative_mul_eq_and_isIntegral_coeff (φ := ψ.rangeRestrict) ψ.rangeRestrict_surjective
      (minpoly.monic aux_sym_10199) h_step_51669 (Ideal.ext fun f => by
        rw [RingHom.mem_ker, Ideal.mem_span_singleton, minpoly.dvd_iff]
        exact Subtype.ext_iff) (y := ⟨y, y.2.2⟩) ((isIntegral_algHom_iff ψ.range.val Subtype.val_injective).1 y.2.1)
    obtain ⟨g₀, rfl⟩ := lift g aux_sym_6690
    have h : aeval θ (derivative (minpoly k θ)) * y = aeval θ (g₀.map (algebraMap A k)) := congrArg Subtype.val hg
    rw [h, aeval_map_algebraMap]
    exact E' g₀
  obtain ⟨s, b, aux_sym_4233, hb⟩ := aux_sym_4111 (B := B) (O := O) (fun b => aux_lem_19358 hA b.2.1) ha
    (fun c hc => ⟨⟨c * a, isIntegral_trans (A := B) _ hc, mul_mem c.2.2 h_step_14709⟩, rfl⟩) _ (p.map (algebraMap A B)) le_rfl
    (by rw [aeval_map_algebraMap, aux_sym_9551]) ⟨i, by rw [coeff_map, pi, map_one, map_one, map_one]⟩
  have hb' : (b : K) = s * a := hb
  have vs' : O.valuation (s : K) = 1 := aux_sym_4233
  exact ⟨_, G s, by rw [map_mul, h_step_28504, vs', one_mul], by rw [mul_assoc, ← hb']; exact G b⟩
theorem aux_lem_14276 (O : ValuationSubring K) {θ : K} {χ : k[X]} (m : χ.Monic) (e : aeval θ χ = 0) (c : ∀ n, algebraMap k K (χ.coeff n) ∈ O) : θ ∈ O := by
  obtain ⟨χ₀, rfl, -, m₀⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (O.comap (algebraMap k K)) k) ((lifts_iff_coeff_lifts χ).2 fun n => ⟨⟨_, c n⟩, rfl⟩) m
  exact aux_lem_19358 (K := K) (O := O) (y := θ) (A := O.comap (algebraMap k K)) (fun x => x.2) ⟨χ₀, m₀, by rwa [aeval_map_algebraMap] at e⟩
end
open MvPolynomial Set aux_sym_9017.AuxNs5130
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {u : σ → K} {i : σ}
theorem aux_decl_774 (l : O.valuation (u i) < 1) (h : ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1) (z : u i ≠ 0) (a : K)
    (m : a ∈ IntermediateField.adjoin k (range u)) (o : a ∈ O) : ∃ P Q : MvPolynomial σ k, O.valuation (aeval u Q) = 1 ∧ aeval u P = aeval u Q * a := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k u a).1 m
  clear m
  by_cases n : Q = 0
  · exact ⟨0, 1, by simp, by simp [n]⟩
  obtain ⟨m, Q, q, rfl⟩ := WfDvdMonoid.max_power_factor' n (X_prime (i := i)).not_isUnit
  clear n
  have v := aux_sym_303 l h q
  have v0 : aeval u Q ≠ 0 := fun e => by
    rw [e, map_zero] at v
    exact zero_ne_one v
  induction m generalizing P with
  | zero => exact ⟨P, Q, v, by rw [pow_zero, one_mul, mul_div_cancel₀ _ v0]⟩
  | succ m ih =>
    have w : aeval u (X i ^ (m + 1) * Q) ≠ 0 := by
      rw [map_mul, map_pow, aeval_X]
      exact mul_ne_zero (pow_ne_zero _ z) v0
    obtain ⟨P, rfl⟩ : X i ∣ P := by_contra fun n => by
      have a := aux_sym_303 l h n
      rw [← div_mul_cancel₀ (aeval u P) w, map_mul, pow_succ', mul_assoc] at a
      rw [pow_succ', mul_assoc] at o
      exact (lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 o)) (small l h _)).ne a
    have e : aeval u (X i * P) / aeval u (X i ^ (m + 1) * Q) = aeval u P / aeval u (X i ^ m * Q) := by
      rw [pow_succ', mul_assoc, map_mul, map_mul (aeval u) (X i), aeval_X, mul_div_mul_left _ _ z]
    rw [e] at o ⊢
    exact ih P o
variable (k O) in
def aux_sym_10910 (η : σ → K) : Subring K where
  carrier := {a | ∃ P Q : MvPolynomial σ k, O.valuation (aeval η Q) = 1 ∧ aeval η P = aeval η Q * a}
  mul_mem' := fun ⟨P, Q, v, e⟩ ⟨P', Q', v', e'⟩ => ⟨P * P', Q * Q', by rw [map_mul, map_mul, v, v', one_mul], by rw [map_mul, map_mul, e, e']; ring⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := fun ⟨P, Q, v, e⟩ ⟨P', Q', v', e'⟩ => ⟨P * Q' + P' * Q, Q * Q', by rw [map_mul, map_mul, v, v', one_mul], by simp only [map_add, map_mul, e, e']; ring⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := fun ⟨P, Q, v, e⟩ => ⟨-P, Q, v, by rw [map_neg, e, mul_neg]⟩
theorem aux_mem_lem_575 {η : σ → K} {s a : K} (m : s ∈ aux_sym_10910 k O η) (v : O.valuation s = 1) (n : s * a ∈ aux_sym_10910 k O η) : a ∈ aux_sym_10910 k O η := by
  obtain ⟨P, Q, w, e⟩ := m
  obtain ⟨P', Q', w', e'⟩ := n
  exact ⟨P' * Q, Q' * P, by rw [map_mul, map_mul, w', e, map_mul, w, v, one_mul, one_mul], by rw [map_mul, map_mul, e, e']; ring⟩
theorem aux_lem_16811 (P : MvPolynomial σ k) : pderiv none (rename some P) = 0 := by
  classical
  exact pderiv_eq_zero_of_notMem_vars fun m => by
    obtain ⟨_, -, e⟩ := mem_vars_rename _ _ m
    cases e
theorem aux_sym_713 {F : Type} [Field F] [Algebra F K] (η : Option σ → K) (p : Polynomial F) (h : ∀ n, algebraMap F K (p.coeff n) ∈ aux_sym_10910 k O (η ∘ some)) :
    ∃ (ψ : MvPolynomial (Option σ) k) (Q : MvPolynomial σ k), O.valuation (aeval (η ∘ some) Q) = 1 ∧ aeval η ψ = aeval (η ∘ some) Q * Polynomial.aeval (η none) p ∧
      aeval η (pderiv none ψ) = aeval (η ∘ some) Q * Polynomial.aeval (η none) p.derivative := by
  rw [p.as_sum_support]
  refine Finset.sum_induction _ (fun p : Polynomial F => ∃ (ψ : MvPolynomial (Option σ) k) (Q : MvPolynomial σ k), O.valuation (aeval (η ∘ some) Q) = 1 ∧
    aeval η ψ = aeval (η ∘ some) Q * Polynomial.aeval (η none) p ∧ aeval η (pderiv none ψ) = aeval (η ∘ some) Q * Polynomial.aeval (η none) p.derivative) ?_ ⟨0, 1, by simp, by simp, by simp⟩ fun n _ => ?_
  · rintro p p' ⟨ψ, Q, v, e, d⟩ ⟨ψ', Q', v', e', d'⟩
    refine ⟨ψ * rename some Q' + ψ' * rename some Q, Q * Q', by rw [map_mul, map_mul, v, v', one_mul], ?_, ?_⟩
    · simp only [map_add, map_mul, aeval_rename, e, e']
      ring
    · simp only [map_add, pderiv_mul, aux_lem_16811, mul_zero, add_zero, map_mul, aeval_rename, d, d']
      ring
  · obtain ⟨P, Q, v, e⟩ := h n
    refine ⟨rename some P * X none ^ n, Q, v, ?_, ?_⟩
    · rw [map_mul, map_pow, aeval_X, aeval_rename, e, Polynomial.aeval_monomial, mul_assoc]
    · rw [pderiv_mul, aux_lem_16811, zero_mul, zero_add, pderiv_pow, pderiv_X_self, mul_one, map_mul, map_mul, map_pow, aeval_X, aeval_rename, e, map_natCast,
        Polynomial.derivative_monomial, Polynomial.aeval_monomial, map_mul, map_natCast]
      ring
theorem aux_sym_7798 {η : σ → K} (c : ∀ c : k, algebraMap k K c ∈ O) (m : ∀ j, η j ∈ O) (P : MvPolynomial σ k) : aeval η P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact c a
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p j a => rw [map_mul, aeval_X]; exact mul_mem a (m j)
theorem aux_sym_2728 [IsAlgClosed k] [Finite σ] {η : σ → K} (m : ∀ P : MvPolynomial σ k, aeval η P ∈ O) {G : MvPolynomial σ k} (v : O.valuation (aeval η G) = 1) :
    ∃ q : σ → k, eval q G ≠ 0 ∧ ∀ P : MvPolynomial σ k, O.valuation (aeval η P) < 1 → eval q P = 0 := by
  let φ : MvPolynomial σ k →+* O := ((aeval η : MvPolynomial σ k →ₐ[k] K) : MvPolynomial σ k →+* K).codRestrict O m
  have e : ∀ P, P ∈ (IsLocalRing.maximalIdeal O).comap φ ↔ O.valuation (aeval η P) < 1 := fun P => O.valuation_lt_one_iff (φ P)
  by_contra n
  refine ((e G).1 ((IsPrime.vanishingIdeal_zeroLocus (K := k) ((IsLocalRing.maximalIdeal O).comap φ)).le fun y m => ?_)).ne v
  exact by_contra fun z => n ⟨y, z, fun P l => m P ((e P).2 l)⟩
end AuxNs2186.AuxNs1590

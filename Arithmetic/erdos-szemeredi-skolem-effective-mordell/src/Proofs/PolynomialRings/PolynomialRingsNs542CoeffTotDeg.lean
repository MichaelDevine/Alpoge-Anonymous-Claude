module
public import Proofs.PolynomialRings.MatrixLinearNs882MvpolyPolyMvpoly

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs882.PolynomialRingsNs542

open MvPolynomial

variable {n : ℕ}

theorem coeff_tot_deg_eq_of_mvpoly_poly_lem_10 (Δ : MvPolynomial (Fin (n + 2)) ℚ)
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) :
    (finSuccEquiv ℚ (n + 1) Δ).leadingCoeff = C (Δ.coeff (Finsupp.single 0 Δ.totalDegree)) := by
  have IsPolyCoeffNatDegLePred6 : Δ.degreeOf 0 = Δ.totalDegree := by
    refine le_antisymm (degreeOf_le_totalDegree Δ 0) ?_
    have := monomial_le_degreeOf 0 (mem_support_iff.2 hΔ)
    simpa using this
  rw [Polynomial.leadingCoeff, natDegree_finSuccEquiv, IsPolyCoeffNatDegLePred6]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [finSuccEquiv_coeff_coeff, coeff_C]
  by_cases hm : m = 0
  · subst hm
    simp [Finsupp.cons_zero_eq_single_zero]
  · rw [ite_eq_right_iff.2 fun h => absurd h.symm hm]
    apply coeff_eq_zero_of_totalDegree_lt
    have key : ∑ i ∈ (m.cons Δ.totalDegree).support, (m.cons Δ.totalDegree) i =
        Δ.totalDegree + ∑ i ∈ m.support, m i := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.1 hi),
        Fin.sum_univ_succ, Finsupp.cons_zero,
        Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.1 hi)]
      simp [Finsupp.cons_succ]
    have hpos : 0 < ∑ i ∈ m.support, m i := by
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hm
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
        (Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hi)
    rw [key]
    omega

theorem poly_coeff_prop_of_mvpoly_lem_2 (Δ : MvPolynomial (Fin (n + 2)) ℚ)
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) :
    (Polynomial.C (C (Δ.coeff (Finsupp.single 0 Δ.totalDegree))⁻¹) * finSuccEquiv ℚ (n + 1) Δ).Monic := by
  apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [coeff_tot_deg_eq_of_mvpoly_poly_lem_10 Δ hΔ, ← map_mul, inv_mul_cancel₀ hΔ, map_one]

theorem prime_mem_of_ideal_lem_2 {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {𝔭 : Ideal R}
    (h_step_hyp_14842 : 𝔭.IsPrime) {a : R} (ha : a ≠ 0) (h_mem_hyp_1752 : a ∈ 𝔭) : ∃ f, Prime f ∧ f ∣ a ∧ f ∈ 𝔭 := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl ha
  | h₂ x hx => exact absurd (Ideal.eq_top_of_isUnit_mem _ h_mem_hyp_1752 hx) h_step_hyp_14842.ne_top
  | h₃ a p ha0 hp ih =>
    rcases h_step_hyp_14842.mem_or_mem h_mem_hyp_1752 with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    · obtain ⟨f, hf, matrix_eq_lem_2288, h_step_hyp_60114⟩ := ih ha0 h
      exact ⟨f, hf, matrix_eq_lem_2288.mul_left _, h_step_hyp_60114⟩

theorem ideal_prime_exists_of_mvpoly_poly_lem_4 (Δ : MvPolynomial (Fin (n + 2)) ℚ)
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) {𝔭 : Ideal (MvPolynomial (Fin (n + 2)) ℚ)}
    (h_step_hyp_14842 : 𝔭.IsPrime) (h_mem_hyp_20 : Δ ∈ 𝔭) (hbot : 𝔭.comap (rename Fin.succ : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] _) = ⊥) :
    ∃ f, Prime f ∧ 𝔭 = Ideal.span {f} := by
  classical
  have h_le_hyp_10234 : Δ ≠ 0 := fun h => by simp [h] at hΔ
  obtain ⟨f, hf, h_step_hyp_49156, h_step_hyp_60114⟩ := prime_mem_of_ideal_lem_2 h_step_hyp_14842 h_le_hyp_10234 h_mem_hyp_20
  refine ⟨f, hf, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 h_step_hyp_60114)⟩
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  let _ : Algebra (MvPolynomial (Fin (n + 1)) ℚ) (MvPolynomial (Fin (n + 2)) ℚ ⧸ Ideal.span {f}) :=
    ((Ideal.Quotient.mk _).comp (rename Fin.succ).toRingHom).toAlgebra
  have heval : ∀ F, Ideal.Quotient.mk (Ideal.span {f}) F = (finSuccEquiv ℚ (n + 1) F).eval₂
      (algebraMap (MvPolynomial (Fin (n + 1)) ℚ) _) (Ideal.Quotient.mk _ (X 0)) := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a =>
      rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.eval₂_C]
      show _ = Ideal.Quotient.mk _ (rename Fin.succ (C a))
      rw [rename_C]
    | add p q hp hq => rw [map_add, hp, hq, map_add, Polynomial.eval₂_add]
    | mul_X p i hp =>
      rw [map_mul, hp, map_mul, Polynomial.eval₂_mul]
      congr 1
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [finSuccEquiv_X_zero, Polynomial.eval₂_X]
      · rw [finSuccEquiv_X_succ, Polynomial.eval₂_C]
        show _ = Ideal.Quotient.mk _ (rename Fin.succ (X j))
        rw [rename_X]
  have hx0 : IsIntegral (MvPolynomial (Fin (n + 1)) ℚ) (Ideal.Quotient.mk (Ideal.span {f}) (X 0)) := by
    refine ⟨_, poly_coeff_prop_of_mvpoly_lem_2 Δ hΔ, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← heval,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h_step_hyp_49156), mul_zero]
  have : Algebra.IsIntegral (MvPolynomial (Fin (n + 1)) ℚ) (MvPolynomial (Fin (n + 2)) ℚ ⧸ Ideal.span {f}) :=
    ⟨fun x => by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [heval, ← Polynomial.aeval_def]
      exact adjoin_le_integralClosure hx0 (Polynomial.aeval_mem_adjoin_singleton _ _)⟩
  have hI : (𝔭.map (Ideal.Quotient.mk (Ideal.span {f}))).under (MvPolynomial (Fin (n + 1)) ℚ) = ⊥ := by
    rw [eq_bot_iff] at hbot ⊢
    intro g hg
    apply hbot
    rw [Ideal.mem_comap]
    have hg' : Ideal.Quotient.mk _ (rename Fin.succ g) ∈ 𝔭.map (Ideal.Quotient.mk (Ideal.span {f})) := hg
    exact (Ideal.mem_quotient_iff_mem ((Ideal.span_singleton_le_iff_mem _).2 h_step_hyp_60114)).1 hg'
  have h_ideal_eq_hyp_26 := Ideal.eq_bot_of_under_eq_bot hI
  intro x hx
  have hx' : Ideal.Quotient.mk (Ideal.span {f}) x ∈ 𝔭.map (Ideal.Quotient.mk (Ideal.span {f})) :=
    Ideal.mem_map_of_mem _ hx
  rw [h_ideal_eq_hyp_26, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx'
  exact hx'

theorem mvpoly_poly_eq_lem_590 {N : ℕ} (p : MvPolynomial (Fin N) ℤ) :
    aeval (X : Fin N → MvPolynomial (Fin N) ℚ) p = map (Int.castRingHom ℚ) p := by
  have : (aeval (X : Fin N → MvPolynomial (Fin N) ℚ) : MvPolynomial (Fin N) ℤ →ₐ[ℤ] _).toRingHom =
      map (Int.castRingHom ℚ) :=
    MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by simp)
  exact DFunLike.congr_fun this p

public theorem polynomial_rings_eq_lem_5406 : IsMvpolyPolyEqPred78 := by
  intro artin_galois_exists_of_submodule_matrix_lem K _ _ N n z b rel Δ hind hint hclosed det_exists_lem_30 hΔ
  classical
  set 𝔞 := Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪
    {map (Int.castRingHom ℚ) (rename b Δ)} ∪
    {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (mvpolyPolyMvpolyDef rel B e)})
    with prop_fld_466
  set h_eq_hyp_7414 := map (Int.castRingHom ℚ) Δ with h_step_hyp_14556
  have h_coeff_hyp_32 : h_eq_hyp_7414.coeff (Finsupp.single 0 h_eq_hyp_7414.totalDegree) ≠ 0 := by
    have IsPolyCoeffNatDegLePred6 : h_eq_hyp_7414.totalDegree = Δ.totalDegree := by
      simp only [h_step_hyp_14556, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective Δ (f := Int.castRingHom ℚ) Int.cast_injective]
    rw [IsPolyCoeffNatDegLePred6, h_step_hyp_14556, coeff_map, eq_intCast]
    exact_mod_cast hΔ
  have h_eq_hyp_322 : ∀ q : Ideal (MvPolynomial (Fin N) ℚ), q.IsPrime → 𝔞 ≤ q →
      q.comap (rename (b ∘ Fin.succ) : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] _) ≠ ⊥ := by
    intro q hq h_step_hyp_35744 hbot
    have h_step_hyp_14842 : (q.comap (rename b : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] _)).IsPrime := Ideal.comap_isPrime _ _
    have h_mem_hyp_20 : h_eq_hyp_7414 ∈ q.comap (rename b : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] _) := by
      rw [Ideal.mem_comap, h_step_hyp_14556, ← map_rename]
      exact h_step_hyp_35744 (Ideal.subset_span (Or.inl (Or.inr rfl)))
    have h_mvpoly_poly_hyp_38 : (q.comap (rename b : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] _)).comap
        (rename Fin.succ : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] _) = ⊥ := by
      rw [eq_bot_iff] at hbot ⊢
      intro x hx
      apply hbot
      rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename] at hx
      rw [Ideal.mem_comap]
      exact hx
    obtain ⟨f, hf, h_step_hyp_42940⟩ := ideal_prime_exists_of_mvpoly_poly_lem_4 h_eq_hyp_7414 h_coeff_hyp_32 h_step_hyp_14842 h_mem_hyp_20 h_mvpoly_poly_hyp_38
    have h_step_hyp_30622 : RingHom.ker (aeval (R := ℚ) z) ≤ q := by
      rw [det_exists_lem_30]
      exact le_trans (Ideal.span_mono fun x hx => Or.inl (Or.inl hx)) h_step_hyp_35744
    obtain ⟨B, e, hB, diff_det_eq_of_matrix_lem_6⟩ := artin_galois_exists_of_submodule_matrix_lem K (Fin N) ℕ (Fin (n + 2)) z b rel q f hind hint hclosed det_exists_lem_30 hq h_step_hyp_30622 hf h_step_hyp_42940
    simp only [Fintype.card_fin] at hB
    apply diff_det_eq_of_matrix_lem_6
    convert h_step_hyp_35744 (Ideal.subset_span (Or.inr ⟨B, e, hB, rfl⟩)) using 1
    rw [mvpolyPolyMvpolyDef, ← mvpoly_poly_eq_lem_590, AlgHom.map_det]
    rfl
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin N) ℚ) 𝔞
  have hex : ∀ q ∈ 𝔞.minimalPrimes, ∃ x ∈ q.comap (rename (b ∘ Fin.succ) : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] _),
      x ≠ 0 := fun q hq => Submodule.exists_mem_ne_zero_of_ne_bot (h_eq_hyp_322 q hq.1.1 hq.1.2)
  choose! g hg hg0 using hex
  have h_ne_zero_hyp_1506 : ∏ q ∈ hfin.toFinset, g q ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => hg0 q (hfin.mem_toFinset.1 hq)
  have h_integral_hyp_2 : rename (b ∘ Fin.succ) (∏ q ∈ hfin.toFinset, g q) ∈ 𝔞.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine Submodule.mem_sInf.2 fun q hq => ?_
    have h1 : rename (b ∘ Fin.succ) (g q) ∈ q := hg q hq
    exact Ideal.mem_of_dvd q (map_dvd _ (Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 hq))) h1
  obtain ⟨k, hk⟩ := h_integral_hyp_2
  exact ⟨(∏ q ∈ hfin.toFinset, g q) ^ k, pow_ne_zero _ h_ne_zero_hyp_1506, by rw [map_pow]; exact hk⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs882.PolynomialRingsNs542

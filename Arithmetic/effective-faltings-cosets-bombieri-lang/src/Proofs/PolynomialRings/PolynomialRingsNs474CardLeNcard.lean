module
public import Proofs.ArtinGalois.PolynomialRingsNs2204Le296

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs474
open MvPolynomial PolynomialRingsNs2204

theorem card_le_of_ncard_lem {Γ : Type} {s : Set Γ} (hs : s.Finite) {N : ℕ} (h : s.encard ≤ N) :
    hs.toFinset.card ≤ N := by
  rw [hs.encard_eq_coe_toFinset_card] at h
  exact_mod_cast h

theorem polynomial_rings_prop_of_prime_coeff_lem {S : MatrixLinearNs708} {O : ValuationSubring S.E} (R : ArtinGaloisNs70 S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (h_step_hyp_45388 : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_lt_hyp_1852 : IsArtinGaloisPropPred74 O p I) (w : S.G.CoreArithmeticNs62 S.E) (a : ℕ) (hG : w ∈ R.G₀) (hw : R.ConvexMeasurePermNs w)
        (hpa : p ^ a • w = 0)
    (hτ : ∀ τ ∈ I, S.arithmeticAction τ w - w ∈ R.S₀) : (R.n * p ^ h_lt_hyp_1852.toFinset.card) • w ∈ R.S₀ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (val_le_lem_296 O t)) h_step_hyp_45388
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.CoreArithmeticNs62 S.E := fun i => p ^ i • w with h_step_hyp_53260
  have h_eq_hyp_1560 : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.ConvexMeasurePermNs (X i) := fun i => (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ hw _).1
  have h_step_hyp_34398 : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [h_step_hyp_53260, pow_succ, smul_smul, mul_comm]
  have h_step_hyp_2660 : ∀ i, ∀ τ ∈ I, S.arithmeticAction τ (X i) - X i ∈ R.S₀ := fun i τ h_step_hyp_33114 => by
    simp only [h_step_hyp_53260, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ h_step_hyp_33114) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, h_step_hyp_53260]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.abelian_heights_eq_lem_3072 (X i) with h_step_hyp_56340
  have hn : ∀ i, R.abelian_heights_eq_lem_3072 (R.n • X i) = R.abelian_heights_eq_lem_3072 (X i) := fun i => R.artin_galois_eq_lem_9226 (hXs i) (h_eq_hyp_1560 i) hj
      (hper i)
  have core_arithmetic_exists_lem_630 : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.val_le_lem_188 (hXs i) (h_eq_hyp_1560 i) p
    rw [← h_step_hyp_34398, hn (i + 1)] at h
    exact h
  have h_lt_hyp_516 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.polynomial_rings_le_lem_502 (hXs i) (h_eq_hyp_1560 i)) (hXs i).polynomial_rings_lt_lem_192
  have h_exists_hyp_268 : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (core_arithmetic_exists_lem_630 i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt h_step_hyp_45388 (h_lt_hyp_516 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using core_arithmetic_exists_lem_630 i) zero_le
  have IsTensorLiouvillePropPred10 : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have h_step_hyp_61424 : X i = 0 := by
      simp only [h_step_hyp_53260]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul,
          hpa,
        smul_zero]
    simp only [h_step_hyp_56340, h_step_hyp_61424, R.artin_galois_eq_zero_lem_394]
  have h_val_hyp_56 : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push Not at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.val_le_lem_126 (hXs (i + k)) (h_eq_hyp_1560 (i + k)) p (hn (i + k)) ih.2
        rw [← h_step_hyp_34398, hn (i + k + 1)] at hl
        refine ⟨fun h_step_hyp_21172 => ?_, lt_trans (h_exists_hyp_268 _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (h_step_hyp_21172 ▸ hl) zero_le
        rcases mul_eq_zero.1 this with h | h
        · exact h_val_hyp_56 h
        · exact ih.1 h
    exact (key a).1 (IsTensorLiouvillePropPred10 (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨polynomial_rings_le_of_mvpoly_poly_lem_152 i h0, (h_lt_hyp_516 i).le, R.convex_measure_exists_lem_512 I hI (hXs i) (h_eq_hyp_1560 i) (h_step_hyp_2660 i)⟩
  have hK := card_eq_zero_lem V _ h_lt_hyp_1852 hmem h_exists_hyp_268 hz
  set K := h_lt_hyp_1852.toFinset.card
  have hps := R.artin_galois_le_lem_1478 (hXs K) (h_eq_hyp_1560 K)
  have h0 : R.IsSuppAbsLePred (X K) = 0 := ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_234 _ hps.1 hK
  have h := (R.artin_galois_mem_lem_738 (hXs K) (h_eq_hyp_1560 K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end Corollaries.LogCotangent.PolynomialRingsNs474

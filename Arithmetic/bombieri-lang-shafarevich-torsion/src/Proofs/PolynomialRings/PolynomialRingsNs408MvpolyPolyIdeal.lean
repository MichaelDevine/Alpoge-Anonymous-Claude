import Mathlib
import Proofs.MatrixLinear.ZDerivMemPred4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z

theorem mvpoly_poly_ideal_exists_lem_24 : ringKrullDim MatrixLinearNs2040 = 8 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem ideal_le_of_prime_lem {R : Type} [CommRing R] [IsNoetherianRing R] (I p : Ideal R)
    (hp : p ∈ I.minimalPrimes) : ∃ e : R, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I := by
  classical
  have hpP : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  let S := hfin.toFinset.erase p
  let A : Ideal R := S.inf id
  have hA : ¬ A ≤ p := by
    intro h
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' hpP).1 h
    have hq' := Finset.mem_erase.1 hq
    have hqm : q ∈ I.minimalPrimes := hfin.mem_toFinset.1 hq'.2
    exact hq'.1 (le_antisymm hqp (hp.2 hqm.1 hqp))
  obtain ⟨e, h_step_hyp_44916, hep⟩ := SetLike.not_le_iff_exists.1 hA
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_refl I.radical)
    (IsNoetherian.noetherian I.radical)
  refine ⟨e ^ c, fun h => hep (hpP.mem_of_pow_mem _ h), c, ?_⟩
  rw [← Ideal.span_singleton_pow, ← mul_pow]
  refine le_trans (Ideal.pow_right_mono ?_ c) hc
  rw [← Ideal.sInf_minimalPrimes]
  refine le_sInf fun q hq => ?_
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_le_right
  · have h_mem_hyp_2486 : q ∈ S := Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩
    refine le_trans (Ideal.mul_le_left (I := Ideal.span {e}) (J := p)) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Finset.inf_le h_mem_hyp_2486 : A ≤ id q) h_step_hyp_44916

theorem log_card_sum_le_lem (I : ℕ → Ideal MatrixLinearNs2040) (q : Ideal MatrixLinearNs2040) (hmono : ∀ r < 9, I r ≤ I (r + 1))
    (h_step_hyp_23802 : ∀ r < 9, ¬ ∃ p : Ideal MatrixLinearNs2040, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q) :
    ∀ n ≤ 9, ∀ P ∈ (I n).minimalPrimes, P ≤ q →
      ∃ s : LTSeries (PrimeSpectrum MatrixLinearNs2040), s.length = n ∧ s.last.asIdeal = P := by
  intro n
  induction n with
  | zero =>
    intro _ P hP _
    exact ⟨RelSeries.singleton _ ⟨P, hP.1.1⟩, rfl, rfl⟩
  | succ n ih =>
    intro hn P hP h_eq_hyp_1520
    have : P.IsPrime := hP.1.1
    obtain ⟨P', hP', h_step_hyp_32178⟩ :=
      Ideal.exists_minimalPrimes_le ((hmono n (by omega)).trans hP.1.2)
    by_cases heq : P' = P
    · exact absurd ⟨P', hP', heq ▸ hP.1.2, h_step_hyp_32178.trans h_eq_hyp_1520⟩ (h_step_hyp_23802 n (by omega))
    · obtain ⟨s, hs, polynomial_rings_eq_lem_5442⟩ := ih (by omega) P' hP' (h_step_hyp_32178.trans h_eq_hyp_1520)
      have hlt : s.last < ⟨P, hP.1.1⟩ := by
        change s.last.asIdeal < P
        rw [polynomial_rings_eq_lem_5442]
        exact lt_of_le_of_ne h_step_hyp_32178 heq
      exact ⟨s.snoc ⟨P, hP.1.1⟩ hlt, by simp [hs], by simp⟩

end AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

theorem ideal_prime_exists_lem_4 : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsMatrixLinearNeZeroPred36 := by
  intro I q hq hmono h_eq_hyp_32
  by_contra hno
  have h_step_hyp_23802 : ∀ r < 9, ¬ ∃ p : Ideal MatrixLinearNs2040, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q := by
    rintro r hr ⟨p, hp, h1, h2⟩
    obtain ⟨e, he, c, hc⟩ := ideal_le_of_prime_lem (I r) p hp
    exact hno ⟨r, hr, p, hp.1.1, h1, h2, e, he, c, hc⟩
  obtain ⟨P, hP, h_eq_hyp_1520⟩ := Ideal.exists_minimalPrimes_le h_eq_hyp_32
  obtain ⟨s, hs, -⟩ := log_card_sum_le_lem I q hmono h_step_hyp_23802 9 le_rfl P hP h_eq_hyp_1520
  have h := Order.LTSeries.length_le_krullDim s
  rw [hs] at h
  have h_dvd_hyp_98 : Order.krullDim (PrimeSpectrum MatrixLinearNs2040) = 8 := mvpoly_poly_ideal_exists_lem_24
  rw [h_dvd_hyp_98] at h
  exact absurd h (by decide)

end AbelianHeightsNs446.MatrixLinearNs1640

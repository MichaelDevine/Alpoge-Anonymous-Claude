import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs1321

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z

theorem aux_eq_lem_10875 : ringKrullDim aux_sym_7951 = 8 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem aux_lem_1200 {R : Type} [CommRing R] [IsNoetherianRing R] (I p : Ideal R)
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
  obtain ⟨e, h_step_39651, hep⟩ := SetLike.not_le_iff_exists.1 hA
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
  · have h_step_32101 : q ∈ S := Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩
    refine le_trans (Ideal.mul_le_left (I := Ideal.span {e}) (J := p)) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Finset.inf_le h_step_32101 : A ≤ id q) h_step_39651

theorem aux_decl_49 (I : ℕ → Ideal aux_sym_7951) (q : Ideal aux_sym_7951) (hmono : ∀ r < 9, I r ≤ I (r + 1))
    (h_step_21078 : ∀ r < 9, ¬ ∃ p : Ideal aux_sym_7951, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q) :
    ∀ n ≤ 9, ∀ P ∈ (I n).minimalPrimes, P ≤ q →
      ∃ s : LTSeries (PrimeSpectrum aux_sym_7951), s.length = n ∧ s.last.asIdeal = P := by
  intro n
  induction n with
  | zero =>
    intro _ P hP _
    exact ⟨RelSeries.singleton _ ⟨P, hP.1.1⟩, rfl, rfl⟩
  | succ n ih =>
    intro hn P hP h_step_8840
    have : P.IsPrime := hP.1.1
    obtain ⟨P', hP', h_step_28376⟩ :=
      Ideal.exists_minimalPrimes_le ((hmono n (by omega)).trans hP.1.2)
    by_cases heq : P' = P
    · exact absurd ⟨P', hP', heq ▸ hP.1.2, h_step_28376.trans h_step_8840⟩ (h_step_21078 n (by omega))
    · obtain ⟨s, hs, aux_sym_8119⟩ := ih (by omega) P' hP' (h_step_28376.trans h_step_8840)
      have hlt : s.last < ⟨P, hP.1.1⟩ := by
        change s.last.asIdeal < P
        rw [aux_sym_8119]
        exact lt_of_le_of_ne h_step_28376 heq
      exact ⟨s.snoc ⟨P, hP.1.1⟩ hlt, by simp [hs], by simp⟩

end aux_sym_8266.aux_sym_6392.AuxNs1321

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.AuxNs1321

theorem aux_lem_11088 : aux_sym_8266.aux_sym_6392.Z.auxDef_7184 := by
  intro I q hq hmono h_step_256
  by_contra hno
  have h_step_21078 : ∀ r < 9, ¬ ∃ p : Ideal aux_sym_7951, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q := by
    rintro r hr ⟨p, hp, h1, h2⟩
    obtain ⟨e, he, c, hc⟩ := aux_lem_1200 (I r) p hp
    exact hno ⟨r, hr, p, hp.1.1, h1, h2, e, he, c, hc⟩
  obtain ⟨P, hP, h_step_8840⟩ := Ideal.exists_minimalPrimes_le h_step_256
  obtain ⟨s, hs, -⟩ := aux_decl_49 I q hmono h_step_21078 9 le_rfl P hP h_step_8840
  have h := Order.LTSeries.length_le_krullDim s
  rw [hs] at h
  have h_step_21241 : Order.krullDim (PrimeSpectrum aux_sym_7951) = 8 := aux_eq_lem_10875
  rw [h_step_21241] at h
  exact absurd h (by decide)

end aux_sym_8266.aux_sym_6392

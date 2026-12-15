import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace MatrixLinearNs1952

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ArtinGaloisNs80 L K} {b : Fin (X.M + 1)}

theorem mvpoly_poly_weighted_homog_iff_lem {O : ValuationSubring K} {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)}
    (hO : (O : Set K) = X.localRing b q) (y : K) : y ∈ O ↔ y ∈ X.localRing b q := by
  rw [← SetLike.mem_coe, hO]

theorem val_lt_of_ideal_prime_lem {O : ValuationSubring K} {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)}
    (hO : (O : Set K) = X.localRing b q) {s : X.artin_galois_eq_lem_7100 b} (hs : s ∈ q.asIdeal)
    (h0 : (s : K) ≠ 0) : O.valuation (s : K) < 1 := by
  have h1 : O.valuation (s : K) ≤ 1 :=
    (O.valuation_le_one_iff _).2 ((mvpoly_poly_weighted_homog_iff_lem hO _).2 (ideal_prime_mem_lem_18 q s.2))
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hinv : (s : K)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, heq, inv_one]
  obtain ⟨t, ht, core_arithmetic_prop_lem_2528⟩ := (mvpoly_poly_weighted_homog_iff_lem hO _).1 hinv
  have primeSpectrumIdealPrimeDef : t = ⟨_, core_arithmetic_prop_lem_2528⟩ * s := Subtype.ext (by
    change (t : K) = (t : K) * (s : K)⁻¹ * (s : K)
    field_simp)
  exact ht (primeSpectrumIdealPrimeDef ▸ q.asIdeal.mul_mem_left _ hs)

theorem fin_place_eq_of_prime_spectrum_lem {O : ValuationSubring K} {π : K} (hπ : IsValExistsPred2 O π) {g : K} (hg : g ≠ 0)
    (h_mem_hyp_4208 : g ∈ O) : ∃ n : ℕ, O.valuation g = O.valuation π ^ n := by
  obtain ⟨j, hj⟩ := hπ.2 g hg
  have h_step_hyp_15080 : O.valuation π < 1 := hπ.1.val_lt_of_irred_lem
  have nat_deg_lt_fld_2 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1.1
  have hg1 : O.valuation g ≤ 1 := (O.valuation_le_one_iff _).2 h_mem_hyp_4208
  have hj0 : 0 ≤ j := by
    by_contra hneg
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -((m : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
    have : O.valuation g = (O.valuation π ^ (m + 1))⁻¹ := by
      rw [hj, hm, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    have hlt : O.valuation π ^ (m + 1) < 1 := pow_lt_one' h_step_hyp_15080 (Nat.succ_ne_zero m)
    rw [this] at hg1
    have hmul := mul_le_mul' hg1 (le_refl (O.valuation π ^ (m + 1)))
    rw [inv_mul_cancel₀ (pow_ne_zero _ nat_deg_lt_fld_2), one_mul] at hmul
    exact absurd hmul (not_le.2 hlt)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  exact ⟨n, by rw [hj, zpow_natCast]⟩

theorem ideal_eq_of_prime_lem_34 {O : ValuationSubring K} {π : K} {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)}
    (hπ : IsValExistsPred2 O π) (hO : (O : Set K) = X.localRing b q) (htop : O ≠ ⊤) :
    q.asIdeal.height = 1 := by
  have hbot : q.asIdeal ≠ ⊥ := by
    intro hq
    refine htop (top_unique fun y _ => ?_)
    obtain ⟨a, s, ha, hs, hs0, rfl⟩ := polynomial_rings_exists_of_ideal_prime_lem_8 X b y
    refine (mvpoly_poly_weighted_homog_iff_lem hO _).2 ⟨⟨s, hs⟩, fun h => hs0 ?_, ?_⟩
    · rw [hq, Ideal.mem_bot] at h
      exact congrArg Subtype.val h
    · change s * (a / s) ∈ X.artin_galois_eq_lem_7100 b
      rwa [mul_div_cancel₀ _ hs0]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ p : Ideal (X.artin_galois_eq_lem_7100 b), p.IsPrime → p < q.asIdeal → p = ⊥ := by
    intro p hp hpq
    by_contra hp0
    obtain ⟨g, hgp, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    obtain ⟨s, hsq, mvpoly_poly_submodule_exists_lem_6⟩ := SetLike.exists_of_lt hpq
    have h_ne_zero_hyp_436 : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hs0 : (s : K) ≠ 0 := fun h => mvpoly_poly_submodule_exists_lem_6 ((Subtype.ext h : s = 0) ▸ p.zero_mem)
    have h_val_hyp_226 : O.valuation (s : K) ≤ O.valuation π := (hπ.1.2 _).1 (val_lt_of_ideal_prime_lem hO hsq hs0)
    obtain ⟨n, hn⟩ := fin_place_eq_of_prime_spectrum_lem hπ h_ne_zero_hyp_436 ((mvpoly_poly_weighted_homog_iff_lem hO _).2 (ideal_prime_mem_lem_18 q g.2))
    have hmem : (s : K) ^ n / g ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, hn,
        div_le_one₀ (zero_lt_iff.2 (by rw [← hn]; exact (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_436))]
      exact pow_le_pow_left' h_val_hyp_226 n
    obtain ⟨t, ht, core_arithmetic_prop_lem_2528⟩ := (mvpoly_poly_weighted_homog_iff_lem hO _).1 hmem
    have primeSpectrumIdealPrimeDef : t * s ^ n = ⟨_, core_arithmetic_prop_lem_2528⟩ * g := Subtype.ext (by
      change (t : K) * (s : K) ^ n = (t : K) * ((s : K) ^ n / g) * g
      field_simp)
    have core_arithmetic_prop_lem_2620 : t * s ^ n ∈ p := primeSpectrumIdealPrimeDef ▸ p.mul_mem_left _ hgp
    rcases hp.mem_or_mem core_arithmetic_prop_lem_2620 with h | h
    · exact ht (hpq.le h)
    · exact mvpoly_poly_submodule_exists_lem_6 (hp.mem_of_pow_mem n h)
  refine le_antisymm ?_ ?_
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ideal.height_le_iff]
    intro p hp hpq
    rw [polynomial_rings_le_of_mvpoly_poly_lem_152 p hp hpq, Ideal.height_bot]
    exact zero_lt_one
  · exact Order.one_le_iff_ne_zero.2 fun h => hbot (Ideal.height_eq_zero_iff_eq_bot.1 h)

end MatrixLinearNs1952

theorem MatrixLinearNs1952 : IsArtinGaloisEqPred562 := by
  intro hSC h_le_hyp_12488 hD L K _ _ _ _ X n O hn hX hP
  obtain ⟨htop, b, q, hO⟩ := hP
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨htop, b, q, hO⟩
  obtain ⟨O', log_height_le_lem_26, h_eq_hyp_4800⟩ := h_le_hyp_12488 L K n (X.artin_galois_eq_lem_7100 b) (hSC L K X n hn hX b) hn q
    (MatrixLinearNs1952.ideal_eq_of_prime_lem_34 hπ hO htop)
  have h_zmod_eq_hyp_14 : O' = O := SetLike.coe_injective (h_eq_hyp_4800.trans hO.symm)
  exact h_zmod_eq_hyp_14 ▸ log_height_le_lem_26

end Arithmetic2.ArtinGaloisNs2112

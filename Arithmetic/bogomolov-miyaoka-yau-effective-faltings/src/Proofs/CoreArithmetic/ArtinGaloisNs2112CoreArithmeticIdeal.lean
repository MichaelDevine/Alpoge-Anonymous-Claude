import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace CoreArithmeticNs3488

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ArtinGaloisNs80 L K} {b : Fin (X.M + 1)}

theorem core_arithmetic_prop_of_ideal_prime_lem_8 {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)} {g : X.artin_galois_eq_lem_7100 b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : (g : K)⁻¹ ∉ X.localRing b q := by
  rintro ⟨s, hs, h⟩
  apply hs
  have hs' : s = g * ⟨_, h⟩ := Subtype.ext (by push_cast; field_simp)
  rw [hs']
  exact q.asIdeal.mul_mem_right _ hg

theorem val_lt_of_ideal_prime_lem_2 {O : ValuationSubring K} {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)}
    (hO : (O : Set K) = X.localRing b q) {g : X.artin_galois_eq_lem_7100 b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : O.valuation (g : K) < 1 := by
  by_contra hlt
  push Not at hlt
  apply core_arithmetic_prop_of_ideal_prime_lem_8 hg0 hg
  rw [← hO, SetLike.mem_coe]
  exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hlt)

theorem val_eq_lem_416 {O : ValuationSubring K} {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)}
    (hO : (O : Set K) = X.localRing b q) {s : X.artin_galois_eq_lem_7100 b} (hs : s ∉ q.asIdeal) :
    O.valuation (s : K) = 1 := by
  have h1 : (s : K) ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact ideal_prime_mem_lem_18 q s.2
  have h2 : (s : K)⁻¹ ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact artin_galois_mem_of_ideal_prime_lem_4 hs
  have h_eq_hyp_8490 := (O.valuation_le_one_iff _).2 h1
  have h2' := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation (s : K) * O.valuation (s : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (zmod_exists_lem_38 hs), map_one]
  refine le_antisymm h_eq_hyp_8490 ?_
  calc (1 : _) = O.valuation (s : K) * O.valuation (s : K)⁻¹ := hm.symm
    _ ≤ O.valuation (s : K) * 1 := mul_le_mul_right h2' _
    _ = O.valuation (s : K) := mul_one _

theorem ideal_prime_prop_lem_8 {O : ValuationSubring K} {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)}
    (hO : (O : Set K) = X.localRing b q) {π : K} (hπ : IsValExistsPred2 O π) {g : X.artin_galois_eq_lem_7100 b}
    (hg0 : (g : K) ≠ 0) (hg : g ∈ q.asIdeal) : (Ideal.span {g}).IsMinimalPrime q.asIdeal := by
  refine ⟨⟨q.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hg⟩, fun p hp hpq => ?_⟩
  let P : PrimeSpectrum (X.artin_galois_eq_lem_7100 b) := ⟨p, hp.1⟩
  have h_eq_hyp_1520 : P ≤ q := hpq
  have h_step_hyp_13988 : g ∈ P.asIdeal := hp.2 (Ideal.mem_span_singleton_self g)
  intro c hc
  by_contra hcp
  have hc0 : (c : K) ≠ 0 := zmod_exists_lem_38 (q := P) hcp
  have hvc : O.valuation (c : K) < 1 := val_lt_of_ideal_prime_lem_2 hO hc0 hc
  obtain ⟨j, hj⟩ := hπ.2 g hg0
  have h_eq_hyp_9698 : O.valuation (c : K) ≤ O.valuation π := (hπ.1.2 c).1 hvc
  have h_step_hyp_15080 : O.valuation π ≤ 1 := hπ.1.val_lt_of_irred_lem.le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, O.valuation (c : K) ^ N ≤ O.valuation (g : K) := by
    rcases Int.eq_nat_or_neg j with ⟨N, rfl | rfl⟩
    · exact ⟨N, by rw [hj, zpow_natCast]; exact pow_le_pow_left₀ zero_le h_eq_hyp_9698 N⟩
    · refine ⟨0, ?_⟩
      rw [pow_zero, hj, zpow_neg, zpow_natCast]
      have hpos : 0 < O.valuation π ^ N :=
        pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ.1.1)) N
      exact (one_le_inv₀ hpos).2 (pow_le_one₀ zero_le h_step_hyp_15080)
  have hg1 : 0 < O.valuation (g : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
  have hw : (c : K) ^ N / g ∈ O :=
    (O.valuation_le_one_iff _).1 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN hg1.le)
  have h1 : (c : K)⁻¹ ∈ X.localRing b P := artin_galois_mem_of_ideal_prime_lem_4 hcp
  have h2 : (c : K) ^ N / g ∈ X.localRing b P := by
    apply prime_subset_lem_6 h_eq_hyp_1520
    rw [← hO]; exact hw
  have he : (g : K)⁻¹ = (c : K)⁻¹ ^ N * ((c : K) ^ N / g) := by
    rw [inv_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero N hc0), one_div]
  exact core_arithmetic_prop_of_ideal_prime_lem_8 (q := P) hg0 h_step_hyp_13988 (he ▸ (core_arithmetic_eq_lem_236 P).mul_mem ((core_arithmetic_eq_lem_236 P).pow_mem h1 N) h2)

theorem abs_sum_le_lem_220 (hD : ArtinGaloisCoreNs) (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) {g h : K}
    (hg : g ∈ X.artin_galois_eq_lem_7100 b) (hh : h ∈ X.artin_galois_eq_lem_7100 b) (hg0 : g ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) :
    {O : ValuationSubring K | O ≠ ⊤ ∧ ∃ q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b),
      (O : Set K) = X.localRing b q ∧ (O.valuation g ≠ 1 ∨ O.valuation h ≠ 1)}.Finite := by
  have : IsNoetherianRing (X.artin_galois_eq_lem_7100 b) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  let F : Set (Ideal (X.artin_galois_eq_lem_7100 b)) :=
    (Ideal.span {(⟨g, hg⟩ : X.artin_galois_eq_lem_7100 b)}).minimalPrimes ∪
      (Ideal.span {(⟨h, hh⟩ : X.artin_galois_eq_lem_7100 b)}).minimalPrimes
  have hF : F.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).union
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)
  let f : Ideal (X.artin_galois_eq_lem_7100 b) → Set K :=
    fun I => {y | ∃ s : X.artin_galois_eq_lem_7100 b, s ∉ I ∧ (s : K) * y ∈ X.artin_galois_eq_lem_7100 b}
  refine ((hF.image f).preimage SetLike.coe_injective.injOn).subset ?_
  rintro O ⟨h_ne_hyp_202, q, hO, core_arithmetic_eq_lem_15176⟩
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨h_ne_hyp_202, b, q, hO⟩
  refine ⟨q.asIdeal, ?_, hO.symm⟩
  by_cases hgq : (⟨g, hg⟩ : X.artin_galois_eq_lem_7100 b) ∈ q.asIdeal
  · exact Or.inl (ideal_prime_prop_lem_8 hO hπ hg0 hgq)
  by_cases h_ideal_hyp_76 : (⟨h, hh⟩ : X.artin_galois_eq_lem_7100 b) ∈ q.asIdeal
  · exact Or.inr (ideal_prime_prop_lem_8 hO hπ infPlaceFinPlaceDiscrDef h_ideal_hyp_76)
  exact (core_arithmetic_eq_lem_15176.elim (· (val_eq_lem_416 hO hgq)) (· (val_eq_lem_416 hO h_ideal_hyp_76))).elim

end CoreArithmeticNs3488

theorem CoreArithmeticNs3488 : SuppStruct4 := by
  intro hD L K _ _ _ X a ha
  choose g h hg hh infPlaceFinPlaceDiscrDef hgh using fun b => polynomial_rings_exists_of_ideal_prime_lem_8 X b a
  have hg0 : ∀ b, g b ≠ 0 := fun b h0 => ha (by rw [hgh b, h0, zero_div])
  refine (Set.finite_iUnion fun b =>
    CoreArithmeticNs3488.abs_sum_le_lem_220 hD X b (hg b) (hh b) (hg0 b) (infPlaceFinPlaceDiscrDef b)).subset ?_
  rintro O ⟨⟨h_ne_hyp_202, b, q, hO⟩, core_arithmetic_eq_lem_15176⟩
  refine Set.mem_iUnion.2 ⟨b, h_ne_hyp_202, q, hO, ?_⟩
  by_contra hc
  push Not at hc
  exact core_arithmetic_eq_lem_15176 (by rw [hgh b, map_div₀, hc.1, hc.2, div_one])

end Arithmetic2.ArtinGaloisNs2112

import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs5967

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : AuxNs400 L K} {b : Fin (X.M + 1)}

theorem aux_lem_20970 {q : PrimeSpectrum (X.aux_sym_7565 b)} {g : X.aux_sym_7565 b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : (g : K)⁻¹ ∉ X.aux_sym_5398 b q := by
  rintro ⟨s, hs, h⟩
  apply hs
  have hs' : s = g * ⟨_, h⟩ := Subtype.ext (by push_cast; field_simp)
  rw [hs']
  exact q.asIdeal.mul_mem_right _ hg

theorem aux_lt_lem_218 {O : ValuationSubring K} {q : PrimeSpectrum (X.aux_sym_7565 b)}
    (hO : (O : Set K) = X.aux_sym_5398 b q) {g : X.aux_sym_7565 b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : O.valuation (g : K) < 1 := by
  by_contra hlt
  push Not at hlt
  apply aux_lem_20970 hg0 hg
  rw [← hO, SetLike.mem_coe]
  exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hlt)

theorem aux_eq_lem_15137 {O : ValuationSubring K} {q : PrimeSpectrum (X.aux_sym_7565 b)}
    (hO : (O : Set K) = X.aux_sym_5398 b q) {s : X.aux_sym_7565 b} (hs : s ∉ q.asIdeal) :
    O.valuation (s : K) = 1 := by
  have h1 : (s : K) ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact aux_mem_lem_2205 q s.2
  have h2 : (s : K)⁻¹ ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact aux_mem_lem_290 hs
  have h_step_48525 := (O.valuation_le_one_iff _).2 h1
  have h2' := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation (s : K) * O.valuation (s : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (aux_ne_zero_lem_578 hs), map_one]
  refine le_antisymm h_step_48525 ?_
  calc (1 : _) = O.valuation (s : K) * O.valuation (s : K)⁻¹ := hm.symm
    _ ≤ O.valuation (s : K) * 1 := mul_le_mul_right h2' _
    _ = O.valuation (s : K) := mul_one _

theorem ideal_lem_28 {O : ValuationSubring K} {q : PrimeSpectrum (X.aux_sym_7565 b)}
    (hO : (O : Set K) = X.aux_sym_5398 b q) {π : K} (hπ : auxDef_131 O π) {g : X.aux_sym_7565 b}
    (hg0 : (g : K) ≠ 0) (hg : g ∈ q.asIdeal) : (Ideal.span {g}).IsMinimalPrime q.asIdeal := by
  refine ⟨⟨q.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hg⟩, fun p hp hpq => ?_⟩
  let P : PrimeSpectrum (X.aux_sym_7565 b) := ⟨p, hp.1⟩
  have h_step_8840 : P ≤ q := hpq
  have h_step_12339 : g ∈ P.asIdeal := hp.2 (Ideal.mem_span_singleton_self g)
  intro c hc
  by_contra hcp
  have hc0 : (c : K) ≠ 0 := aux_ne_zero_lem_578 (q := P) hcp
  have hvc : O.valuation (c : K) < 1 := aux_lt_lem_218 hO hc0 hc
  obtain ⟨j, hj⟩ := hπ.2 g hg0
  have h_step_55375 : O.valuation (c : K) ≤ O.valuation π := (hπ.1.2 c).1 hvc
  have h_step_13317 : O.valuation π ≤ 1 := hπ.1.aux_lem_166.le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, O.valuation (c : K) ^ N ≤ O.valuation (g : K) := by
    rcases Int.eq_nat_or_neg j with ⟨N, rfl | rfl⟩
    · exact ⟨N, by rw [hj, zpow_natCast]; exact pow_le_pow_left₀ zero_le h_step_55375 N⟩
    · refine ⟨0, ?_⟩
      rw [pow_zero, hj, zpow_neg, zpow_natCast]
      have hpos : 0 < O.valuation π ^ N :=
        pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ.1.1)) N
      exact (one_le_inv₀ hpos).2 (pow_le_one₀ zero_le h_step_13317)
  have hg1 : 0 < O.valuation (g : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
  have hw : (c : K) ^ N / g ∈ O :=
    (O.valuation_le_one_iff _).1 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN hg1.le)
  have h1 : (c : K)⁻¹ ∈ X.aux_sym_5398 b P := aux_mem_lem_290 hcp
  have h2 : (c : K) ^ N / g ∈ X.aux_sym_5398 b P := by
    apply aux_subset_lem_173 h_step_8840
    rw [← hO]; exact hw
  have he : (g : K)⁻¹ = (c : K)⁻¹ ^ N * ((c : K) ^ N / g) := by
    rw [inv_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero N hc0), one_div]
  exact aux_lem_20970 (q := P) hg0 h_step_12339 (he ▸ (aux_decl_367 P).mul_mem ((aux_decl_367 P).pow_mem h1 N) h2)

theorem aux_lem_28778 (hD : AuxNs137) (X : AuxNs400 L K) (b : Fin (X.M + 1)) {g h : K}
    (hg : g ∈ X.aux_sym_7565 b) (hh : h ∈ X.aux_sym_7565 b) (hg0 : g ≠ 0) (aux_sym_8602 : h ≠ 0) :
    {O : ValuationSubring K | O ≠ ⊤ ∧ ∃ q : PrimeSpectrum (X.aux_sym_7565 b),
      (O : Set K) = X.aux_sym_5398 b q ∧ (O.valuation g ≠ 1 ∨ O.valuation h ≠ 1)}.Finite := by
  have : IsNoetherianRing (X.aux_sym_7565 b) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  let F : Set (Ideal (X.aux_sym_7565 b)) :=
    (Ideal.span {(⟨g, hg⟩ : X.aux_sym_7565 b)}).minimalPrimes ∪
      (Ideal.span {(⟨h, hh⟩ : X.aux_sym_7565 b)}).minimalPrimes
  have hF : F.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).union
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)
  let f : Ideal (X.aux_sym_7565 b) → Set K :=
    fun I => {y | ∃ s : X.aux_sym_7565 b, s ∉ I ∧ (s : K) * y ∈ X.aux_sym_7565 b}
  refine ((hF.image f).preimage SetLike.coe_injective.injOn).subset ?_
  rintro O ⟨h_step_23611, q, hO, aux_sym_6589⟩
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨h_step_23611, b, q, hO⟩
  refine ⟨q.asIdeal, ?_, hO.symm⟩
  by_cases hgq : (⟨g, hg⟩ : X.aux_sym_7565 b) ∈ q.asIdeal
  · exact Or.inl (ideal_lem_28 hO hπ hg0 hgq)
  by_cases h_step_28411 : (⟨h, hh⟩ : X.aux_sym_7565 b) ∈ q.asIdeal
  · exact Or.inr (ideal_lem_28 hO hπ aux_sym_8602 h_step_28411)
  exact (aux_sym_6589.elim (· (aux_eq_lem_15137 hO hgq)) (· (aux_eq_lem_15137 hO h_step_28411))).elim

end AuxNs5967

theorem AuxNs5967 : auxDef_4365 := by
  intro hD L K _ _ _ X a ha
  choose g h hg hh aux_sym_8602 hgh using fun b => aux_lem_33464 X b a
  have hg0 : ∀ b, g b ≠ 0 := fun b h0 => ha (by rw [hgh b, h0, zero_div])
  refine (Set.finite_iUnion fun b =>
    AuxNs5967.aux_lem_28778 hD X b (hg b) (hh b) (hg0 b) (aux_sym_8602 b)).subset ?_
  rintro O ⟨⟨h_step_23611, b, q, hO⟩, aux_sym_6589⟩
  refine Set.mem_iUnion.2 ⟨b, h_step_23611, q, hO, ?_⟩
  by_contra hc
  push Not at hc
  exact aux_sym_6589 (by rw [hgh b, map_div₀, hc.1, hc.2, div_one])

end aux_sym_5167.AuxNs4562

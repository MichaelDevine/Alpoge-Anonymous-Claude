import Proofs.IntermediateField.IntermediateFieldMvpolyPoly34

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open Polynomial AuxNs

noncomputable section

theorem A.aux_lt_lem_1306 (O : ValuationSubring aux_sym_7787) {a b : O.ValueGroup} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem A.aux_le_lem_4327 (O : ValuationSubring aux_sym_7787) {x : aux_sym_7787} (hx : x ∈ O) : O.valuation x ≤ 1 :=
  (O.valuation_le_one_iff x).2 hx

theorem A.eq_of_prime_lem_76 (O : ValuationSubring aux_sym_7787) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : aux_sym_7787) < 1) {n : ℕ}
    (hn : ¬ p ∣ n) : O.valuation (n : aux_sym_7787) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have h1 : (u : aux_sym_7787) * p + (w : aux_sym_7787) * n = 1 := by exact_mod_cast huw
  refine le_antisymm (A.aux_le_lem_4327 O (natCast_mem O n)) (not_lt.1 fun hlt => ?_)
  have h2 : O.valuation ((u : aux_sym_7787) * p + (w : aux_sym_7787) * n) < 1 := by
    refine O.valuation.map_add_lt ?_ ?_
    · rw [O.valuation.map_mul, mul_comm]; exact A.aux_lt_lem_1306 O h (A.aux_le_lem_4327 O (intCast_mem O u))
    · rw [O.valuation.map_mul, mul_comm]; exact A.aux_lt_lem_1306 O hlt (A.aux_le_lem_4327 O (intCast_mem O w))
  rw [h1, O.valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem A.eq_of_prime_lem_65 (O : ValuationSubring aux_sym_7787) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : aux_sym_7787) < 1) {n : ℕ}
    (hn : n ≠ 0) : ∃ e : ℕ, O.valuation (n : aux_sym_7787) = O.valuation (p : aux_sym_7787) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  exact ⟨e, by rw [Nat.cast_mul, Nat.cast_pow, O.valuation.map_mul, O.valuation.map_pow,
    A.eq_of_prime_lem_76   O hp h hn', mul_one]⟩

theorem A.eq_of_prime_lem_91 (O : ValuationSubring aux_sym_7787) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : aux_sym_7787) < 1) {N : ℤ}
    (hN : N ≠ 0) : ∃ e : ℕ, O.valuation (N : aux_sym_7787) = O.valuation (p : aux_sym_7787) ^ e := by
  obtain ⟨e, he⟩ := A.eq_of_prime_lem_65 O hp h (Int.natAbs_ne_zero.2 hN)
  refine ⟨e, ?_⟩
  rcases Int.natAbs_eq N with h' | h'
  · rw [h', Int.cast_natCast]; exact he
  · rw [h', Int.cast_neg, Int.cast_natCast, O.valuation.map_neg]; exact he

theorem A.aeval_mem_of_poly_lem_6 (O : ValuationSubring aux_sym_7787) {y : aux_sym_7787} (hy : y ∈ O) (Q : ℤ[X]) : aeval y Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => zsmul_mem (pow_mem hy i) _

theorem A.le_of_prime_lem_36 (O : ValuationSubring aux_sym_7787) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : aux_sym_7787) < 1) {y : aux_sym_7787}
    (hy : y ∈ O) (hy0 : y ≠ 0) : ∃ K : ℕ, O.valuation (p : aux_sym_7787) ^ K ≤ O.valuation y := by
  obtain ⟨P, hP0, h_step_33559⟩ : IsAlgebraic ℤ y :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_7787).2 (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero] at hPQ hQ
  rw [X_dvd_iff] at hQ
  have h_step_34435 : aeval y Q = 0 := by
    rw [hPQ, map_mul, map_pow, aeval_X] at h_step_33559
    exact (mul_eq_zero.1 h_step_33559).resolve_left (pow_ne_zero _ hy0)
  have key : ((Q.coeff 0 : ℤ) : aux_sym_7787) = -(y * aeval y Q.divX) := by
    have h3 := congrArg (aeval y) (X_mul_divX_add Q)
    rw [map_add, map_mul, aeval_X, aeval_C, h_step_34435, eq_intCast] at h3
    linear_combination h3
  obtain ⟨e, he⟩ := A.eq_of_prime_lem_91 O hp h hQ
  refine ⟨e, ?_⟩
  rw [← he, key, O.valuation.map_neg, O.valuation.map_mul]
  exact mul_le_of_le_one_right' (A.aux_le_lem_4327 O (A.aeval_mem_of_poly_lem_6 O hy _))

theorem A.mem_of_poly_coeff_lem_18 (O : ValuationSubring aux_sym_7787) {χ : aux_sym_7787[X]} (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ O) {a : aux_sym_7787}
    (ha : χ.eval a = 0) : a ∈ O := by
  by_contra hao
  have h1 : 1 < O.valuation a := not_le.1 fun h' => hao ((O.valuation_le_one_iff a).1 h')
  have hsum := ha
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hsum
  rcases Nat.eq_zero_or_pos χ.natDegree with h0 | h0
  · rw [h0, Finset.sum_range_zero, pow_zero, zero_add] at hsum; exact one_ne_zero hsum
  have hb : O.valuation (∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i) ≤
      O.valuation a ^ (χ.natDegree - 1) := by
    refine O.valuation.map_sum_le fun i hi => ?_
    rw [O.valuation.map_mul, O.valuation.map_pow]
    rw [Finset.mem_range] at hi
    exact (mul_le_of_le_one_left' (A.aux_le_lem_4327 O (hc i))).trans (pow_le_pow_right₀ h1.le (by omega))
  have he : a ^ χ.natDegree = -∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i := by
    linear_combination hsum
  have h2 : O.valuation a ^ (χ.natDegree - 1) * O.valuation a ≤ O.valuation a ^ (χ.natDegree - 1) * 1 := by
    rw [mul_one, ← pow_succ, Nat.sub_add_cancel h0, ← O.valuation.map_pow, he, O.valuation.map_neg]; exact hb
  have aux_sym_8036 : O.valuation a ^ (χ.natDegree - 1) ≠ 0 := pow_ne_zero _ (lt_trans zero_lt_one h1).ne'
  exact absurd (le_of_mul_le_mul_left h2 (zero_lt_iff.2 aux_sym_8036)) (not_le.2 h1)

def A.subfieldDef_3 (O : ValuationSubring aux_sym_7787) (p : ℕ) (E : Subfield aux_sym_7787) : Prop :=
  ∀ x ∈ E, x ≠ 0 → ∃ k : ℤ, O.valuation x = O.valuation (p : aux_sym_7787) ^ k

def A.subringSubfieldDef (O : ValuationSubring aux_sym_7787) (E : Subfield aux_sym_7787) : Subring aux_sym_7787 := E.toSubring ⊓ O.toSubring

theorem A.iff_of_subfield_lem_3 (O : ValuationSubring aux_sym_7787) {E : Subfield aux_sym_7787} {x : aux_sym_7787} : x ∈ A.subringSubfieldDef O E ↔ x ∈ E ∧ x ∈ O :=
  Subring.mem_inf

def A.subfieldEvalDef (O : ValuationSubring aux_sym_7787) (E : Subfield aux_sym_7787) (a : aux_sym_7787) (g : (A.subringSubfieldDef O E)[X]) : aux_sym_7787 :=
  g.eval₂ (A.subringSubfieldDef O E).subtype a

theorem A.mem_of_subfield_lem_6 (O : ValuationSubring aux_sym_7787) {E : Subfield aux_sym_7787} {a : aux_sym_7787} (ha : a ∈ O) (g : (A.subringSubfieldDef O E)[X]) :
    A.subfieldEvalDef O E a g ∈ O := by
  rw [A.subfieldEvalDef, eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((A.iff_of_subfield_lem_3 O).1 (g.coeff i).2).2 (pow_mem ha i)

theorem A.mem_of_subfield_prime_lem (O : ValuationSubring aux_sym_7787) {p : ℕ} (hp : p.Prime) (h_step_40064 : O.valuation (p : aux_sym_7787) < 1)
    {E : Subfield aux_sym_7787} (hE : A.subfieldDef_3 O p E) {x : aux_sym_7787} (hx : x ∈ A.subringSubfieldDef O E) (aux_sym_6589 : O.valuation x < 1) :
    x / p ∈ A.subringSubfieldDef O E := by
  rw [A.iff_of_subfield_lem_3] at hx ⊢
  refine ⟨div_mem hx.1 (natCast_mem E p), ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, zero_div]; exact O.zero_mem
  obtain ⟨k, hk⟩ := hE x hx.1 hx0
  have hp0 : O.valuation (p : aux_sym_7787) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have h_step_49394 : O.valuation (p : aux_sym_7787) ≤ 1 := A.aux_le_lem_4327 O (natCast_mem O p)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at hk
    rcases m with _ | m
    · rw [pow_zero] at hk; rw [hk] at aux_sym_6589; exact absurd aux_sym_6589 (lt_irrefl _)
    · apply (O.valuation_le_one_iff _).1
      rw [map_div₀, hk, pow_succ, mul_div_cancel_right₀ _ hp0]
      exact pow_le_one₀ zero_le' h_step_49394
  · exfalso
    rw [zpow_neg, zpow_natCast] at hk
    have h1 : O.valuation x * O.valuation (p : aux_sym_7787) ^ m = 1 := by rw [hk, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
    exact absurd h1 (ne_of_lt (A.aux_lt_lem_1306 O aux_sym_6589 (pow_le_one₀ zero_le' h_step_49394)))

theorem A.eq_of_subfield_prime_lem (O : ValuationSubring aux_sym_7787) {p : ℕ} (hp : p.Prime) (h_step_40064 : O.valuation (p : aux_sym_7787) < 1)
    {E : Subfield aux_sym_7787} (hE : A.subfieldDef_3 O p E) (g : (A.subringSubfieldDef O E)[X]) (hg : ∀ i, O.valuation (g.coeff i : aux_sym_7787) < 1) :
    ∃ r : (A.subringSubfieldDef O E)[X], g = C (p : A.subringSubfieldDef O E) * r := by
  refine ⟨∑ i ∈ g.support, monomial i ⟨(g.coeff i : aux_sym_7787) / p, A.mem_of_subfield_prime_lem O hp h_step_40064 hE (g.coeff i).2 (hg i)⟩, ?_⟩
  conv_lhs => rw [g.as_sum_support]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul_monomial]
  congr 1
  apply Subtype.ext
  show (g.coeff i : aux_sym_7787) = (p : aux_sym_7787) * ((g.coeff i : aux_sym_7787) / p)
  have hp0 : (p : aux_sym_7787) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  field_simp

theorem A.coeff_lt_of_poly_subfield_lem (O : ValuationSubring aux_sym_7787) {E : Subfield aux_sym_7787} {a : aux_sym_7787} (ha : a ∈ O)
    (μ : (A.subringSubfieldDef O E)[X])
    (aux_sym_2099 : ∀ μ' : (A.subringSubfieldDef O E)[X], μ'.Monic → O.valuation (A.subfieldEvalDef O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (ρ : (A.subringSubfieldDef O E)[X]) (h_step_25798 : ρ.natDegree < μ.natDegree) (h_step_4450 : O.valuation (A.subfieldEvalDef O E a ρ) < 1) :
    ∀ i, O.valuation (ρ.coeff i : aux_sym_7787) < 1 := by
  classical
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  obtain ⟨i₀, hi₀⟩ := aux_sym_8036
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = ρ.support.filter fun i => O.valuation (ρ.coeff i : aux_sym_7787) = 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, t = ρ.support.filter fun i => ¬ O.valuation (ρ.coeff i : aux_sym_7787) = 1 := ⟨_, rfl⟩
  obtain ⟨aux_sym_7269, h_step_34892⟩ : ∃ b : (A.subringSubfieldDef O E)[X], b = ∑ i ∈ s, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  obtain ⟨aux_sym_8430, h_step_7279⟩ : ∃ b : (A.subringSubfieldDef O E)[X], b = ∑ i ∈ t, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  have hsplit : ρ = aux_sym_7269 + aux_sym_8430 := by
    rw [h_step_34892, h_step_7279, hs, ht, Finset.sum_filter_add_sum_filter_not]; exact ρ.as_sum_support
  have h_step_36023 : ∀ n, aux_sym_7269.coeff n = if n ∈ s then ρ.coeff n else 0 := by
    intro n; rw [h_step_34892, finset_sum_coeff]; simp only [coeff_monomial]; exact Finset.sum_ite_eq' s n _
  have h_step_55944 : ∀ i ∈ s, ρ.coeff i ≠ 0 ∧ O.valuation (ρ.coeff i : aux_sym_7787) = 1 := fun i hi => by
    rw [hs, Finset.mem_filter, mem_support_iff] at hi; exact hi
  have h_step_36389 : i₀ ∈ s := by
    have h1 : O.valuation (ρ.coeff i₀ : aux_sym_7787) = 1 :=
      le_antisymm (A.aux_le_lem_4327 O ((A.iff_of_subfield_lem_3 O).1 (ρ.coeff i₀).2).2) hi₀
    rw [hs, Finset.mem_filter, mem_support_iff]
    refine ⟨fun h0 => ?_, h1⟩
    rw [h0] at h1; simp at h1
  have h_step_25259 : aux_sym_7269 ≠ 0 := fun h0 => by
    have h2 := h_step_36023 i₀
    rw [h0, coeff_zero, if_pos h_step_36389] at h2
    exact (h_step_55944 i₀ h_step_36389).1 h2.symm
  have hd : aux_sym_7269.natDegree ∈ s := by
    by_contra hn
    have h2 := h_step_36023 aux_sym_7269.natDegree
    rw [if_neg hn] at h2
    exact (leadingCoeff_ne_zero.2 h_step_25259) h2
  have hlc : aux_sym_7269.leadingCoeff = ρ.coeff aux_sym_7269.natDegree := by rw [leadingCoeff, h_step_36023, if_pos hd]
  obtain ⟨-, h_step_54917⟩ := h_step_55944 _ hd
  have hc0 : (ρ.coeff aux_sym_7269.natDegree : aux_sym_7787) ≠ 0 := fun h0 => by
    rw [h0, O.valuation.map_zero] at h_step_54917; exact zero_ne_one h_step_54917
  have hu : (ρ.coeff aux_sym_7269.natDegree : aux_sym_7787)⁻¹ ∈ A.subringSubfieldDef O E :=
    (A.iff_of_subfield_lem_3 O).2 ⟨inv_mem ((A.iff_of_subfield_lem_3 O).1 (ρ.coeff aux_sym_7269.natDegree).2).1,
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h_step_54917, inv_one])⟩
  have h_step_16576 : (C (⟨_, hu⟩ : A.subringSubfieldDef O E) * aux_sym_7269).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc]; exact Subtype.ext (inv_mul_cancel₀ hc0))
  have h_step_9733 : O.valuation (A.subfieldEvalDef O E a aux_sym_8430) < 1 := by
    rw [h_step_7279, A.subfieldEvalDef, eval₂_finset_sum]
    refine O.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [eval₂_monomial, O.valuation.map_mul]
    have aux_sym_6565 : ¬ O.valuation (ρ.coeff i : aux_sym_7787) = 1 := by rw [ht, Finset.mem_filter] at hi; exact hi.2
    have h1 : O.valuation (ρ.coeff i : aux_sym_7787) < 1 :=
      lt_of_le_of_ne (A.aux_le_lem_4327 O ((A.iff_of_subfield_lem_3 O).1 (ρ.coeff i).2).2) aux_sym_6565
    exact A.aux_lt_lem_1306 O h1 (A.aux_le_lem_4327 O (pow_mem ha i))
  have h_step_4328 : O.valuation (A.subfieldEvalDef O E a aux_sym_7269) < 1 := by
    have he : A.subfieldEvalDef O E a aux_sym_7269 = A.subfieldEvalDef O E a ρ - A.subfieldEvalDef O E a aux_sym_8430 := by
      rw [eq_sub_iff_add_eq, A.subfieldEvalDef, A.subfieldEvalDef, A.subfieldEvalDef, ← eval₂_add, ← hsplit]
    rw [he]; exact lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt h_step_4450 h_step_9733)
  have hv' : O.valuation (A.subfieldEvalDef O E a (C (⟨_, hu⟩ : A.subringSubfieldDef O E) * aux_sym_7269)) < 1 := by
    rw [A.subfieldEvalDef, eval₂_mul, eval₂_C, O.valuation.map_mul, mul_comm]
    exact A.aux_lt_lem_1306 O h_step_4328 (A.aux_le_lem_4327 O ((A.iff_of_subfield_lem_3 O).1 hu).2)
  have aux_sym_8921 : (C (⟨_, hu⟩ : A.subringSubfieldDef O E) * aux_sym_7269).natDegree < μ.natDegree := by
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt ?_ h_step_25798)
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [h_step_36023]; split_ifs
    · exact coeff_eq_zero_of_natDegree_lt hN
    · rfl
  exact absurd (aux_sym_2099 _ h_step_16576 hv') (not_le.2 aux_sym_8921)

theorem A.eq_of_poly_subfield_lem (O : ValuationSubring aux_sym_7787) {p : ℕ} (hp : p.Prime) (h_step_40064 : O.valuation (p : aux_sym_7787) < 1)
    {E : Subfield aux_sym_7787} (hE : A.subfieldDef_3 O p E) {a : aux_sym_7787} (ha : a ∈ O) (μ : (A.subringSubfieldDef O E)[X]) (hμ : μ.Monic)
    (h_step_35181 : O.valuation (A.subfieldEvalDef O E a μ) < 1)
    (aux_sym_2099 : ∀ μ' : (A.subringSubfieldDef O E)[X], μ'.Monic → O.valuation (A.subfieldEvalDef O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (g : (A.subringSubfieldDef O E)[X]) (hg : O.valuation (A.subfieldEvalDef O E a g) < 1) :
    ∃ q r : (A.subringSubfieldDef O E)[X], g = μ * q + C (p : A.subringSubfieldDef O E) * r := by
  have hμ1 : μ ≠ 1 := by
    rintro rfl
    rw [A.subfieldEvalDef, eval₂_one, O.valuation.map_one] at h_step_35181; exact lt_irrefl _ h_step_35181
  have hrv : O.valuation (A.subfieldEvalDef O E a (g %ₘ μ)) < 1 := by
    have he : A.subfieldEvalDef O E a (g %ₘ μ) = A.subfieldEvalDef O E a g - A.subfieldEvalDef O E a μ * A.subfieldEvalDef O E a (g /ₘ μ) := by
      rw [eq_sub_iff_add_eq, A.subfieldEvalDef, A.subfieldEvalDef, A.subfieldEvalDef, A.subfieldEvalDef, ← eval₂_mul, ← eval₂_add, modByMonic_add_div g μ]
    rw [he]
    refine lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt hg ?_)
    rw [O.valuation.map_mul]; exact A.aux_lt_lem_1306 O h_step_35181 (A.aux_le_lem_4327 O (A.mem_of_subfield_lem_6 O ha _))
  obtain ⟨r, hr⟩ := A.eq_of_subfield_prime_lem O hp h_step_40064 hE (g %ₘ μ)
    (A.coeff_lt_of_poly_subfield_lem O ha μ aux_sym_2099 (g %ₘ μ) (natDegree_modByMonic_lt g hμ hμ1) hrv)
  exact ⟨g /ₘ μ, r, by rw [← hr, add_comm]; exact (modByMonic_add_div g μ).symm⟩

theorem A.eq_of_poly_subfield_lem_2 (O : ValuationSubring aux_sym_7787) {p : ℕ} (hp : p.Prime) (h_step_40064 : O.valuation (p : aux_sym_7787) < 1)
    {E : Subfield aux_sym_7787} (hE : A.subfieldDef_3 O p E) {a : aux_sym_7787} (ha : a ∈ O) (χ : (A.subringSubfieldDef O E)[X]) (hχ : χ.Monic)
    (h_step_48452 : A.subfieldEvalDef O E a χ = 0) (hχ' : O.valuation (A.subfieldEvalDef O E a (derivative χ)) = 1)
    (g : (A.subringSubfieldDef O E)[X]) (hg : A.subfieldEvalDef O E a g ≠ 0) :
    ∃ k : ℕ, O.valuation (A.subfieldEvalDef O E a g) = O.valuation (p : aux_sym_7787) ^ k := by
  classical
  have hex : ∃ n, ∃ μ : (A.subringSubfieldDef O E)[X], μ.Monic ∧ O.valuation (A.subfieldEvalDef O E a μ) < 1 ∧ μ.natDegree = n :=
    ⟨_, χ, hχ, by rw [h_step_48452, O.valuation.map_zero]; exact zero_lt_one, rfl⟩
  obtain ⟨μ, hμm, h_step_35181, h_step_29192⟩ := Nat.find_spec hex
  have aux_sym_2099 : ∀ μ' : (A.subringSubfieldDef O E)[X], μ'.Monic → O.valuation (A.subfieldEvalDef O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree :=
    fun μ' h1 h2 => h_step_29192 ▸ Nat.find_min' hex ⟨μ', h1, h2, rfl⟩
  have aux_sym_2075 := A.eq_of_poly_subfield_lem O hp h_step_40064 hE ha μ hμm h_step_35181 aux_sym_2099
  obtain ⟨h, r₂, hχs⟩ := aux_sym_2075 χ (by rw [h_step_48452, O.valuation.map_zero]; exact zero_lt_one)
  have aux_sym_398 : ∀ f₁ f₂ : (A.subringSubfieldDef O E)[X], A.subfieldEvalDef O E a (f₁ * f₂) = A.subfieldEvalDef O E a f₁ * A.subfieldEvalDef O E a f₂ :=
    fun _ _ => by unfold A.subfieldEvalDef; simp only [eval₂_mul]
  have h_step_15935 : ∀ f₁ f₂ : (A.subringSubfieldDef O E)[X], A.subfieldEvalDef O E a (f₁ + f₂) = A.subfieldEvalDef O E a f₁ + A.subfieldEvalDef O E a f₂ :=
    fun _ _ => by unfold A.subfieldEvalDef; simp only [eval₂_add]
  have aux_sym_2136 : ∀ f₁ f₂ : (A.subringSubfieldDef O E)[X], A.subfieldEvalDef O E a (f₁ - f₂) = A.subfieldEvalDef O E a f₁ - A.subfieldEvalDef O E a f₂ :=
    fun _ _ => by unfold A.subfieldEvalDef; simp only [eval₂_sub]
  have aux_sym_7728 : A.subfieldEvalDef O E a (C (p : A.subringSubfieldDef O E)) = p := by rw [A.subfieldEvalDef, eval₂_C, map_natCast]
  have hp0 : O.valuation (p : aux_sym_7787) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hh : O.valuation (A.subfieldEvalDef O E a h) = 1 := by
    refine le_antisymm (A.aux_le_lem_4327 O (A.mem_of_subfield_lem_6 O ha h)) (not_lt.1 fun hlt => ?_)
    have hd : derivative χ = derivative μ * h + μ * derivative h + C (p : A.subringSubfieldDef O E) * derivative r₂ := by
      conv_lhs => rw [hχs]
      rw [derivative_add, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [hd, h_step_15935, h_step_15935, aux_sym_398, aux_sym_398, aux_sym_398, aux_sym_7728] at hχ'
    have h1 : O.valuation (A.subfieldEvalDef O E a (derivative μ) * A.subfieldEvalDef O E a h) < 1 := by
      rw [O.valuation.map_mul, mul_comm]; exact A.aux_lt_lem_1306 O hlt (A.aux_le_lem_4327 O (A.mem_of_subfield_lem_6 O ha _))
    have h2 : O.valuation (A.subfieldEvalDef O E a μ * A.subfieldEvalDef O E a (derivative h)) < 1 := by
      rw [O.valuation.map_mul]; exact A.aux_lt_lem_1306 O h_step_35181 (A.aux_le_lem_4327 O (A.mem_of_subfield_lem_6 O ha _))
    have h3 : O.valuation ((p : aux_sym_7787) * A.subfieldEvalDef O E a (derivative r₂)) < 1 := by
      rw [O.valuation.map_mul]; exact A.aux_lt_lem_1306 O h_step_40064 (A.aux_le_lem_4327 O (A.mem_of_subfield_lem_6 O ha _))
    have h4 := O.valuation.map_add_lt (O.valuation.map_add_lt h1 h2) h3
    rw [hχ'] at h4; exact lt_irrefl _ h4
  have key : ∀ K : ℕ, ∀ g : (A.subringSubfieldDef O E)[X], A.subfieldEvalDef O E a g ≠ 0 →
      O.valuation (p : aux_sym_7787) ^ K ≤ O.valuation (A.subfieldEvalDef O E a g) →
      ∃ k : ℕ, O.valuation (A.subfieldEvalDef O E a g) = O.valuation (p : aux_sym_7787) ^ k := by
    intro K
    induction K with
    | zero =>
      intro g _ hK
      refine ⟨0, ?_⟩
      rw [pow_zero] at hK ⊢
      exact le_antisymm (A.aux_le_lem_4327 O (A.mem_of_subfield_lem_6 O ha g)) hK
    | succ K ih =>
      intro g hg0 hK
      by_cases h1 : O.valuation (A.subfieldEvalDef O E a g) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have hlt : O.valuation (A.subfieldEvalDef O E a g) < 1 := lt_of_le_of_ne (A.aux_le_lem_4327 O (A.mem_of_subfield_lem_6 O ha g)) h1
      obtain ⟨q, r₁, hgs⟩ := aux_sym_2075 g hlt
      have H1 : A.subfieldEvalDef O E a g = A.subfieldEvalDef O E a μ * A.subfieldEvalDef O E a q + (p : aux_sym_7787) * A.subfieldEvalDef O E a r₁ := by
        conv_lhs => rw [hgs]
        rw [h_step_15935, aux_sym_398, aux_sym_398, aux_sym_7728]
      have H2 : (0 : aux_sym_7787) = A.subfieldEvalDef O E a μ * A.subfieldEvalDef O E a h + (p : aux_sym_7787) * A.subfieldEvalDef O E a r₂ := by
        rw [← h_step_48452]; conv_lhs => rw [hχs]
        rw [h_step_15935, aux_sym_398, aux_sym_398, aux_sym_7728]
      have H : A.subfieldEvalDef O E a g * A.subfieldEvalDef O E a h = (p : aux_sym_7787) * A.subfieldEvalDef O E a (r₁ * h - r₂ * q) := by
        rw [aux_sym_2136, aux_sym_398, aux_sym_398]; linear_combination A.subfieldEvalDef O E a h * H1 - A.subfieldEvalDef O E a q * H2
      have aux_sym_6589 : O.valuation (A.subfieldEvalDef O E a g) =
          O.valuation (p : aux_sym_7787) * O.valuation (A.subfieldEvalDef O E a (r₁ * h - r₂ * q)) := by
        have h5 := congrArg O.valuation H
        rwa [O.valuation.map_mul, O.valuation.map_mul, hh, mul_one] at h5
      have hr0 : A.subfieldEvalDef O E a (r₁ * h - r₂ * q) ≠ 0 := by
        intro h0; rw [h0, O.valuation.map_zero, mul_zero] at aux_sym_6589; exact hg0 (O.valuation.zero_iff.1 aux_sym_6589)
      have hK' : O.valuation (p : aux_sym_7787) ^ K ≤ O.valuation (A.subfieldEvalDef O E a (r₁ * h - r₂ * q)) := by
        rw [aux_sym_6589, pow_succ'] at hK; exact le_of_mul_le_mul_left hK (zero_lt_iff.2 hp0)
      obtain ⟨k, hk⟩ := ih _ hr0 hK'
      exact ⟨k + 1, by rw [aux_sym_6589, hk, pow_succ']⟩
  obtain ⟨K, hK⟩ := A.le_of_prime_lem_36 O hp h_step_40064 (A.mem_of_subfield_lem_6 O ha g) hg
  exact key K g hg hK

theorem A.le_of_subfield_prime_lem (O : ValuationSubring aux_sym_7787) {p : ℕ} (hp : p.Prime) {E : Subfield aux_sym_7787} (hE : A.subfieldDef_3 O p E)
    {x : aux_sym_7787} (hx : x ∈ E) : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → (p : aux_sym_7787) ^ j * x ∈ O := by
  have h_step_49394 : O.valuation (p : aux_sym_7787) ≤ 1 := A.aux_le_lem_4327 O (natCast_mem O p)
  have h_step_9840 : ∀ j : ℕ, (p : aux_sym_7787) ^ j ∈ O := fun j => pow_mem (natCast_mem O p) j
  have hp0 : O.valuation (p : aux_sym_7787) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  by_cases hx0 : x = 0
  · exact ⟨0, fun j _ => by rw [hx0, mul_zero]; exact O.zero_mem⟩
  obtain ⟨k, hk⟩ := hE x hx hx0
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨0, fun j _ => mul_mem (h_step_9840 j) ((O.valuation_le_one_iff x).1 ?_)⟩
    rw [hk, zpow_natCast]; exact pow_le_one₀ zero_le' h_step_49394
  · refine ⟨n, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have he : (p : aux_sym_7787) ^ (n + i) * x = (p : aux_sym_7787) ^ i * ((p : aux_sym_7787) ^ n * x) := by ring
    rw [he]
    refine mul_mem (h_step_9840 i) ((O.valuation_le_one_iff _).1 (le_of_eq ?_))
    rw [O.valuation.map_mul, O.valuation.map_pow, hk, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hp0)]

theorem poly_subfield_eq_zero_of_prime_lem (O : ValuationSubring aux_sym_7787) (p : ℕ) (hp : p.Prime) (h : O.valuation (p : aux_sym_7787) < 1) :
    ∃ E : Subfield aux_sym_7787, (∀ a ∈ E, O.valuation a < 1 → O.valuation a ≤ O.valuation (p : aux_sym_7787)) ∧
      ∀ (χ : Polynomial aux_sym_7787) (a : aux_sym_7787), χ.Monic → (∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) → χ.eval a = 0 →
        O.valuation (χ.derivative.eval a) = 1 → a ∈ E := by
  classical
  have hpQ : (p : aux_sym_7787) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hp0 : O.valuation (p : aux_sym_7787) ≠ 0 := O.valuation.ne_zero_iff.2 hpQ
  have hchain : ∀ c ⊆ {E : Subfield aux_sym_7787 | A.subfieldDef_3 O p E}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {E : Subfield aux_sym_7787 | A.subfieldDef_3 O p E}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro x hx hx0
    obtain ⟨z, hz, hxz⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
    exact (hc hz : A.subfieldDef_3 O p z) x hxz hx0
  have hbase : (⊥ : IntermediateField ℚ aux_sym_7787).toSubfield ∈ {E : Subfield aux_sym_7787 | A.subfieldDef_3 O p E} := by
    intro x hx hx0
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    have hq : q ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
    obtain ⟨e₁, he₁⟩ := A.eq_of_prime_lem_91 O hp h (Rat.num_ne_zero.2 hq)
    obtain ⟨e₂, he₂⟩ := A.eq_of_prime_lem_65 O hp h q.den_nz
    refine ⟨(e₁ : ℤ) - e₂, ?_⟩
    rw [eq_ratCast, Rat.cast_def, map_div₀, he₁, he₂, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  obtain ⟨E, -, h_step_7437⟩ := zorn_le_nonempty₀ _ hchain _ hbase
  have hE : A.subfieldDef_3 O p E := h_step_7437.1
  refine ⟨E, fun x hx aux_sym_6589 => ?_, fun χ a hm hc hr hd => ?_⟩
  · by_cases hx0 : x = 0
    · rw [hx0, O.valuation.map_zero]; exact zero_le'
    have h_step_30374 : x ∈ O := (O.valuation_le_one_iff x).1 aux_sym_6589.le
    have h1 := A.mem_of_subfield_prime_lem O hp h hE ((A.iff_of_subfield_lem_3 O).2 ⟨hx, h_step_30374⟩) aux_sym_6589
    have h2 : O.valuation (x / p) ≤ 1 := A.aux_le_lem_4327 O ((A.iff_of_subfield_lem_3 O).1 h1).2
    have h3 : x = x / p * p := (div_mul_cancel₀ x hpQ).symm
    rw [h3, O.valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  · have h_step_15612 : a ∈ O := A.mem_of_poly_coeff_lem_18 O hm (fun i => (hc i).2) hr
    have hsub : (χ.coeffs : Set aux_sym_7787) ⊆ A.subringSubfieldDef O E := fun c hc' => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc'
      exact (A.iff_of_subfield_lem_3 O).2 (hc n)
    have aux_sym_5060 : (χ.toSubring (A.subringSubfieldDef O E) hsub).map (A.subringSubfieldDef O E).subtype = χ := map_toSubring _ _ _
    have h_step_50931 : (χ.toSubring (A.subringSubfieldDef O E) hsub).Monic := (monic_toSubring _ _ _).2 hm
    have aux_sym_398 : ∀ f : (A.subringSubfieldDef O E)[X], A.subfieldEvalDef O E a f = (f.map (A.subringSubfieldDef O E).subtype).eval a :=
      fun f => (eval_map _ _).symm
    have h_step_48452 : A.subfieldEvalDef O E a (χ.toSubring (A.subringSubfieldDef O E) hsub) = 0 := by rw [aux_sym_398, aux_sym_5060]; exact hr
    have h_step_21211 : O.valuation (A.subfieldEvalDef O E a (derivative (χ.toSubring (A.subringSubfieldDef O E) hsub))) = 1 := by
      rw [aux_sym_398, ← derivative_map, aux_sym_5060]; exact hd
    have hT : ∀ y ∈ Subring.closure (insert a (E : Set aux_sym_7787)),
        ∃ g : (A.subringSubfieldDef O E)[X], ∃ m : ℕ, (p : aux_sym_7787) ^ m * y = A.subfieldEvalDef O E a g := by
      intro y hy
      induction hy using Subring.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨X, 0, by simp [A.subfieldEvalDef]⟩
        · obtain ⟨m, hm'⟩ := A.le_of_subfield_prime_lem O hp hE hx
          have hmem : (p : aux_sym_7787) ^ m * x ∈ A.subringSubfieldDef O E :=
            (A.iff_of_subfield_lem_3 O).2 ⟨mul_mem (pow_mem (natCast_mem E p) m) hx, hm' m le_rfl⟩
          exact ⟨C ⟨_, hmem⟩, m, by simp [A.subfieldEvalDef]⟩
      | zero => exact ⟨0, 0, by simp [A.subfieldEvalDef]⟩
      | one => exact ⟨1, 0, by simp [A.subfieldEvalDef]⟩
      | add x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨C ((p : A.subringSubfieldDef O E) ^ m₂) * g₁ + C ((p : A.subringSubfieldDef O E) ^ m₁) * g₂, m₁ + m₂, ?_⟩
        simp only [A.subfieldEvalDef, eval₂_add, eval₂_mul, eval₂_pow, eval₂_natCast, eval₂_C, map_pow, map_natCast] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
      | neg x _ hx =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        refine ⟨-g₁, m₁, ?_⟩
        simp only [A.subfieldEvalDef, eval₂_neg] at h₁ ⊢
        rw [← h₁]; ring
      | mul x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨g₁ * g₂, m₁ + m₂, ?_⟩
        simp only [A.subfieldEvalDef, eval₂_mul] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
    have aux_sym_1515 : ∀ w ∈ Subring.closure (insert a (E : Set aux_sym_7787)), w ≠ 0 →
        ∃ k : ℤ, O.valuation w = O.valuation (p : aux_sym_7787) ^ k := by
      intro w hw hw0
      obtain ⟨g, m, hg⟩ := hT w hw
      have hg0 : A.subfieldEvalDef O E a g ≠ 0 := by rw [← hg]; exact mul_ne_zero (pow_ne_zero _ hpQ) hw0
      obtain ⟨k, hk⟩ := A.eq_of_poly_subfield_lem_2 O hp h hE h_step_15612 _ h_step_50931 h_step_48452 h_step_21211 g hg0
      refine ⟨(k : ℤ) - m, ?_⟩
      have h5 := congrArg O.valuation hg
      rw [O.valuation.map_mul, O.valuation.map_pow, hk] at h5
      rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, ← h5, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
    have h_step_41594 : A.subfieldDef_3 O p (Subfield.closure (insert a (E : Set aux_sym_7787))) := by
      intro x hx hx0
      obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
      have h_step_18726 : z ≠ 0 := by rintro rfl; exact hx0 (div_zero y)
      have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (zero_div z)
      obtain ⟨k₁, hk₁⟩ := aux_sym_1515 y hy hy0
      obtain ⟨k₂, hk₂⟩ := aux_sym_1515 z hz h_step_18726
      exact ⟨k₁ - k₂, by rw [map_div₀, hk₁, hk₂, zpow_sub₀ hp0]⟩
    have hle : E ≤ Subfield.closure (insert a (E : Set aux_sym_7787)) :=
      fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem a hx)
    exact h_step_7437.2 h_step_41594 hle (Subfield.subset_closure (Set.mem_insert a _))

end
end aux_sym_10583

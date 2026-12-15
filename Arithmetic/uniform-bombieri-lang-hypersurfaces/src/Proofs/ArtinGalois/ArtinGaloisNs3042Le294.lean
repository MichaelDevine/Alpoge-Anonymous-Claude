import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open Polynomial PolynomialRingsNs

noncomputable section

theorem A.val_le_lem_294 (O : ValuationSubring ArtinGaloisStruct462) {a b : O.ValueGroup} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem A.prime_val_le_lem_4 (O : ValuationSubring ArtinGaloisStruct462) {x : ArtinGaloisStruct462} (hx : x ∈ O) : O.valuation x ≤ 1 :=
  (O.valuation_le_one_iff x).2 hx

theorem A.val_eq_of_prime_lem_26 (O : ValuationSubring ArtinGaloisStruct462) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : ArtinGaloisStruct462) < 1) {n : ℕ}
    (hn : ¬ p ∣ n) : O.valuation (n : ArtinGaloisStruct462) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have h1 : (u : ArtinGaloisStruct462) * p + (w : ArtinGaloisStruct462) * n = 1 := by exact_mod_cast huw
  refine le_antisymm (A.prime_val_le_lem_4 O (natCast_mem O n)) (not_lt.1 fun hlt => ?_)
  have h2 : O.valuation ((u : ArtinGaloisStruct462) * p + (w : ArtinGaloisStruct462) * n) < 1 := by
    refine O.valuation.map_add_lt ?_ ?_
    · rw [O.valuation.map_mul, mul_comm]; exact A.val_le_lem_294 O h (A.prime_val_le_lem_4 O (intCast_mem O u))
    · rw [O.valuation.map_mul, mul_comm]; exact A.val_le_lem_294 O hlt (A.prime_val_le_lem_4 O (intCast_mem O w))
  rw [h1, O.valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem A.val_eq_of_prime_lem_16 (O : ValuationSubring ArtinGaloisStruct462) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : ArtinGaloisStruct462) < 1) {n : ℕ}
    (hn : n ≠ 0) : ∃ e : ℕ, O.valuation (n : ArtinGaloisStruct462) = O.valuation (p : ArtinGaloisStruct462) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  exact ⟨e, by rw [Nat.cast_mul, Nat.cast_pow, O.valuation.map_mul, O.valuation.map_pow,
    A.val_eq_of_prime_lem_26   O hp h hn', mul_one]⟩

theorem A.val_eq_of_prime_lem_28 (O : ValuationSubring ArtinGaloisStruct462) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : ArtinGaloisStruct462) < 1) {N : ℤ}
    (hN : N ≠ 0) : ∃ e : ℕ, O.valuation (N : ArtinGaloisStruct462) = O.valuation (p : ArtinGaloisStruct462) ^ e := by
  obtain ⟨e, he⟩ := A.val_eq_of_prime_lem_16 O hp h (Int.natAbs_ne_zero.2 hN)
  refine ⟨e, ?_⟩
  rcases Int.natAbs_eq N with h' | h'
  · rw [h', Int.cast_natCast]; exact he
  · rw [h', Int.cast_neg, Int.cast_natCast, O.valuation.map_neg]; exact he

theorem A.prime_val_exists_lem (O : ValuationSubring ArtinGaloisStruct462) {y : ArtinGaloisStruct462} (hy : y ∈ O) (Q : ℤ[X]) : aeval y Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => zsmul_mem (pow_mem hy i) _

theorem A.val_le_of_prime_lem_4 (O : ValuationSubring ArtinGaloisStruct462) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : ArtinGaloisStruct462) < 1) {y : ArtinGaloisStruct462}
    (hy : y ∈ O) (hy0 : y ≠ 0) : ∃ K : ℕ, O.valuation (p : ArtinGaloisStruct462) ^ K ≤ O.valuation y := by
  obtain ⟨P, hP0, h_step_hyp_38010⟩ : IsAlgebraic ℤ y :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ArtinGaloisStruct462).2 (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero] at hPQ hQ
  rw [X_dvd_iff] at hQ
  have h_step_hyp_38968 : aeval y Q = 0 := by
    rw [hPQ, map_mul, map_pow, aeval_X] at h_step_hyp_38010
    exact (mul_eq_zero.1 h_step_hyp_38010).resolve_left (pow_ne_zero _ hy0)
  have key : ((Q.coeff 0 : ℤ) : ArtinGaloisStruct462) = -(y * aeval y Q.divX) := by
    have h3 := congrArg (aeval y) (X_mul_divX_add Q)
    rw [map_add, map_mul, aeval_X, aeval_C, h_step_hyp_38968, eq_intCast] at h3
    linear_combination h3
  obtain ⟨e, he⟩ := A.val_eq_of_prime_lem_28 O hp h hQ
  refine ⟨e, ?_⟩
  rw [← he, key, O.valuation.map_neg, O.valuation.map_mul]
  exact mul_le_of_le_one_right' (A.prime_val_le_lem_4 O (A.prime_val_exists_lem O hy _))

theorem A.artin_galois_mem_of_coeff_lem_18 (O : ValuationSubring ArtinGaloisStruct462) {χ : ArtinGaloisStruct462[X]} (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ O) {a : ArtinGaloisStruct462}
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
    exact (mul_le_of_le_one_left' (A.prime_val_le_lem_4 O (hc i))).trans (pow_le_pow_right₀ h1.le (by omega))
  have he : a ^ χ.natDegree = -∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i := by
    linear_combination hsum
  have h2 : O.valuation a ^ (χ.natDegree - 1) * O.valuation a ≤ O.valuation a ^ (χ.natDegree - 1) * 1 := by
    rw [mul_one, ← pow_succ, Nat.sub_add_cancel h0, ← O.valuation.map_pow, he, O.valuation.map_neg]; exact hb
  have coeff_ne_zero_of_val_lem : O.valuation a ^ (χ.natDegree - 1) ≠ 0 := pow_ne_zero _ (lt_trans zero_lt_one h1).ne'
  exact absurd (le_of_mul_le_mul_left h2 (zero_lt_iff.2 coeff_ne_zero_of_val_lem)) (not_le.2 h1)

def A.IsValExistsPred20 (O : ValuationSubring ArtinGaloisStruct462) (p : ℕ) (E : Subfield ArtinGaloisStruct462) : Prop :=
  ∀ x ∈ E, x ≠ 0 → ∃ k : ℤ, O.valuation x = O.valuation (p : ArtinGaloisStruct462) ^ k

def A.IsArtinGaloisIffPred18 (O : ValuationSubring ArtinGaloisStruct462) (E : Subfield ArtinGaloisStruct462) : Subring ArtinGaloisStruct462 := E.toSubring ⊓ O.toSubring

theorem A.artin_galois_iff_lem_770 (O : ValuationSubring ArtinGaloisStruct462) {E : Subfield ArtinGaloisStruct462} {x : ArtinGaloisStruct462} : x ∈ A.IsArtinGaloisIffPred18 O E ↔ x ∈ E ∧ x ∈ O :=
  Subring.mem_inf

def A.artinGaloisDef_336 (O : ValuationSubring ArtinGaloisStruct462) (E : Subfield ArtinGaloisStruct462) (a : ArtinGaloisStruct462) (g : (A.IsArtinGaloisIffPred18 O E)[X]) : ArtinGaloisStruct462 :=
  g.eval₂ (A.IsArtinGaloisIffPred18 O E).subtype a

theorem A.artin_galois_mem_lem_1364 (O : ValuationSubring ArtinGaloisStruct462) {E : Subfield ArtinGaloisStruct462} {a : ArtinGaloisStruct462} (ha : a ∈ O) (g : (A.IsArtinGaloisIffPred18 O E)[X]) :
    A.artinGaloisDef_336 O E a g ∈ O := by
  rw [A.artinGaloisDef_336, eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((A.artin_galois_iff_lem_770 O).1 (g.coeff i).2).2 (pow_mem ha i)

theorem A.artin_galois_mem_of_prime_val_lem (O : ValuationSubring ArtinGaloisStruct462) {p : ℕ} (hp : p.Prime) (h_step_hyp_45388 : O.valuation (p : ArtinGaloisStruct462) < 1)
    {E : Subfield ArtinGaloisStruct462} (hE : A.IsValExistsPred20 O p E) {x : ArtinGaloisStruct462} (hx : x ∈ A.IsArtinGaloisIffPred18 O E) (core_arithmetic_eq_lem_15176 : O.valuation x < 1) :
    x / p ∈ A.IsArtinGaloisIffPred18 O E := by
  rw [A.artin_galois_iff_lem_770] at hx ⊢
  refine ⟨div_mem hx.1 (natCast_mem E p), ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, zero_div]; exact O.zero_mem
  obtain ⟨k, hk⟩ := hE x hx.1 hx0
  have hp0 : O.valuation (p : ArtinGaloisStruct462) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have h_step_hyp_55770 : O.valuation (p : ArtinGaloisStruct462) ≤ 1 := A.prime_val_le_lem_4 O (natCast_mem O p)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at hk
    rcases m with _ | m
    · rw [pow_zero] at hk; rw [hk] at core_arithmetic_eq_lem_15176; exact absurd core_arithmetic_eq_lem_15176 (lt_irrefl _)
    · apply (O.valuation_le_one_iff _).1
      rw [map_div₀, hk, pow_succ, mul_div_cancel_right₀ _ hp0]
      exact pow_le_one₀ zero_le' h_step_hyp_55770
  · exfalso
    rw [zpow_neg, zpow_natCast] at hk
    have h1 : O.valuation x * O.valuation (p : ArtinGaloisStruct462) ^ m = 1 := by rw [hk, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
    exact absurd h1 (ne_of_lt (A.val_le_lem_294 O core_arithmetic_eq_lem_15176 (pow_le_one₀ zero_le' h_step_hyp_55770)))

theorem A.artin_galois_eq_of_prime_coeff_lem (O : ValuationSubring ArtinGaloisStruct462) {p : ℕ} (hp : p.Prime) (h_step_hyp_45388 : O.valuation (p : ArtinGaloisStruct462) < 1)
    {E : Subfield ArtinGaloisStruct462} (hE : A.IsValExistsPred20 O p E) (g : (A.IsArtinGaloisIffPred18 O E)[X]) (hg : ∀ i, O.valuation (g.coeff i : ArtinGaloisStruct462) < 1) :
    ∃ r : (A.IsArtinGaloisIffPred18 O E)[X], g = C (p : A.IsArtinGaloisIffPred18 O E) * r := by
  refine ⟨∑ i ∈ g.support, monomial i ⟨(g.coeff i : ArtinGaloisStruct462) / p, A.artin_galois_mem_of_prime_val_lem O hp h_step_hyp_45388 hE (g.coeff i).2 (hg i)⟩, ?_⟩
  conv_lhs => rw [g.as_sum_support]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul_monomial]
  congr 1
  apply Subtype.ext
  show (g.coeff i : ArtinGaloisStruct462) = (p : ArtinGaloisStruct462) * ((g.coeff i : ArtinGaloisStruct462) / p)
  have hp0 : (p : ArtinGaloisStruct462) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  field_simp

theorem A.coeff_val_lt_of_nat_deg_lem (O : ValuationSubring ArtinGaloisStruct462) {E : Subfield ArtinGaloisStruct462} {a : ArtinGaloisStruct462} (ha : a ∈ O)
    (μ : (A.IsArtinGaloisIffPred18 O E)[X])
    (artin_galois_exists_of_submodule_matrix_lem : ∀ μ' : (A.IsArtinGaloisIffPred18 O E)[X], μ'.Monic → O.valuation (A.artinGaloisDef_336 O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (ρ : (A.IsArtinGaloisIffPred18 O E)[X]) (h_step_hyp_29196 : ρ.natDegree < μ.natDegree) (h_eq_hyp_736 : O.valuation (A.artinGaloisDef_336 O E a ρ) < 1) :
    ∀ i, O.valuation (ρ.coeff i : ArtinGaloisStruct462) < 1 := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  obtain ⟨i₀, hi₀⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = ρ.support.filter fun i => O.valuation (ρ.coeff i : ArtinGaloisStruct462) = 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, t = ρ.support.filter fun i => ¬ O.valuation (ρ.coeff i : ArtinGaloisStruct462) = 1 := ⟨_, rfl⟩
  obtain ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, h_eq_hyp_6070⟩ : ∃ b : (A.IsArtinGaloisIffPred18 O E)[X], b = ∑ i ∈ s, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  obtain ⟨ExpStruct28, h_step_hyp_8292⟩ : ∃ b : (A.IsArtinGaloisIffPred18 O E)[X], b = ∑ i ∈ t, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  have hsplit : ρ = matrix_linear_mem_of_mvpoly_poly_lem_134 + ExpStruct28 := by
    rw [h_eq_hyp_6070, h_step_hyp_8292, hs, ht, Finset.sum_filter_add_sum_filter_not]; exact ρ.as_sum_support
  have h_step_hyp_40776 : ∀ n, matrix_linear_mem_of_mvpoly_poly_lem_134.coeff n = if n ∈ s then ρ.coeff n else 0 := by
    intro n; rw [h_eq_hyp_6070, finset_sum_coeff]; simp only [coeff_monomial]; exact Finset.sum_ite_eq' s n _
  have h_coeff_val_ne_zero_hyp : ∀ i ∈ s, ρ.coeff i ≠ 0 ∧ O.valuation (ρ.coeff i : ArtinGaloisStruct462) = 1 := fun i hi => by
    rw [hs, Finset.mem_filter, mem_support_iff] at hi; exact hi
  have h_mem_hyp_2810 : i₀ ∈ s := by
    have h1 : O.valuation (ρ.coeff i₀ : ArtinGaloisStruct462) = 1 :=
      le_antisymm (A.prime_val_le_lem_4 O ((A.artin_galois_iff_lem_770 O).1 (ρ.coeff i₀).2).2) hi₀
    rw [hs, Finset.mem_filter, mem_support_iff]
    refine ⟨fun h0 => ?_, h1⟩
    rw [h0] at h1; simp at h1
  have h_ne_zero_hyp_906 : matrix_linear_mem_of_mvpoly_poly_lem_134 ≠ 0 := fun h0 => by
    have h2 := h_step_hyp_40776 i₀
    rw [h0, coeff_zero, if_pos h_mem_hyp_2810] at h2
    exact (h_coeff_val_ne_zero_hyp i₀ h_mem_hyp_2810).1 h2.symm
  have hd : matrix_linear_mem_of_mvpoly_poly_lem_134.natDegree ∈ s := by
    by_contra hn
    have h2 := h_step_hyp_40776 matrix_linear_mem_of_mvpoly_poly_lem_134.natDegree
    rw [if_neg hn] at h2
    exact (leadingCoeff_ne_zero.2 h_ne_zero_hyp_906) h2
  have hlc : matrix_linear_mem_of_mvpoly_poly_lem_134.leadingCoeff = ρ.coeff matrix_linear_mem_of_mvpoly_poly_lem_134.natDegree := by rw [leadingCoeff, h_step_hyp_40776, if_pos hd]
  obtain ⟨-, h_step_hyp_62036⟩ := h_coeff_val_ne_zero_hyp _ hd
  have hc0 : (ρ.coeff matrix_linear_mem_of_mvpoly_poly_lem_134.natDegree : ArtinGaloisStruct462) ≠ 0 := fun h0 => by
    rw [h0, O.valuation.map_zero] at h_step_hyp_62036; exact zero_ne_one h_step_hyp_62036
  have hu : (ρ.coeff matrix_linear_mem_of_mvpoly_poly_lem_134.natDegree : ArtinGaloisStruct462)⁻¹ ∈ A.IsArtinGaloisIffPred18 O E :=
    (A.artin_galois_iff_lem_770 O).2 ⟨inv_mem ((A.artin_galois_iff_lem_770 O).1 (ρ.coeff matrix_linear_mem_of_mvpoly_poly_lem_134.natDegree).2).1,
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h_step_hyp_62036, inv_one])⟩
  have h_step_hyp_18768 : (C (⟨_, hu⟩ : A.IsArtinGaloisIffPred18 O E) * matrix_linear_mem_of_mvpoly_poly_lem_134).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc]; exact Subtype.ext (inv_mul_cancel₀ hc0))
  have h_val_hyp_58 : O.valuation (A.artinGaloisDef_336 O E a ExpStruct28) < 1 := by
    rw [h_step_hyp_8292, A.artinGaloisDef_336, eval₂_finset_sum]
    refine O.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [eval₂_monomial, O.valuation.map_mul]
    have core_arithmetic_le_of_exp_norm_lem : ¬ O.valuation (ρ.coeff i : ArtinGaloisStruct462) = 1 := by rw [ht, Finset.mem_filter] at hi; exact hi.2
    have h1 : O.valuation (ρ.coeff i : ArtinGaloisStruct462) < 1 :=
      lt_of_le_of_ne (A.prime_val_le_lem_4 O ((A.artin_galois_iff_lem_770 O).1 (ρ.coeff i).2).2) core_arithmetic_le_of_exp_norm_lem
    exact A.val_le_lem_294 O h1 (A.prime_val_le_lem_4 O (pow_mem ha i))
  have h_val_hyp_24 : O.valuation (A.artinGaloisDef_336 O E a matrix_linear_mem_of_mvpoly_poly_lem_134) < 1 := by
    have he : A.artinGaloisDef_336 O E a matrix_linear_mem_of_mvpoly_poly_lem_134 = A.artinGaloisDef_336 O E a ρ - A.artinGaloisDef_336 O E a ExpStruct28 := by
      rw [eq_sub_iff_add_eq, A.artinGaloisDef_336, A.artinGaloisDef_336, A.artinGaloisDef_336, ← eval₂_add, ← hsplit]
    rw [he]; exact lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt h_eq_hyp_736 h_val_hyp_58)
  have hv' : O.valuation (A.artinGaloisDef_336 O E a (C (⟨_, hu⟩ : A.IsArtinGaloisIffPred18 O E) * matrix_linear_mem_of_mvpoly_poly_lem_134)) < 1 := by
    rw [A.artinGaloisDef_336, eval₂_mul, eval₂_C, O.valuation.map_mul, mul_comm]
    exact A.val_le_lem_294 O h_val_hyp_24 (A.prime_val_le_lem_4 O ((A.artin_galois_iff_lem_770 O).1 hu).2)
  have IsPolyCoeffNatDegLePred6 : (C (⟨_, hu⟩ : A.IsArtinGaloisIffPred18 O E) * matrix_linear_mem_of_mvpoly_poly_lem_134).natDegree < μ.natDegree := by
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt ?_ h_step_hyp_29196)
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [h_step_hyp_40776]; split_ifs
    · exact coeff_eq_zero_of_natDegree_lt hN
    · rfl
  exact absurd (artin_galois_exists_of_submodule_matrix_lem _ h_step_hyp_18768 hv') (not_le.2 IsPolyCoeffNatDegLePred6)

theorem A.artin_galois_eq_of_prime_nat_deg_lem (O : ValuationSubring ArtinGaloisStruct462) {p : ℕ} (hp : p.Prime) (h_step_hyp_45388 : O.valuation (p : ArtinGaloisStruct462) < 1)
    {E : Subfield ArtinGaloisStruct462} (hE : A.IsValExistsPred20 O p E) {a : ArtinGaloisStruct462} (ha : a ∈ O) (μ : (A.IsArtinGaloisIffPred18 O E)[X]) (hμ : μ.Monic)
    (h_val_hyp_204 : O.valuation (A.artinGaloisDef_336 O E a μ) < 1)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ μ' : (A.IsArtinGaloisIffPred18 O E)[X], μ'.Monic → O.valuation (A.artinGaloisDef_336 O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (g : (A.IsArtinGaloisIffPred18 O E)[X]) (hg : O.valuation (A.artinGaloisDef_336 O E a g) < 1) :
    ∃ q r : (A.IsArtinGaloisIffPred18 O E)[X], g = μ * q + C (p : A.IsArtinGaloisIffPred18 O E) * r := by
  have hμ1 : μ ≠ 1 := by
    rintro rfl
    rw [A.artinGaloisDef_336, eval₂_one, O.valuation.map_one] at h_val_hyp_204; exact lt_irrefl _ h_val_hyp_204
  have hrv : O.valuation (A.artinGaloisDef_336 O E a (g %ₘ μ)) < 1 := by
    have he : A.artinGaloisDef_336 O E a (g %ₘ μ) = A.artinGaloisDef_336 O E a g - A.artinGaloisDef_336 O E a μ * A.artinGaloisDef_336 O E a (g /ₘ μ) := by
      rw [eq_sub_iff_add_eq, A.artinGaloisDef_336, A.artinGaloisDef_336, A.artinGaloisDef_336, A.artinGaloisDef_336, ← eval₂_mul, ← eval₂_add, modByMonic_add_div g μ]
    rw [he]
    refine lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt hg ?_)
    rw [O.valuation.map_mul]; exact A.val_le_lem_294 O h_val_hyp_204 (A.prime_val_le_lem_4 O (A.artin_galois_mem_lem_1364 O ha _))
  obtain ⟨r, hr⟩ := A.artin_galois_eq_of_prime_coeff_lem O hp h_step_hyp_45388 hE (g %ₘ μ)
    (A.coeff_val_lt_of_nat_deg_lem O ha μ artin_galois_exists_of_submodule_matrix_lem (g %ₘ μ) (natDegree_modByMonic_lt g hμ hμ1) hrv)
  exact ⟨g /ₘ μ, r, by rw [← hr, add_comm]; exact (modByMonic_add_div g μ).symm⟩

theorem A.val_eq_of_deriv_prime_lem (O : ValuationSubring ArtinGaloisStruct462) {p : ℕ} (hp : p.Prime) (h_step_hyp_45388 : O.valuation (p : ArtinGaloisStruct462) < 1)
    {E : Subfield ArtinGaloisStruct462} (hE : A.IsValExistsPred20 O p E) {a : ArtinGaloisStruct462} (ha : a ∈ O) (χ : (A.IsArtinGaloisIffPred18 O E)[X]) (hχ : χ.Monic)
    (h_step_hyp_54714 : A.artinGaloisDef_336 O E a χ = 0) (hχ' : O.valuation (A.artinGaloisDef_336 O E a (derivative χ)) = 1)
    (g : (A.IsArtinGaloisIffPred18 O E)[X]) (hg : A.artinGaloisDef_336 O E a g ≠ 0) :
    ∃ k : ℕ, O.valuation (A.artinGaloisDef_336 O E a g) = O.valuation (p : ArtinGaloisStruct462) ^ k := by
  classical
  have hex : ∃ n, ∃ μ : (A.IsArtinGaloisIffPred18 O E)[X], μ.Monic ∧ O.valuation (A.artinGaloisDef_336 O E a μ) < 1 ∧ μ.natDegree = n :=
    ⟨_, χ, hχ, by rw [h_step_hyp_54714, O.valuation.map_zero]; exact zero_lt_one, rfl⟩
  obtain ⟨μ, hμm, h_val_hyp_204, h_finrank_hyp_26⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ μ' : (A.IsArtinGaloisIffPred18 O E)[X], μ'.Monic → O.valuation (A.artinGaloisDef_336 O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree :=
    fun μ' h1 h2 => h_finrank_hyp_26 ▸ Nat.find_min' hex ⟨μ', h1, h2, rfl⟩
  have log_height_le_lem_26 := A.artin_galois_eq_of_prime_nat_deg_lem O hp h_step_hyp_45388 hE ha μ hμm h_val_hyp_204 artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨h, r₂, hχs⟩ := log_height_le_lem_26 χ (by rw [h_step_hyp_54714, O.valuation.map_zero]; exact zero_lt_one)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ f₁ f₂ : (A.IsArtinGaloisIffPred18 O E)[X], A.artinGaloisDef_336 O E a (f₁ * f₂) = A.artinGaloisDef_336 O E a f₁ * A.artinGaloisDef_336 O E a f₂ :=
    fun _ _ => by unfold A.artinGaloisDef_336; simp only [eval₂_mul]
  have h_dvd_hyp_70 : ∀ f₁ f₂ : (A.IsArtinGaloisIffPred18 O E)[X], A.artinGaloisDef_336 O E a (f₁ + f₂) = A.artinGaloisDef_336 O E a f₁ + A.artinGaloisDef_336 O E a f₂ :=
    fun _ _ => by unfold A.artinGaloisDef_336; simp only [eval₂_add]
  have core_arithmetic_eq_lem_4516 : ∀ f₁ f₂ : (A.IsArtinGaloisIffPred18 O E)[X], A.artinGaloisDef_336 O E a (f₁ - f₂) = A.artinGaloisDef_336 O E a f₁ - A.artinGaloisDef_336 O E a f₂ :=
    fun _ _ => by unfold A.artinGaloisDef_336; simp only [eval₂_sub]
  have artin_galois_eq_lem_7246 : A.artinGaloisDef_336 O E a (C (p : A.IsArtinGaloisIffPred18 O E)) = p := by rw [A.artinGaloisDef_336, eval₂_C, map_natCast]
  have hp0 : O.valuation (p : ArtinGaloisStruct462) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hh : O.valuation (A.artinGaloisDef_336 O E a h) = 1 := by
    refine le_antisymm (A.prime_val_le_lem_4 O (A.artin_galois_mem_lem_1364 O ha h)) (not_lt.1 fun hlt => ?_)
    have hd : derivative χ = derivative μ * h + μ * derivative h + C (p : A.IsArtinGaloisIffPred18 O E) * derivative r₂ := by
      conv_lhs => rw [hχs]
      rw [derivative_add, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [hd, h_dvd_hyp_70, h_dvd_hyp_70, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, artin_galois_eq_lem_7246] at hχ'
    have h1 : O.valuation (A.artinGaloisDef_336 O E a (derivative μ) * A.artinGaloisDef_336 O E a h) < 1 := by
      rw [O.valuation.map_mul, mul_comm]; exact A.val_le_lem_294 O hlt (A.prime_val_le_lem_4 O (A.artin_galois_mem_lem_1364 O ha _))
    have h2 : O.valuation (A.artinGaloisDef_336 O E a μ * A.artinGaloisDef_336 O E a (derivative h)) < 1 := by
      rw [O.valuation.map_mul]; exact A.val_le_lem_294 O h_val_hyp_204 (A.prime_val_le_lem_4 O (A.artin_galois_mem_lem_1364 O ha _))
    have h3 : O.valuation ((p : ArtinGaloisStruct462) * A.artinGaloisDef_336 O E a (derivative r₂)) < 1 := by
      rw [O.valuation.map_mul]; exact A.val_le_lem_294 O h_step_hyp_45388 (A.prime_val_le_lem_4 O (A.artin_galois_mem_lem_1364 O ha _))
    have h4 := O.valuation.map_add_lt (O.valuation.map_add_lt h1 h2) h3
    rw [hχ'] at h4; exact lt_irrefl _ h4
  have key : ∀ K : ℕ, ∀ g : (A.IsArtinGaloisIffPred18 O E)[X], A.artinGaloisDef_336 O E a g ≠ 0 →
      O.valuation (p : ArtinGaloisStruct462) ^ K ≤ O.valuation (A.artinGaloisDef_336 O E a g) →
      ∃ k : ℕ, O.valuation (A.artinGaloisDef_336 O E a g) = O.valuation (p : ArtinGaloisStruct462) ^ k := by
    intro K
    induction K with
    | zero =>
      intro g _ hK
      refine ⟨0, ?_⟩
      rw [pow_zero] at hK ⊢
      exact le_antisymm (A.prime_val_le_lem_4 O (A.artin_galois_mem_lem_1364 O ha g)) hK
    | succ K ih =>
      intro g hg0 hK
      by_cases h1 : O.valuation (A.artinGaloisDef_336 O E a g) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have hlt : O.valuation (A.artinGaloisDef_336 O E a g) < 1 := lt_of_le_of_ne (A.prime_val_le_lem_4 O (A.artin_galois_mem_lem_1364 O ha g)) h1
      obtain ⟨q, r₁, hgs⟩ := log_height_le_lem_26 g hlt
      have H1 : A.artinGaloisDef_336 O E a g = A.artinGaloisDef_336 O E a μ * A.artinGaloisDef_336 O E a q + (p : ArtinGaloisStruct462) * A.artinGaloisDef_336 O E a r₁ := by
        conv_lhs => rw [hgs]
        rw [h_dvd_hyp_70, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, artin_galois_eq_lem_7246]
      have H2 : (0 : ArtinGaloisStruct462) = A.artinGaloisDef_336 O E a μ * A.artinGaloisDef_336 O E a h + (p : ArtinGaloisStruct462) * A.artinGaloisDef_336 O E a r₂ := by
        rw [← h_step_hyp_54714]; conv_lhs => rw [hχs]
        rw [h_dvd_hyp_70, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, artin_galois_eq_lem_7246]
      have H : A.artinGaloisDef_336 O E a g * A.artinGaloisDef_336 O E a h = (p : ArtinGaloisStruct462) * A.artinGaloisDef_336 O E a (r₁ * h - r₂ * q) := by
        rw [core_arithmetic_eq_lem_4516, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12]; linear_combination A.artinGaloisDef_336 O E a h * H1 - A.artinGaloisDef_336 O E a q * H2
      have core_arithmetic_eq_lem_15176 : O.valuation (A.artinGaloisDef_336 O E a g) =
          O.valuation (p : ArtinGaloisStruct462) * O.valuation (A.artinGaloisDef_336 O E a (r₁ * h - r₂ * q)) := by
        have h5 := congrArg O.valuation H
        rwa [O.valuation.map_mul, O.valuation.map_mul, hh, mul_one] at h5
      have hr0 : A.artinGaloisDef_336 O E a (r₁ * h - r₂ * q) ≠ 0 := by
        intro h0; rw [h0, O.valuation.map_zero, mul_zero] at core_arithmetic_eq_lem_15176; exact hg0 (O.valuation.zero_iff.1 core_arithmetic_eq_lem_15176)
      have hK' : O.valuation (p : ArtinGaloisStruct462) ^ K ≤ O.valuation (A.artinGaloisDef_336 O E a (r₁ * h - r₂ * q)) := by
        rw [core_arithmetic_eq_lem_15176, pow_succ'] at hK; exact le_of_mul_le_mul_left hK (zero_lt_iff.2 hp0)
      obtain ⟨k, hk⟩ := ih _ hr0 hK'
      exact ⟨k + 1, by rw [core_arithmetic_eq_lem_15176, hk, pow_succ']⟩
  obtain ⟨K, hK⟩ := A.val_le_of_prime_lem_4 O hp h_step_hyp_45388 (A.artin_galois_mem_lem_1364 O ha g) hg
  exact key K g hg hK

theorem A.artin_galois_le_of_prime_lem_2 (O : ValuationSubring ArtinGaloisStruct462) {p : ℕ} (hp : p.Prime) {E : Subfield ArtinGaloisStruct462} (hE : A.IsValExistsPred20 O p E)
    {x : ArtinGaloisStruct462} (hx : x ∈ E) : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → (p : ArtinGaloisStruct462) ^ j * x ∈ O := by
  have h_step_hyp_55770 : O.valuation (p : ArtinGaloisStruct462) ≤ 1 := A.prime_val_le_lem_4 O (natCast_mem O p)
  have h_step_hyp_11210 : ∀ j : ℕ, (p : ArtinGaloisStruct462) ^ j ∈ O := fun j => pow_mem (natCast_mem O p) j
  have hp0 : O.valuation (p : ArtinGaloisStruct462) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  by_cases hx0 : x = 0
  · exact ⟨0, fun j _ => by rw [hx0, mul_zero]; exact O.zero_mem⟩
  obtain ⟨k, hk⟩ := hE x hx hx0
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨0, fun j _ => mul_mem (h_step_hyp_11210 j) ((O.valuation_le_one_iff x).1 ?_)⟩
    rw [hk, zpow_natCast]; exact pow_le_one₀ zero_le' h_step_hyp_55770
  · refine ⟨n, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have he : (p : ArtinGaloisStruct462) ^ (n + i) * x = (p : ArtinGaloisStruct462) ^ i * ((p : ArtinGaloisStruct462) ^ n * x) := by ring
    rw [he]
    refine mul_mem (h_step_hyp_11210 i) ((O.valuation_le_one_iff _).1 (le_of_eq ?_))
    rw [O.valuation.map_mul, O.valuation.map_pow, hk, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hp0)]

theorem poly_deriv_eq_zero_of_prime_val_lem (O : ValuationSubring ArtinGaloisStruct462) (p : ℕ) (hp : p.Prime) (h : O.valuation (p : ArtinGaloisStruct462) < 1) :
    ∃ E : Subfield ArtinGaloisStruct462, (∀ a ∈ E, O.valuation a < 1 → O.valuation a ≤ O.valuation (p : ArtinGaloisStruct462)) ∧
      ∀ (χ : Polynomial ArtinGaloisStruct462) (a : ArtinGaloisStruct462), χ.Monic → (∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) → χ.eval a = 0 →
        O.valuation (χ.derivative.eval a) = 1 → a ∈ E := by
  classical
  have hpQ : (p : ArtinGaloisStruct462) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hp0 : O.valuation (p : ArtinGaloisStruct462) ≠ 0 := O.valuation.ne_zero_iff.2 hpQ
  have hchain : ∀ c ⊆ {E : Subfield ArtinGaloisStruct462 | A.IsValExistsPred20 O p E}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {E : Subfield ArtinGaloisStruct462 | A.IsValExistsPred20 O p E}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro x hx hx0
    obtain ⟨z, hz, hxz⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
    exact (hc hz : A.IsValExistsPred20 O p z) x hxz hx0
  have hbase : (⊥ : IntermediateField ℚ ArtinGaloisStruct462).toSubfield ∈ {E : Subfield ArtinGaloisStruct462 | A.IsValExistsPred20 O p E} := by
    intro x hx hx0
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    have hq : q ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
    obtain ⟨e₁, he₁⟩ := A.val_eq_of_prime_lem_28 O hp h (Rat.num_ne_zero.2 hq)
    obtain ⟨e₂, he₂⟩ := A.val_eq_of_prime_lem_16 O hp h q.den_nz
    refine ⟨(e₁ : ℤ) - e₂, ?_⟩
    rw [eq_ratCast, Rat.cast_def, map_div₀, he₁, he₂, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  obtain ⟨E, -, h_le_hyp_2016⟩ := zorn_le_nonempty₀ _ hchain _ hbase
  have hE : A.IsValExistsPred20 O p E := h_le_hyp_2016.1
  refine ⟨E, fun x hx core_arithmetic_eq_lem_15176 => ?_, fun χ a hm hc hr hd => ?_⟩
  · by_cases hx0 : x = 0
    · rw [hx0, O.valuation.map_zero]; exact zero_le'
    have h_eq_hyp_5250 : x ∈ O := (O.valuation_le_one_iff x).1 core_arithmetic_eq_lem_15176.le
    have h1 := A.artin_galois_mem_of_prime_val_lem O hp h hE ((A.artin_galois_iff_lem_770 O).2 ⟨hx, h_eq_hyp_5250⟩) core_arithmetic_eq_lem_15176
    have h2 : O.valuation (x / p) ≤ 1 := A.prime_val_le_lem_4 O ((A.artin_galois_iff_lem_770 O).1 h1).2
    have h3 : x = x / p * p := (div_mul_cancel₀ x hpQ).symm
    rw [h3, O.valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  · have h_mem_hyp_1278 : a ∈ O := A.artin_galois_mem_of_coeff_lem_18 O hm (fun i => (hc i).2) hr
    have hsub : (χ.coeffs : Set ArtinGaloisStruct462) ⊆ A.IsArtinGaloisIffPred18 O E := fun c hc' => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc'
      exact (A.artin_galois_iff_lem_770 O).2 (hc n)
    have mvpoly_poly_coeff_eq_lem_106 : (χ.toSubring (A.IsArtinGaloisIffPred18 O E) hsub).map (A.IsArtinGaloisIffPred18 O E).subtype = χ := map_toSubring _ _ _
    have h_step_hyp_57550 : (χ.toSubring (A.IsArtinGaloisIffPred18 O E) hsub).Monic := (monic_toSubring _ _ _).2 hm
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ f : (A.IsArtinGaloisIffPred18 O E)[X], A.artinGaloisDef_336 O E a f = (f.map (A.IsArtinGaloisIffPred18 O E).subtype).eval a :=
      fun f => (eval_map _ _).symm
    have h_step_hyp_54714 : A.artinGaloisDef_336 O E a (χ.toSubring (A.IsArtinGaloisIffPred18 O E) hsub) = 0 := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, mvpoly_poly_coeff_eq_lem_106]; exact hr
    have h_step_hyp_23934 : O.valuation (A.artinGaloisDef_336 O E a (derivative (χ.toSubring (A.IsArtinGaloisIffPred18 O E) hsub))) = 1 := by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← derivative_map, mvpoly_poly_coeff_eq_lem_106]; exact hd
    have hT : ∀ y ∈ Subring.closure (insert a (E : Set ArtinGaloisStruct462)),
        ∃ g : (A.IsArtinGaloisIffPred18 O E)[X], ∃ m : ℕ, (p : ArtinGaloisStruct462) ^ m * y = A.artinGaloisDef_336 O E a g := by
      intro y hy
      induction hy using Subring.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨X, 0, by simp [A.artinGaloisDef_336]⟩
        · obtain ⟨m, hm'⟩ := A.artin_galois_le_of_prime_lem_2 O hp hE hx
          have hmem : (p : ArtinGaloisStruct462) ^ m * x ∈ A.IsArtinGaloisIffPred18 O E :=
            (A.artin_galois_iff_lem_770 O).2 ⟨mul_mem (pow_mem (natCast_mem E p) m) hx, hm' m le_rfl⟩
          exact ⟨C ⟨_, hmem⟩, m, by simp [A.artinGaloisDef_336]⟩
      | zero => exact ⟨0, 0, by simp [A.artinGaloisDef_336]⟩
      | one => exact ⟨1, 0, by simp [A.artinGaloisDef_336]⟩
      | add x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨C ((p : A.IsArtinGaloisIffPred18 O E) ^ m₂) * g₁ + C ((p : A.IsArtinGaloisIffPred18 O E) ^ m₁) * g₂, m₁ + m₂, ?_⟩
        simp only [A.artinGaloisDef_336, eval₂_add, eval₂_mul, eval₂_pow, eval₂_natCast, eval₂_C, map_pow, map_natCast] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
      | neg x _ hx =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        refine ⟨-g₁, m₁, ?_⟩
        simp only [A.artinGaloisDef_336, eval₂_neg] at h₁ ⊢
        rw [← h₁]; ring
      | mul x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨g₁ * g₂, m₁ + m₂, ?_⟩
        simp only [A.artinGaloisDef_336, eval₂_mul] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
    have zmodDef_48 : ∀ w ∈ Subring.closure (insert a (E : Set ArtinGaloisStruct462)), w ≠ 0 →
        ∃ k : ℤ, O.valuation w = O.valuation (p : ArtinGaloisStruct462) ^ k := by
      intro w hw hw0
      obtain ⟨g, m, hg⟩ := hT w hw
      have hg0 : A.artinGaloisDef_336 O E a g ≠ 0 := by rw [← hg]; exact mul_ne_zero (pow_ne_zero _ hpQ) hw0
      obtain ⟨k, hk⟩ := A.val_eq_of_deriv_prime_lem O hp h hE h_mem_hyp_1278 _ h_step_hyp_57550 h_step_hyp_54714 h_step_hyp_23934 g hg0
      refine ⟨(k : ℤ) - m, ?_⟩
      have h5 := congrArg O.valuation hg
      rw [O.valuation.map_mul, O.valuation.map_pow, hk] at h5
      rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, ← h5, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
    have h_step_hyp_47076 : A.IsValExistsPred20 O p (Subfield.closure (insert a (E : Set ArtinGaloisStruct462))) := by
      intro x hx hx0
      obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
      have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; exact hx0 (div_zero y)
      have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (zero_div z)
      obtain ⟨k₁, hk₁⟩ := zmodDef_48 y hy hy0
      obtain ⟨k₂, hk₂⟩ := zmodDef_48 z hz h_step_hyp_21172
      exact ⟨k₁ - k₂, by rw [map_div₀, hk₁, hk₂, zpow_sub₀ hp0]⟩
    have hle : E ≤ Subfield.closure (insert a (E : Set ArtinGaloisStruct462)) :=
      fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem a hx)
    exact h_le_hyp_2016.2 h_step_hyp_47076 hle (Subfield.subset_closure (Set.mem_insert a _))

end
end ArtinGaloisNs3042

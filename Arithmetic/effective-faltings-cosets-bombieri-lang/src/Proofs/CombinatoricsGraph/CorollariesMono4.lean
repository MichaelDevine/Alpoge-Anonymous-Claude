module
public import Proofs.CoreArithmetic.CorollariesCardProdLe
public import Proofs.CombinatoricsGraph.CorollariesCardLeProd
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphLePart8
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace Corollaries

open AbcStatement Polynomial

def monoDef_4 (c : ℕ) : ℕ := max (2 ^ 100) (2 ^ 55 * c ^ 2 + 1)

theorem mono_eq_lem_74 : Monotone monoDef_4 := fun _ _ hab =>
  max_le_max le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 2)) 1)

theorem combinatorics_graph_le_lem_2696 : Primrec monoDef_4 :=
  (Primrec.nat_max.comp (Primrec.const (2 ^ 100))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (2 ^ 55)) (Primrec.nat_mul.comp Primrec.id Primrec.id))
      (Primrec.const 1))).of_eq fun c => by simp [monoDef_4, sq]

private lemma combinatorics_graph_le_lem_970 : naturalRadical 1 ≤ 1 := by
  simp [naturalRadical]

private lemma combinatorics_graph_le_lem_392 (x y : ℕ) : naturalRadical (x * y) ≤ naturalRadical x * naturalRadical y := by
  have hpos : ∀ m : ℕ, 0 < naturalRadical m := fun m =>
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h0 : naturalRadical 0 = 1 := by simp [naturalRadical]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero_mul, h0, one_mul]
    exact hpos y
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [mul_zero, h0, mul_one]
    exact hpos x
  have hu := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := fun p => p)
  have hi : 0 < ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos
  unfold naturalRadical
  rw [Nat.primeFactors_mul hx.ne' hy.ne', ← hu]
  exact Nat.le_mul_of_pos_right _ hi

theorem combinatorics_graph_lt_lem_506 {K : ℕ → ℕ → ℕ → ℕ} (hK : IsCoprimeSeparableCoeffNeZeroPred2 K) {n d k y l : ℕ}
    (h : IsCoprimeLePred12 n d k y l) (hk : monoDef_4 (K 30 (600 ^ 30) 1) ≤ k) :
    coreArithmeticDef_436 n d k * coreArithmeticDef_436 n d k < k ^ 3 := by
  set C := K 30 (600 ^ 30) 1 with hC
  have ⟨hn, hd, hnd, _, _⟩ := h
  have h_le_hyp_4358 : 2 ^ 100 ≤ k := le_of_max_le_left hk
  have h_sum_hyp_130 : 2 ^ 55 * C ^ 2 + 1 ≤ k := le_of_max_le_right hk
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans (Nat.one_le_two_pow) h_le_hyp_4358
  by_contra hlt
  rw [not_lt] at hlt
  set H := coreArithmeticDef_436 n d k with h_step_hyp_47006
  have h_log_height_le_hyp_20 : ∀ i < k, n + i * d ≤ H := fun i hi => by
    simp only [h_step_hyp_47006, coreArithmeticDef_436]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) n
  have h_le_hyp_1824 : k ≤ H := by
    have : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right _ hd
    simp only [h_step_hyp_47006, coreArithmeticDef_436]
    omega
  set a := k - k / 2 with ha
  have hak : a + k / 2 = k := by omega
  set r : ℕ → ℕ := fun i => IsProdLtPred10 k (n + i * d) with hr
  have h_finrank_lt_hyp_28 : ∀ i, 0 < r i := fun i =>
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i ∈ Finset.Ico a k, r i ≤ (k / 2) ^ (k / 2) * 4 ^ k := by
    have := prod_le_of_coprime_lem_2 k a (k / 2) hnd
    rwa [hak] at this
  have hcard : (Finset.Ico a k).card = k / 2 := by
    rw [Nat.card_Ico]
    omega
  have h_step_hyp_58940 := card_le_of_prod_lem h_le_hyp_4358 (Finset.Ico a k) r hcard (fun i _ => h_finrank_lt_hyp_28 i) mvpoly_poly_tot_deg_le_lem_206
  set G := (Finset.Ico a k).filter (fun i => r i ^ 5 ≤ k ^ 6) with hG
  obtain ⟨j, hj, h_step_hyp_18140⟩ := tensor_liouville_eq_lem_190 (G := G) (a := a) (b := k) (W := 600) (N := 30)
    (by norm_num) (Finset.filter_subset _ _) (by
      have : (k - a) / 600 = k / 1200 := by
        rw [show k - a = k / 2 by omega, Nat.div_div_eq_div_mul]
      rw [this]
      simpa using h_step_hyp_58940)
  obtain ⟨T, h_ideal_mem_hyp_60, hTcard⟩ := Finset.exists_subset_card_eq h_step_hyp_18140
  have hT : ∀ i ∈ T, i < k ∧ r i ^ 5 ≤ k ^ 6 ∧ j ≤ i ∧ i < j + 600 := by
    intro i hi
    have := h_ideal_mem_hyp_60 hi
    simp only [hG, Finset.mem_filter, Finset.mem_Ico] at this
    exact ⟨this.1.1.2, this.1.2, this.2⟩
  set s := T.image (fun i => i - j) with hs
  have hinj : Set.InjOn (fun i => i - j) T := by
    intro x hx z hz hxz
    have := (hT x hx).2.2.1
    have := (hT z hz).2.2.1
    simp only at hxz
    omega
  have hscard : s.card = 30 := by
    rw [hs, Finset.card_image_of_injOn hinj, hTcard]
  have h_step_hyp_13802 : s ⊆ Finset.range 600 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    have := hT i hi
    rw [Finset.mem_range]
    omega
  set a' := n + j * d with ha'
  have h_lt_hyp_176 : 0 < a' := by omega
  have hcop : a'.Coprime d := (Nat.coprime_add_mul_right_left n d j).2 hnd
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := card_prod_le_of_coprime_lem hK 600 1 h_step_hyp_13802 h_lt_hyp_176 hcop
  have h_prod_mem_hyp_20 : ∏ t ∈ s, (a' + t * d) = ∏ i ∈ T, (n + i * d) := by
    rw [hs, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := (hT i hi).2.2.1
    rw [ha', add_assoc, ← add_mul, Nat.add_sub_cancel' this]
  set R := naturalRadical (∏ i ∈ T, (n + i * d)) with hR
  have h_integral_hyp_2 : ∀ i ∈ T, naturalRadical (n + i * d) ^ 10 ≤ k ^ 6 * H ^ 5 := by
    intro i hi
    obtain ⟨hik, hri, -, -⟩ := hT i hi
    have hsq := core_arithmetic_le_of_prime_lem_48 (K := k) (m := n + i * d) (by omega)
      (fun p hp hkp hpd => core_arithmetic_dvd_of_prime_lem_18 h hp hkp hik hpd)
    calc naturalRadical (n + i * d) ^ 10 = (naturalRadical (n + i * d) ^ 2) ^ 5 := by ring
      _ ≤ (r i * H) ^ 5 := Nat.pow_le_pow_left (hsq.trans (Nat.mul_le_mul_left _ (h_log_height_le_hyp_20 i hik))) 5
      _ = r i ^ 5 * H ^ 5 := by ring
      _ ≤ k ^ 6 * H ^ 5 := Nat.mul_le_mul_right _ hri
  have hP : (∏ i ∈ T, naturalRadical (n + i * d)) ^ 10 ≤ (k ^ 6 * H ^ 5) ^ 30 := by
    rw [← Finset.prod_pow, ← hTcard, ← Finset.prod_const]
    exact Finset.prod_le_prod h_integral_hyp_2
  have hR1 : R ≤ ∏ i ∈ T, naturalRadical (n + i * d) :=
    Finset.le_prod_of_submultiplicative naturalRadical combinatorics_graph_le_lem_970 combinatorics_graph_le_lem_392 T _
  have h_le_hyp_10814 : k ^ 180 ≤ H ^ 120 :=
    calc k ^ 180 = (k ^ 3) ^ 60 := by ring
      _ ≤ (H * H) ^ 60 := Nat.pow_le_pow_left hlt 60
      _ = H ^ 120 := by ring
  have mvpoly_poly_ideal_exists_lem_42 : R ^ 10 ≤ (H ^ 27) ^ 10 :=
    calc R ^ 10 ≤ (∏ i ∈ T, naturalRadical (n + i * d)) ^ 10 := Nat.pow_le_pow_left hR1 10
      _ ≤ (k ^ 6 * H ^ 5) ^ 30 := hP
      _ = k ^ 180 * H ^ 150 := by ring
      _ ≤ H ^ 120 * H ^ 150 := Nat.mul_le_mul_right _ h_le_hyp_10814
      _ = (H ^ 27) ^ 10 := by ring
  have h_step_hyp_3308 : R ≤ H ^ 27 := le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) mvpoly_poly_ideal_exists_lem_42
  have matrix_linear_eq_lem_5150 : ((30 : ℕ) : ℝ) - 2 - 1 / (((1 : ℕ) : ℝ) + 1) = (55 / 2 : ℝ) := by norm_num
  rw [hscard, matrix_linear_eq_lem_5150, h_prod_mem_hyp_20, ← hC] at polynomial_rings_le_of_mvpoly_poly_lem_152
  set M := max (a' : ℝ) (d : ℝ) with hM
  have prop_fld_1538 : (0 : ℝ) ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hsq : (M ^ (55 / 2 : ℝ)) ^ 2 = M ^ 55 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul prop_fld_1538]
    norm_num
  have h_step_hyp_38272 : (R : ℝ) ≤ (H : ℝ) ^ 27 := by exact_mod_cast h_step_hyp_3308
  have h1 : M ^ 55 ≤ (C : ℝ) ^ 2 * (H : ℝ) ^ 54 := by
    have hlhs : 0 ≤ M ^ (55 / 2 : ℝ) := Real.rpow_nonneg prop_fld_1538 _
    have := pow_le_pow_left₀ hlhs (polynomial_rings_le_of_mvpoly_poly_lem_152.trans (mul_le_mul_of_nonneg_left h_step_hyp_38272 (Nat.cast_nonneg _))) 2
    calc M ^ 55 = (M ^ (55 / 2 : ℝ)) ^ 2 := hsq.symm
      _ ≤ ((C : ℝ) * (H : ℝ) ^ 27) ^ 2 := this
      _ = (C : ℝ) ^ 2 * (H : ℝ) ^ 54 := by ring
  have h_step_hyp_34306 : H ≤ 2 * a' := by
    have := Nat.mul_le_mul_right d (show k - 1 ≤ 2 * j by omega)
    simp only [h_step_hyp_47006, coreArithmeticDef_436, ha']
    nlinarith
  have h_le_hyp_12306 : (H : ℝ) ≤ 2 * M := by
    have : (H : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast h_step_hyp_34306
    linarith [le_max_left (a' : ℝ) (d : ℝ)]
  have h2 : (H : ℝ) ^ 55 ≤ (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg H) h_le_hyp_12306 55
    calc (H : ℝ) ^ 55 ≤ (2 * M) ^ 55 := this
      _ = 2 ^ 55 * M ^ 55 := by ring
      _ ≤ 2 ^ 55 * ((C : ℝ) ^ 2 * (H : ℝ) ^ 54) := by gcongr
      _ = (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 := by ring
  have h_norm_lt_hyp_74 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have h3 : (H : ℝ) ≤ 2 ^ 55 * (C : ℝ) ^ 2 := by
    have hp : (0 : ℝ) < (H : ℝ) ^ 54 := by positivity
    have : (H : ℝ) * (H : ℝ) ^ 54 ≤ (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 :=
      calc (H : ℝ) * (H : ℝ) ^ 54 = (H : ℝ) ^ 55 := by ring
        _ ≤ _ := h2
    exact le_of_mul_le_mul_right this hp
  have h4 : H ≤ 2 ^ 55 * C ^ 2 := by exact_mod_cast h3
  omega

end Corollaries

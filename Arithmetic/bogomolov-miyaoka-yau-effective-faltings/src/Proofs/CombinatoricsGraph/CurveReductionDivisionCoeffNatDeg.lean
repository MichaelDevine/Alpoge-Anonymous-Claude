module
public import Proofs.CoreArithmetic.CurveReductionLevelCoreArithmeticExists
public import Proofs.ArtinGalois.CurveReductionCoeffSum14

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace IsSubadditiveTensorNorm

section Division

variable {R : Type} [CommRing R] (ν : IsSubadditiveTensorNorm R)

private theorem coeff_nat_deg_sum_mem_lem_18 {q : R[X]} (hd : 1 ≤ q.natDegree) : Nontrivial R := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  rw [Subsingleton.elim q 0, natDegree_zero] at hd
  omega

private theorem coeff_nat_deg_sum_mem_lem_4 (p : R[X]) :
    p = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X : R[X]) ^ j := by
  simp only [smul_eq_C_mul]
  exact as_sum_range_C_mul_X_pow p

private theorem sum_mem_lem_220 (q : R[X]) (f : ℕ → R) (s : Finset ℕ) :
    (∑ j ∈ s, f j • (X : R[X]) ^ j) %ₘ q = ∑ j ∈ s, f j • (X ^ j %ₘ q) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_modByMonic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_modByMonic, smul_modByMonic, ih]

private theorem sum_mem_lem_958 (q : R[X]) (f : ℕ → R) (s : Finset ℕ) :
    (∑ j ∈ s, f j • (X : R[X]) ^ j) /ₘ q = ∑ j ∈ s, f j • (X ^ j /ₘ q) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_divByMonic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_divByMonic, smul_divByMonic, ih]

private theorem coeff_nat_deg_sum_mem_lem_12 (p q : R[X]) :
    p %ₘ q = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X ^ j %ₘ q) := by
  conv_lhs => rw [coeff_nat_deg_sum_mem_lem_4 p]
  exact sum_mem_lem_220 q _ _

private theorem coeff_nat_deg_sum_mem_lem_6 (p q : R[X]) :
    p /ₘ q = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X ^ j /ₘ q) := by
  conv_lhs => rw [coeff_nat_deg_sum_mem_lem_4 p]
  exact sum_mem_lem_958 q _ _

private theorem coeff_nat_deg_eq_lem_40 {q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) (j : ℕ) :
    X ^ (j + 1) /ₘ q = C ((X ^ j %ₘ q).coeff (q.natDegree - 1)) + X * (X ^ j /ₘ q) ∧
      X ^ (j + 1) %ₘ q = X * (X ^ j %ₘ q) - C ((X ^ j %ₘ q).coeff (q.natDegree - 1)) * q := by
  have := coeff_nat_deg_sum_mem_lem_18 hd
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : X ^ j %ₘ q + q * (X ^ j /ₘ q) = X ^ j := modByMonic_add_div _ q
  have h_step_hyp_9328 : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq.ne_zero
  have hrd : (X ^ j %ₘ q).degree < q.degree := degree_modByMonic_lt _ hq
  refine div_modByMonic_unique _ _ hq ⟨by linear_combination X * log_height_finrank_eq_zero_of_mvpoly_poly_lem, ?_⟩
  rw [h_step_hyp_9328, degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_X_mul, coeff_C_mul]
  rcases Nat.lt_or_ge m q.natDegree with h | h
  · have hm' : m = q.natDegree - 1 := by omega
    have h1 : m + 1 = q.natDegree := by omega
    rw [h1, hq.coeff_natDegree, hm', mul_one, sub_self]
  · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by rw [h_step_hyp_9328]; exact_mod_cast h)),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 1), mul_zero, sub_zero]

private theorem coeff_le_of_nat_deg_lem_16 {q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) {e : ℕ}
    (he : ∀ k, ν.size (q.coeff k) ≤ e) (j k : ℕ) :
    ν.size ((X ^ j %ₘ q).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) ∧
      ν.size ((X ^ j /ₘ q).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) := by
  have := coeff_nat_deg_sum_mem_lem_18 hd
  induction j generalizing k with
  | zero =>
    have h_step_hyp_9328 : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq.ne_zero
    have h1 : (1 : R[X]).degree < q.degree := by
      rw [degree_one, h_step_hyp_9328]
      exact_mod_cast (by omega : 0 < q.natDegree)
    obtain ⟨log_height_le_lem_26, absDef_164⟩ := div_modByMonic_unique (f := (1 : R[X])) 0 1 hq ⟨by ring, h1⟩
    rw [pow_zero, log_height_le_lem_26, absDef_164, coeff_one, coeff_zero]
    split_ifs <;> simp
  | succ j ih =>
    obtain ⟨log_height_le_lem_26, absDef_164⟩ := coeff_nat_deg_eq_lem_40 hq hd j
    have hA : 2 ^ (j + 1) * (e + 1) = 2 * (2 ^ j * (e + 1)) := by ring
    have hpos : e + 1 ≤ 2 ^ j * (e + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
    have hc := (ih (q.natDegree - 1)).1
    rw [log_height_le_lem_26, absDef_164, hA]
    constructor
    · rw [coeff_sub, coeff_C_mul]
      have h1 := ν.combinatorics_graph_le_lem_2338 ((X * (X ^ j %ₘ q)).coeff k) ((X ^ j %ₘ q).coeff (q.natDegree - 1) * q.coeff k)
      have h2 := ν.polynomial_rings_eq_lem_6312 ((X ^ j %ₘ q).coeff (q.natDegree - 1)) (q.coeff k)
      have h3 := he k
      have h4 : ν.size ((X * (X ^ j %ₘ q)).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) := by
        cases k with
        | zero => simpa using hpos
        | succ k => rw [coeff_X_mul]; exact (ih k).1
      generalize 2 ^ j * (e + 1) = A at *
      omega
    · cases k with
      | zero =>
        simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
        generalize 2 ^ j * (e + 1) = A at *
        omega
      | succ k =>
        simp only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
        have h5 := (ih k).2
        generalize 2 ^ j * (e + 1) = A at *
        omega

private theorem coeff_nat_deg_le_lem_122 {p q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) {a e : ℕ}
    (ha : ∀ k, ν.size (p.coeff k) ≤ a) (he : ∀ k, ν.size (q.coeff k) ≤ e) (k : ℕ) :
    ν.size ((p %ₘ q).coeff k) ≤ (p.natDegree + 1) * (a + 2 ^ p.natDegree * (e + 1) + 1) ∧
      ν.size ((p /ₘ q).coeff k) ≤ (p.natDegree + 1) * (a + 2 ^ p.natDegree * (e + 1) + 1) := by
  have hj : ∀ j ∈ Finset.range (p.natDegree + 1), 2 ^ j * (e + 1) ≤ 2 ^ p.natDegree * (e + 1) :=
    fun j hj => Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  constructor
  · rw [coeff_nat_deg_sum_mem_lem_12, finsetSum_coeff]
    refine (ν.sum_le_lem_816 (a := a + 2 ^ p.natDegree * (e + 1)) fun j hj' => ?_).trans (by rw [Finset.card_range])
    rw [coeff_smul, smul_eq_mul]
    have h1 := ν.polynomial_rings_eq_lem_6312 (p.coeff j) ((X ^ j %ₘ q).coeff k)
    have h2 := (coeff_le_of_nat_deg_lem_16 ν hq hd he j k).1
    have h3 := ha j
    have h4 := hj j hj'
    generalize 2 ^ j * (e + 1) = A at *
    generalize 2 ^ p.natDegree * (e + 1) = B at *
    omega
  · rw [coeff_nat_deg_sum_mem_lem_6, finsetSum_coeff]
    refine (ν.sum_le_lem_816 (a := a + 2 ^ p.natDegree * (e + 1)) fun j hj' => ?_).trans (by rw [Finset.card_range])
    rw [coeff_smul, smul_eq_mul]
    have h1 := ν.polynomial_rings_eq_lem_6312 (p.coeff j) ((X ^ j /ₘ q).coeff k)
    have h2 := (coeff_le_of_nat_deg_lem_16 ν hq hd he j k).2
    have h3 := ha j
    have h4 := hj j hj'
    generalize 2 ^ j * (e + 1) = A at *
    generalize 2 ^ p.natDegree * (e + 1) = B at *
    omega

end Division

variable {R : Type} [CommRing R] (ν : IsSubadditiveTensorNorm R) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem coeff_le_of_nat_deg_lem_6 (hm : q.Monic) (hd : 1 ≤ q.natDegree) (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b)
    (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) (k : ℕ) :
    ν.size ((p %ₘ q).coeff k) ≤ G^[i + 6] b ∧ ν.size ((p /ₘ q).coeff k) ≤ G^[i + 6] b := by
  have hN : p.natDegree ≤ G^[i] b := ν.nat_deg_abs_le_lem_2 hG hp
  have h1 : 1 ≤ G^[i + 1] b := le_trans (by omega) (hG.artin_galois_le_lem_3310 (i + 1) b)
  have h2 : 2 ^ p.natDegree ≤ G^[i + 1] b := hG.core_arithmetic_le_lem_770 hN
  have h3 : G^[i + 1] b + 1 ≤ G^[i + 2] b := hG.log_le_lem_14 le_rfl h1
  have h4 : 2 ^ p.natDegree * (G^[i + 1] b + 1) ≤ G^[i + 3] b := hG.tensor_liouville_le_lem_8 (hG.up h2 (by omega)) h3
  have h5 : G^[i + 1] b + 2 ^ p.natDegree * (G^[i + 1] b + 1) ≤ G^[i + 4] b :=
    hG.log_le_lem_14 (hG.up (le_refl (G^[i + 1] b)) (by omega)) h4
  have core_arithmetic_eq_lem_23628 : G^[i + 1] b + 2 ^ p.natDegree * (G^[i + 1] b + 1) + 1 ≤ G^[i + 5] b :=
    hG.log_le_lem_14 h5 (hG.up h1 (by omega))
  have h7 : p.natDegree + 1 ≤ G^[i + 5] b := hG.log_le_lem_14 (hG.up hN (by omega)) (hG.up h1 (by omega))
  have hB := hG.tensor_liouville_le_lem_8 h7 core_arithmetic_eq_lem_23628
  have hc := coeff_nat_deg_le_lem_122 ν hm hd (fun k => ν.coeff_abs_le_of_finrank_lem hG hp k) (fun k => ν.coeff_abs_le_of_finrank_lem hG hq k) k
  exact ⟨hc.1.trans hB, hc.2.trans hB⟩

theorem combinatorics_graph_le_lem_2078 (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) :
    ν.witt_subspace_eq_of_mvpoly_poly_lem.size (p %ₘ q) ≤ G^[i + 8] b := by
  by_cases hm : q.Monic
  · by_cases hd : 1 ≤ q.natDegree
    · refine hG.up (ν.core_arithmetic_le_of_coeff_nat_deg_lem_4 hG (i := i + 6) ?_
        fun k => (coeff_le_of_nat_deg_lem_6 ν hG hm hd hp hq k).1) (by omega)
      exact hG.up ((natDegree_modByMonic_le p hm).trans (ν.nat_deg_abs_le_lem_2 hG hq)) (by omega)
    · rw [eq_one_of_monic_natDegree_zero hm (by omega), modByMonic_one]
      exact ν.witt_subspace_eq_of_mvpoly_poly_lem.convex_measure_le_lem_52 hG
  · rw [modByMonic_eq_of_not_monic p hm]
    exact hG.up hp (by omega)

theorem combinatorics_graph_le_lem_642 (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) :
    ν.witt_subspace_eq_of_mvpoly_poly_lem.size (p /ₘ q) ≤ G^[i + 8] b := by
  by_cases hm : q.Monic
  · by_cases hd : 1 ≤ q.natDegree
    · refine hG.up (ν.core_arithmetic_le_of_coeff_nat_deg_lem_4 hG (i := i + 6) ?_
        fun k => (coeff_le_of_nat_deg_lem_6 ν hG hm hd hp hq k).2) (by omega)
      rw [natDegree_divByMonic p hm]
      exact hG.up ((Nat.sub_le _ _).trans (ν.nat_deg_abs_le_lem_2 hG hp)) (by omega)
    · rw [eq_one_of_monic_natDegree_zero hm (by omega), divByMonic_one]
      exact hG.up hp (by omega)
  · rw [divByMonic_eq_of_not_monic p hm]
    exact ν.witt_subspace_eq_of_mvpoly_poly_lem.convex_measure_le_lem_52 hG

theorem combinatorics_graph_le_lem_854 (hn : n ≤ G^[i] b) (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) :
    ν.size (coeffSumDef_14 n q p) ≤ G^[i + 13] b := by
  unfold coeffSumDef_14
  refine hG.up (ν.log_card_sum_le_lem_2 hG (i := i + 12) ?_ fun j hj => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up hn (by omega)
  · have hj' : j ≤ G^[i + 1] b := hG.up ((Finset.mem_range.mp hj).le.trans hn) (by omega)
    have hX : ν.witt_subspace_eq_of_mvpoly_poly_lem.size ((X : R[X]) ^ j) ≤ G^[i + 2] b := ν.witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG (ν.core_arithmetic_le_lem_4300 hG (i := i)) hj'
    have hpX : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (p * X ^ j) ≤ G^[i + 3] b := ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up hp (by omega)) hX
    have absDef_164 := ν.combinatorics_graph_le_lem_2078 hG hpX (hG.up hq (by omega))
    exact hG.up (ν.coeff_abs_le_of_finrank_lem hG absDef_164 j) (by omega)

theorem combinatorics_graph_le_lem_1268 {E P : R[X][Y]} (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hE : ν.CombinatoricsGraphNs350.size E ≤ G^[i] b)
    (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) (hP : ν.CombinatoricsGraphNs350.size P ≤ G^[i] b) :
    ν.witt_subspace_eq_of_mvpoly_poly_lem.size (IsArtinGaloisLtPred10 n m E q P) ≤ G^[i + 26] b := by
  unfold IsArtinGaloisLtPred10
  have h1 : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (coeffSumDef_14 n E P) ≤ G^[i + 13] b := ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_854 hG hn hE hP
  have h2 := ν.core_arithmetic_le_lem_1598 hG h1
  have h3 : ν.CombinatoricsGraphNs350.size (q.map C) ≤ G^[i + 1] b := ν.core_arithmetic_le_lem_1598 hG (hG.up hq (by omega))
  have h4 : ν.CombinatoricsGraphNs350.size (C (X : R[X])) ≤ G^[i + 1] b := ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.core_arithmetic_le_lem_4300 hG (i := i) (b := b))
  have h5 := ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG h3 h4
  have core_arithmetic_eq_lem_23628 := ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_854 hG (hG.up hm (by omega : i ≤ i + 13)) (hG.up h5 (by omega)) h2
  exact hG.up core_arithmetic_eq_lem_23628 (by omega)

end IsSubadditiveTensorNorm

end Arithmetic2.CurveReduction

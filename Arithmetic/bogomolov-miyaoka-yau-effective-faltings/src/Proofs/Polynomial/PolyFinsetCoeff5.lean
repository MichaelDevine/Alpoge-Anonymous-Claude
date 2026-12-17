module
public import Proofs.Polynomial.PolyRingHomFinset10
public import Proofs.IntermediateField.IntermediateFieldPolyMatrix10

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace AuxStruct2

section Division

variable {R : Type} [CommRing R] (ν : AuxStruct2 R)

private theorem of_poly_lem_185 {q : R[X]} (hd : 1 ≤ q.natDegree) : Nontrivial R := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  rw [Subsingleton.elim q 0, natDegree_zero] at hd
  omega

private theorem poly_finset_eq_lem_2 (p : R[X]) :
    p = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X : R[X]) ^ j := by
  simp only [smul_eq_C_mul]
  exact as_sum_range_C_mul_X_pow p

private theorem poly_sum_eq_of_finset_lem (q : R[X]) (f : ℕ → R) (s : Finset ℕ) :
    (∑ j ∈ s, f j • (X : R[X]) ^ j) %ₘ q = ∑ j ∈ s, f j • (X ^ j %ₘ q) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_modByMonic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_modByMonic, smul_modByMonic, ih]

private theorem poly_sum_eq_of_finset_lem_2 (q : R[X]) (f : ℕ → R) (s : Finset ℕ) :
    (∑ j ∈ s, f j • (X : R[X]) ^ j) /ₘ q = ∑ j ∈ s, f j • (X ^ j /ₘ q) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_divByMonic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_divByMonic, smul_divByMonic, ih]

private theorem poly_finset_eq_lem_5 (p q : R[X]) :
    p %ₘ q = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X ^ j %ₘ q) := by
  conv_lhs => rw [poly_finset_eq_lem_2 p]
  exact poly_sum_eq_of_finset_lem q _ _

private theorem poly_finset_eq_lem_3 (p q : R[X]) :
    p /ₘ q = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X ^ j /ₘ q) := by
  conv_lhs => rw [poly_finset_eq_lem_2 p]
  exact poly_sum_eq_of_finset_lem_2 q _ _

private theorem poly_coeff_eq_lem_24 {q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) (j : ℕ) :
    X ^ (j + 1) /ₘ q = C ((X ^ j %ₘ q).coeff (q.natDegree - 1)) + X * (X ^ j /ₘ q) ∧
      X ^ (j + 1) %ₘ q = X * (X ^ j %ₘ q) - C ((X ^ j %ₘ q).coeff (q.natDegree - 1)) * q := by
  have := of_poly_lem_185 hd
  have aux_sym_1417 : X ^ j %ₘ q + q * (X ^ j /ₘ q) = X ^ j := modByMonic_add_div _ q
  have h_step_8192 : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq.ne_zero
  have hrd : (X ^ j %ₘ q).degree < q.degree := degree_modByMonic_lt _ hq
  refine div_modByMonic_unique _ _ hq ⟨by linear_combination X * aux_sym_1417, ?_⟩
  rw [h_step_8192, degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_X_mul, coeff_C_mul]
  rcases Nat.lt_or_ge m q.natDegree with h | h
  · have hm' : m = q.natDegree - 1 := by omega
    have h1 : m + 1 = q.natDegree := by omega
    rw [h1, hq.coeff_natDegree, hm', mul_one, sub_self]
  · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by rw [h_step_8192]; exact_mod_cast h)),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 1), mul_zero, sub_zero]

private theorem coeff_le_of_poly_lem_42 {q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) {e : ℕ}
    (he : ∀ k, ν.size (q.coeff k) ≤ e) (j k : ℕ) :
    ν.size ((X ^ j %ₘ q).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) ∧
      ν.size ((X ^ j /ₘ q).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) := by
  have := of_poly_lem_185 hd
  induction j generalizing k with
  | zero =>
    have h_step_8192 : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq.ne_zero
    have h1 : (1 : R[X]).degree < q.degree := by
      rw [degree_one, h_step_8192]
      exact_mod_cast (by omega : 0 < q.natDegree)
    obtain ⟨aux_sym_2075, aux_sym_3024⟩ := div_modByMonic_unique (f := (1 : R[X])) 0 1 hq ⟨by ring, h1⟩
    rw [pow_zero, aux_sym_2075, aux_sym_3024, coeff_one, coeff_zero]
    split_ifs <;> simp
  | succ j ih =>
    obtain ⟨aux_sym_2075, aux_sym_3024⟩ := poly_coeff_eq_lem_24 hq hd j
    have hA : 2 ^ (j + 1) * (e + 1) = 2 * (2 ^ j * (e + 1)) := by ring
    have hpos : e + 1 ≤ 2 ^ j * (e + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
    have hc := (ih (q.natDegree - 1)).1
    rw [aux_sym_2075, aux_sym_3024, hA]
    constructor
    · rw [coeff_sub, coeff_C_mul]
      have h1 := ν.aux_sym_8302 ((X * (X ^ j %ₘ q)).coeff k) ((X ^ j %ₘ q).coeff (q.natDegree - 1) * q.coeff k)
      have h2 := ν.aux_sym_9371 ((X ^ j %ₘ q).coeff (q.natDegree - 1)) (q.coeff k)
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

private theorem poly_coeff_le_lem_64 {p q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) {a e : ℕ}
    (ha : ∀ k, ν.size (p.coeff k) ≤ a) (he : ∀ k, ν.size (q.coeff k) ≤ e) (k : ℕ) :
    ν.size ((p %ₘ q).coeff k) ≤ (p.natDegree + 1) * (a + 2 ^ p.natDegree * (e + 1) + 1) ∧
      ν.size ((p /ₘ q).coeff k) ≤ (p.natDegree + 1) * (a + 2 ^ p.natDegree * (e + 1) + 1) := by
  have hj : ∀ j ∈ Finset.range (p.natDegree + 1), 2 ^ j * (e + 1) ≤ 2 ^ p.natDegree * (e + 1) :=
    fun j hj => Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  constructor
  · rw [poly_finset_eq_lem_5, finsetSum_coeff]
    refine (ν.aux_lem_18012 (a := a + 2 ^ p.natDegree * (e + 1)) fun j hj' => ?_).trans (by rw [Finset.card_range])
    rw [coeff_smul, smul_eq_mul]
    have h1 := ν.aux_sym_9371 (p.coeff j) ((X ^ j %ₘ q).coeff k)
    have h2 := (coeff_le_of_poly_lem_42 ν hq hd he j k).1
    have h3 := ha j
    have h4 := hj j hj'
    generalize 2 ^ j * (e + 1) = A at *
    generalize 2 ^ p.natDegree * (e + 1) = B at *
    omega
  · rw [poly_finset_eq_lem_3, finsetSum_coeff]
    refine (ν.aux_lem_18012 (a := a + 2 ^ p.natDegree * (e + 1)) fun j hj' => ?_).trans (by rw [Finset.card_range])
    rw [coeff_smul, smul_eq_mul]
    have h1 := ν.aux_sym_9371 (p.coeff j) ((X ^ j /ₘ q).coeff k)
    have h2 := (coeff_le_of_poly_lem_42 ν hq hd he j k).2
    have h3 := ha j
    have h4 := hj j hj'
    generalize 2 ^ j * (e + 1) = A at *
    generalize 2 ^ p.natDegree * (e + 1) = B at *
    omega

end Division

variable {R : Type} [CommRing R] (ν : AuxStruct2 R) {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem coeff_le_of_poly_lem_30 (hm : q.Monic) (hd : 1 ≤ q.natDegree) (hp : ν.aux_decl_80.size p ≤ G^[i] b)
    (hq : ν.aux_decl_80.size q ≤ G^[i] b) (k : ℕ) :
    ν.size ((p %ₘ q).coeff k) ≤ G^[i + 6] b ∧ ν.size ((p /ₘ q).coeff k) ≤ G^[i + 6] b := by
  have hN : p.natDegree ≤ G^[i] b := ν.poly_le_lem_3 hG hp
  have h1 : 1 ≤ G^[i + 1] b := le_trans (by omega) (hG.aux_le_lem_9459 (i + 1) b)
  have h2 : 2 ^ p.natDegree ≤ G^[i + 1] b := hG.aux_sym_1341 hN
  have h3 : G^[i + 1] b + 1 ≤ G^[i + 2] b := hG.aux_sym_266 le_rfl h1
  have h4 : 2 ^ p.natDegree * (G^[i + 1] b + 1) ≤ G^[i + 3] b := hG.aux_sym_351 (hG.up h2 (by omega)) h3
  have h5 : G^[i + 1] b + 2 ^ p.natDegree * (G^[i + 1] b + 1) ≤ G^[i + 4] b :=
    hG.aux_sym_266 (hG.up (le_refl (G^[i + 1] b)) (by omega)) h4
  have aux_sym_10106 : G^[i + 1] b + 2 ^ p.natDegree * (G^[i + 1] b + 1) + 1 ≤ G^[i + 5] b :=
    hG.aux_sym_266 h5 (hG.up h1 (by omega))
  have h7 : p.natDegree + 1 ≤ G^[i + 5] b := hG.aux_sym_266 (hG.up hN (by omega)) (hG.up h1 (by omega))
  have hB := hG.aux_sym_351 h7 aux_sym_10106
  have hc := poly_coeff_le_lem_64 ν hm hd (fun k => ν.aux_le_lem_10105 hG hp k) (fun k => ν.aux_le_lem_10105 hG hq k) k
  exact ⟨hc.1.trans hB, hc.2.trans hB⟩

theorem aux_le_lem_7101 (hp : ν.aux_decl_80.size p ≤ G^[i] b) (hq : ν.aux_decl_80.size q ≤ G^[i] b) :
    ν.aux_decl_80.size (p %ₘ q) ≤ G^[i + 8] b := by
  by_cases hm : q.Monic
  · by_cases hd : 1 ≤ q.natDegree
    · refine hG.up (ν.le_of_poly_coeff_lem_19 hG (i := i + 6) ?_
        fun k => (coeff_le_of_poly_lem_30 ν hG hm hd hp hq k).1) (by omega)
      exact hG.up ((natDegree_modByMonic_le p hm).trans (ν.poly_le_lem_3 hG hq)) (by omega)
    · rw [eq_one_of_monic_natDegree_zero hm (by omega), modByMonic_one]
      exact ν.aux_decl_80.aux_le_lem_111 hG
  · rw [modByMonic_eq_of_not_monic p hm]
    exact hG.up hp (by omega)

theorem aux_le_lem_2230 (hp : ν.aux_decl_80.size p ≤ G^[i] b) (hq : ν.aux_decl_80.size q ≤ G^[i] b) :
    ν.aux_decl_80.size (p /ₘ q) ≤ G^[i + 8] b := by
  by_cases hm : q.Monic
  · by_cases hd : 1 ≤ q.natDegree
    · refine hG.up (ν.le_of_poly_coeff_lem_19 hG (i := i + 6) ?_
        fun k => (coeff_le_of_poly_lem_30 ν hG hm hd hp hq k).2) (by omega)
      rw [natDegree_divByMonic p hm]
      exact hG.up ((Nat.sub_le _ _).trans (ν.poly_le_lem_3 hG hp)) (by omega)
    · rw [eq_one_of_monic_natDegree_zero hm (by omega), divByMonic_one]
      exact hG.up hp (by omega)
  · rw [divByMonic_eq_of_not_monic p hm]
    exact ν.aux_decl_80.aux_le_lem_111 hG

theorem aux_le_lem_2959 (hn : n ≤ G^[i] b) (hq : ν.aux_decl_80.size q ≤ G^[i] b) (hp : ν.aux_decl_80.size p ≤ G^[i] b) :
    ν.size (polyFinsetCoeffDef_13 n q p) ≤ G^[i + 13] b := by
  unfold polyFinsetCoeffDef_13
  refine hG.up (ν.aux_lem_504 hG (i := i + 12) ?_ fun j hj => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up hn (by omega)
  · have hj' : j ≤ G^[i + 1] b := hG.up ((Finset.mem_range.mp hj).le.trans hn) (by omega)
    have hX : ν.aux_decl_80.size ((X : R[X]) ^ j) ≤ G^[i + 2] b := ν.aux_decl_80.aux_sym_32 hG (ν.aux_le_lem_6656 hG (i := i)) hj'
    have hpX : ν.aux_decl_80.size (p * X ^ j) ≤ G^[i + 3] b := ν.aux_decl_80.aux_sym_351 hG (hG.up hp (by omega)) hX
    have aux_sym_3024 := ν.aux_le_lem_7101 hG hpX (hG.up hq (by omega))
    exact hG.up (ν.aux_le_lem_10105 hG aux_sym_3024 j) (by omega)

theorem le_of_poly_lem_52 {E P : R[X][Y]} (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hE : ν.aux_sym_3472.size E ≤ G^[i] b)
    (hq : ν.aux_decl_80.size q ≤ G^[i] b) (hP : ν.aux_sym_3472.size P ≤ G^[i] b) :
    ν.aux_decl_80.size (polyDef_28 n m E q P) ≤ G^[i + 26] b := by
  unfold polyDef_28
  have h1 : ν.aux_decl_80.size (polyFinsetCoeffDef_13 n E P) ≤ G^[i + 13] b := ν.aux_decl_80.aux_le_lem_2959 hG hn hE hP
  have h2 := ν.aux_le_lem_2358 hG h1
  have h3 : ν.aux_sym_3472.size (q.map C) ≤ G^[i + 1] b := ν.aux_le_lem_2358 hG (hG.up hq (by omega))
  have h4 : ν.aux_sym_3472.size (C (X : R[X])) ≤ G^[i + 1] b := ν.aux_decl_80.aux_sym_7420 hG (ν.aux_le_lem_6656 hG (i := i) (b := b))
  have h5 := ν.aux_sym_3472.aux_lem_490 hG h3 h4
  have aux_sym_10106 := ν.aux_decl_80.aux_le_lem_2959 hG (hG.up hm (by omega : i ≤ i + 13)) (hG.up h5 (by omega)) h2
  exact hG.up aux_sym_10106 (by omega)

end AuxStruct2

end aux_sym_5167.aux_sym_3096

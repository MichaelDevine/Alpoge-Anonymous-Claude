import Proofs.ArtinGalois.WittSubspaceNs940MvpolyPoly380

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs940.ArtinGaloisHouseNs
open ExplicitBounds.WittSubspaceNs940 MvPolynomial

section House

variable {X s : ℕ}

private theorem combinatorics_graph_le_lem_396 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem artin_galois_eq_lem_4278 (hX : 2 ≤ X) (b : ℕ) : PolynomialRingsNs56 X b (0 : artinGaloisDef_1112 s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [combinatorics_graph_le_lem_396 hX hr]) b

theorem artin_galois_eq_lem_1448 (hX : 2 ≤ X) (b : ℕ) : PolynomialRingsNs56 X b (1 : artinGaloisDef_1112 s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [combinatorics_graph_le_lem_396 hX hr])

theorem polynomial_rings_eq_lem_4120 (hX : 2 ≤ X) (n : ℕ) : PolynomialRingsNs56 X n (n : artinGaloisDef_1112 s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (combinatorics_graph_le_lem_396 hX hr) n

theorem mvpoly_poly_eq_lem_16 {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : PolynomialRingsNs56 X b (c : artinGaloisDef_1112 s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have hc' : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have prop_fld_290 : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using prop_fld_290
  exact hc'.trans <|
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b

variable (hH : IsMvpolyPolyLePred26) (hX : 2 ≤ X)
include hH hX

theorem combinatorics_graph_eq_lem_3968 {a b : ℕ} {y : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y) (hab : a ≤ b) : PolynomialRingsNs56 X b y :=
  (hH s X a b y y hX).1 h hab

theorem combinatorics_graph_eq_lem_3242 {b : ℕ} {y : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X b y) : PolynomialRingsNs56 X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem combinatorics_graph_prop_lem_1214 {a b : ℕ} {y y' : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y) (h' : PolynomialRingsNs56 X b y') :
    PolynomialRingsNs56 X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem combinatorics_graph_le_lem_846 {a b : ℕ} {y y' : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y) (h' : PolynomialRingsNs56 X b y') :
    PolynomialRingsNs56 X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem combinatorics_graph_eq_lem_5010 {b : ℕ} {P : mvpolyPolyDef_380 s} (h : ConvexMeasurePermNs X b P) : PolynomialRingsNs56 X b (artinGaloisDef_46 P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem abs_sum_lt_lem {b : ℕ} {y : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X b y) (k : ℕ) : PolynomialRingsNs56 X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using artin_galois_eq_lem_1448 (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact combinatorics_graph_le_lem_846 hH hX ih h

theorem card_sum_mem_lem_66 {ι : Type*} (t : Finset ι) (g : ι → artinGaloisDef_1112 s) {a : ℕ}
    (h : ∀ i ∈ t, PolynomialRingsNs56 X a (g i)) : PolynomialRingsNs56 X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using artin_galois_eq_lem_4278 (s := s) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    refine combinatorics_graph_eq_lem_3968 hH hX (combinatorics_graph_prop_lem_1214 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_
    rw [Nat.succ_mul]
    omega

end House

section Fraction

variable {X s : ℕ} {K : artinGaloisDef_462 s}

theorem mvpoly_poly_exists_lem_128 (hX : 2 ≤ X) {b : ℕ} (y : artinGaloisDef_1112 s) (hy : (y : artinGaloisDef_666 s) ∈ K)
    (h : PolynomialRingsNs56 X b y) :
    ArtinGaloisClosureNs X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, artin_galois_eq_lem_1448 hX b, one_ne_zero, by simp⟩

theorem combinatorics_graph_le_lem_454 (hX : 2 ≤ X) (b : ℕ) : ArtinGaloisClosureNs X b (0 : K) :=
  ⟨0, 1, by simp, by simp, artin_galois_eq_lem_4278 hX b, artin_galois_eq_lem_1448 hX b, one_ne_zero, by simp⟩

theorem artin_galois_ne_zero_lem_642 (hX : 2 ≤ X) (b : ℕ) : ArtinGaloisClosureNs X b (1 : K) :=
  ⟨1, 1, by simp, by simp, artin_galois_eq_lem_1448 hX b, artin_galois_eq_lem_1448 hX b, one_ne_zero, by simp⟩

theorem combinatorics_graph_le_lem_2904 (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : ArtinGaloisClosureNs X b (c : K) :=
  ⟨c, 1, by simp, by simp, mvpoly_poly_eq_lem_16 c hc, artin_galois_eq_lem_1448 hX b, one_ne_zero, by simp⟩

variable (hH : IsMvpolyPolyLePred26) (hX : 2 ≤ X)
include hH hX

theorem core_arithmetic_prop_lem_3116 {a b : ℕ} {f : K} (h : ArtinGaloisClosureNs X a f) (hab : a ≤ b) : ArtinGaloisClosureNs X b f :=
  let ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  ⟨y, z, hy, hz, combinatorics_graph_eq_lem_3968 hH hX h_eq_hyp_1518 hab, combinatorics_graph_eq_lem_3968 hH hX h_mem_hyp_3410 hab, h_step_hyp_21172, he⟩

theorem tensor_liouville_eq_zero_lem_32 {b : ℕ} {f : K} (h : ArtinGaloisClosureNs X b f) : ArtinGaloisClosureNs X b (-f) := by
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, combinatorics_graph_eq_lem_3242 hH hX h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, ?_⟩
  push_cast
  linear_combination -he

theorem schemes_curves_exists_lem_204 {a c : ℕ} {f g : K} (h : ArtinGaloisClosureNs X a f) (h' : ArtinGaloisClosureNs X c g) :
    ArtinGaloisClosureNs X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  obtain ⟨y', z', hy', hz', h_le_hyp_1300, h_le_hyp_3304, h_log_hyp_186, matrix_linear_eq_zero_lem_1192⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    combinatorics_graph_le_lem_846 hH hX h_eq_hyp_1518 h_le_hyp_1300, combinatorics_graph_le_lem_846 hH hX h_mem_hyp_3410 h_le_hyp_3304, mul_ne_zero h_step_hyp_21172 h_log_hyp_186, ?_⟩
  push_cast
  linear_combination ((g : artinGaloisDef_666 s) * z') * he + (y : artinGaloisDef_666 s) * matrix_linear_eq_zero_lem_1192

theorem schemes_curves_exists_lem_256 {a c : ℕ} {f g : K} (h : ArtinGaloisClosureNs X a f) (h' : ArtinGaloisClosureNs X c g) :
    ArtinGaloisClosureNs X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  obtain ⟨y', z', hy', hz', h_le_hyp_1300, h_le_hyp_3304, h_log_hyp_186, matrix_linear_eq_zero_lem_1192⟩ := h'
  have hnum := combinatorics_graph_prop_lem_1214 hH hX (combinatorics_graph_le_lem_846 hH hX h_eq_hyp_1518 h_le_hyp_3304) (combinatorics_graph_le_lem_846 hH hX h_mem_hyp_3410 h_le_hyp_1300)
  rw [max_self] at hnum
  refine ⟨y * z' + z * y', z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hz hy'),
    by simpa using K.mul_mem hz hz', hnum, combinatorics_graph_eq_lem_3968 hH hX (combinatorics_graph_le_lem_846 hH hX h_mem_hyp_3410 h_le_hyp_3304) (by omega),
    mul_ne_zero h_step_hyp_21172 h_log_hyp_186, ?_⟩
  push_cast
  linear_combination (z' : artinGaloisDef_666 s) * he + (z : artinGaloisDef_666 s) * matrix_linear_eq_zero_lem_1192

omit hH in
theorem combinatorics_graph_eq_zero_lem_456 {b : ℕ} {f : K} (h : ArtinGaloisClosureNs X b f) : ArtinGaloisClosureNs X b f⁻¹ := by
  obtain rfl | hf := eq_or_ne f 0
  · simpa using combinatorics_graph_le_lem_454 hX b
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  have hf' : (f : artinGaloisDef_666 s) ≠ 0 := by simpa using hf
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [hf, h_step_hyp_21172] at he
  refine ⟨z, y, hz, hy, h_mem_hyp_3410, h_eq_hyp_1518, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, inv_mul_cancel_left₀ hf']

theorem card_sum_mem_lem_26 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, ArtinGaloisClosureNs X a (g i)) :
    ArtinGaloisClosureNs X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using combinatorics_graph_le_lem_454 (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact core_arithmetic_prop_lem_3116 hH hX (schemes_curves_exists_lem_256 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (le_of_eq (by ring))

theorem card_prod_mem_lem_24 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, ArtinGaloisClosureNs X a (g i)) :
    ArtinGaloisClosureNs X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using artin_galois_ne_zero_lem_642 (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact schemes_curves_exists_lem_204 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem abs_eq_lem_726 {a : ℕ} {f : K} (h : ArtinGaloisClosureNs X a f) (k : ℕ) : ArtinGaloisClosureNs X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using artin_galois_ne_zero_lem_642 (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact schemes_curves_exists_lem_204 hH hX ih h

theorem abs_eq_lem_1136 {a : ℕ} {f : K} (h : ArtinGaloisClosureNs X a f) (u : ℤˣ) : ArtinGaloisClosureNs X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using tensor_liouville_eq_zero_lem_32 hH hX h

end Fraction

end ExplicitBounds.WittSubspaceNs940.ArtinGaloisHouseNs

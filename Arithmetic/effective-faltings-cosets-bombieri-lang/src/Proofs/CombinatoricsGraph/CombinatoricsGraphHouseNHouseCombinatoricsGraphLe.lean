module
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNs2150

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.CombinatoricsGraphHouseNs4
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 MvPolynomial

section House
variable {X s : ℕ}

theorem combinatorics_graph_le_lem_396 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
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
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (combinatorics_graph_le_lem_396 hX hr) n

theorem mvpoly_poly_eq_lem_16 {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : PolynomialRingsNs56 X b (c : artinGaloisDef_1112 s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have h1 : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b)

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

theorem card_sum_mem_lem_66 {ι : Type*} (t : Finset ι) (g : ι → artinGaloisDef_1112 s) {a : ℕ} (h : ∀ i ∈ t, PolynomialRingsNs56 X a (g i)) :
    PolynomialRingsNs56 X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using artin_galois_eq_lem_4278 (s := s) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := combinatorics_graph_prop_lem_1214 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact combinatorics_graph_eq_lem_3968 hH hX this (by rw [Nat.succ_mul]; omega)

end House

section Fraction
variable {X s : ℕ} {K : artinGaloisDef_462 s}

theorem mvpoly_poly_exists_lem_128 (hX : 2 ≤ X) {b : ℕ} (y : artinGaloisDef_1112 s) (hy : (y : artinGaloisDef_666 s) ∈ K) (h : PolynomialRingsNs56 X b y) :
    ArtinGaloisClosureNs X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, artin_galois_eq_lem_1448 hX b, one_ne_zero, by simp⟩

theorem combinatorics_graph_le_lem_454 (hX : 2 ≤ X) (b : ℕ) : ArtinGaloisClosureNs X b (0 : K) :=
  ⟨0, 1, by simp, by simp, artin_galois_eq_lem_4278 hX b, artin_galois_eq_lem_1448 hX b, one_ne_zero,
    by simp⟩

theorem artin_galois_ne_zero_lem_642 (hX : 2 ≤ X) (b : ℕ) : ArtinGaloisClosureNs X b (1 : K) :=
  ⟨1, 1, by simp, by simp, artin_galois_eq_lem_1448 hX b, artin_galois_eq_lem_1448 hX b, one_ne_zero,
    by simp⟩

theorem combinatorics_graph_le_lem_2904 (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : ArtinGaloisClosureNs X b (c : K) :=
  ⟨(c : artinGaloisDef_1112 s), 1, by simp, by simp, mvpoly_poly_eq_lem_16 c hc,
    artin_galois_eq_lem_1448 hX b, one_ne_zero, by simp⟩

variable (hH : IsMvpolyPolyLePred26) (hX : 2 ≤ X)
include hH hX

theorem core_arithmetic_prop_lem_3116 {a b : ℕ} {f : K} (h : ArtinGaloisClosureNs X a f) (hab : a ≤ b) : ArtinGaloisClosureNs X b f := by
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  exact ⟨y, z, hy, hz, combinatorics_graph_eq_lem_3968 hH hX h_eq_hyp_1518 hab, combinatorics_graph_eq_lem_3968 hH hX h_mem_hyp_3410 hab, h_step_hyp_21172, he⟩

theorem tensor_liouville_eq_zero_lem_32 {b : ℕ} {f : K} (h : ArtinGaloisClosureNs X b f) : ArtinGaloisClosureNs X b (-f) := by
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, combinatorics_graph_eq_lem_3242 hH hX h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, ?_⟩
  push_cast
  linear_combination -he

theorem schemes_curves_exists_lem_204 {a c : ℕ} {f g : K} (h : ArtinGaloisClosureNs X a f) (h' : ArtinGaloisClosureNs X c g) : ArtinGaloisClosureNs X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  obtain ⟨y', z', hy', hz', h_le_hyp_1300, h_le_hyp_3304, h_log_hyp_186, matrix_linear_eq_zero_lem_1192⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    combinatorics_graph_le_lem_846 hH hX h_eq_hyp_1518 h_le_hyp_1300, combinatorics_graph_le_lem_846 hH hX h_mem_hyp_3410 h_le_hyp_3304, mul_ne_zero h_step_hyp_21172 h_log_hyp_186, ?_⟩
  push_cast
  linear_combination ((g : artinGaloisDef_666 s) * (z' : artinGaloisDef_666 s)) * he + (y : artinGaloisDef_666 s) * matrix_linear_eq_zero_lem_1192

theorem schemes_curves_exists_lem_256 {a c : ℕ} {f g : K} (h : ArtinGaloisClosureNs X a f) (h' : ArtinGaloisClosureNs X c g) : ArtinGaloisClosureNs X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  obtain ⟨y', z', hy', hz', h_le_hyp_1300, h_le_hyp_3304, h_log_hyp_186, matrix_linear_eq_zero_lem_1192⟩ := h'
  have h1 : PolynomialRingsNs56 X (a + c) (y * z') := combinatorics_graph_le_lem_846 hH hX h_eq_hyp_1518 h_le_hyp_3304
  have h2 : PolynomialRingsNs56 X (a + c) (y' * z) := by rw [add_comm]; exact combinatorics_graph_le_lem_846 hH hX h_le_hyp_1300 h_mem_hyp_3410
  have h3 := combinatorics_graph_prop_lem_1214 hH hX h1 h2
  rw [max_self] at h3
  refine ⟨y * z' + y' * z, z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hy' hz),
    by simpa using K.mul_mem hz hz', h3, combinatorics_graph_eq_lem_3968 hH hX (combinatorics_graph_le_lem_846 hH hX h_mem_hyp_3410 h_le_hyp_3304) (by omega),
    mul_ne_zero h_step_hyp_21172 h_log_hyp_186, ?_⟩
  push_cast
  linear_combination (z' : artinGaloisDef_666 s) * he + (z : artinGaloisDef_666 s) * matrix_linear_eq_zero_lem_1192

omit hH in
theorem combinatorics_graph_eq_zero_lem_456 {b : ℕ} {f : K} (h : ArtinGaloisClosureNs X b f) : ArtinGaloisClosureNs X b f⁻¹ := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]; exact combinatorics_graph_le_lem_454 hX b
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  have hf' : (f : artinGaloisDef_666 s) ≠ 0 := by simpa using hf
  have hz' : (z : artinGaloisDef_666 s) ≠ 0 := by simpa using h_step_hyp_21172
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0] at he
    simp only [ZeroMemClass.coe_zero] at he
    exact mul_ne_zero hf' hz' he
  refine ⟨z, y, hz, hy, h_mem_hyp_3410, h_eq_hyp_1518, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, ← mul_assoc, inv_mul_cancel₀ hf', one_mul]

theorem card_sum_mem_lem_26 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, ArtinGaloisClosureNs X a (g i)) :
    ArtinGaloisClosureNs X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using combinatorics_graph_le_lem_454 (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := schemes_curves_exists_lem_256 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact core_arithmetic_prop_lem_3116 hH hX this (le_of_eq (by ring))

theorem card_prod_mem_lem_24 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, ArtinGaloisClosureNs X a (g i)) :
    ArtinGaloisClosureNs X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using artin_galois_ne_zero_lem_642 (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := schemes_curves_exists_lem_204 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact core_arithmetic_prop_lem_3116 hH hX this (le_of_eq (by ring))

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

section Deriv
variable {s : ℕ}

abbrev injDef_138 (K : artinGaloisDef_462 s) : mvpolyPolyDef_380 s →+* K :=
  (algebraMap (artinGaloisDef_1536 s) K).comp (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s))

theorem combinatorics_graph_eq_lem_4706 (K : artinGaloisDef_462 s) (c : mvpolyPolyDef_380 s) :
    ((injDef_138 K c : K) : artinGaloisDef_666 s) = ((artinGaloisDef_46 c : artinGaloisDef_1112 s) : artinGaloisDef_666 s) := rfl

theorem deriv_eq_lem_234 (zmodDef_324 : CoreArithmeticRingNs) {K : artinGaloisDef_462 s} (𝒟 : ArtinGaloisNs1078 K) (i : Fin s) (c : mvpolyPolyDef_380 s) :
    𝒟.D i (injDef_138 K c) = injDef_138 K (pderiv i c) := by
  have hψ : ∀ c : mvpolyPolyDef_380 s, aeval (mvpolyPolyDef_882 K) c = injDef_138 K c := by
    intro c
    have : (aeval (mvpolyPolyDef_882 K) : mvpolyPolyDef_380 s →ₐ[ℤ] K).toRingHom = injDef_138 K := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun
          (RingHom.ext_int ((aeval (mvpolyPolyDef_882 K) : mvpolyPolyDef_380 s →ₐ[ℤ] K).toRingHom.comp C) ((injDef_138 K).comp C)) r
      · show aeval (mvpolyPolyDef_882 K) (MvPolynomial.X j) = injDef_138 K (MvPolynomial.X j)
        rw [aeval_X]
        rfl
    exact RingHom.congr_fun this c
  rw [← hψ, ← hψ, zmodDef_324 K (Fin s) (𝒟.D i) (mvpolyPolyDef_882 K) c]
  simp [𝒟.coord]

def IsFinrankLePred42 (N b s : ℕ) : ℕ := (N + 1) * (2 * ((s + 1) * (N * b + N)) + N * b + N + 1)

theorem combinatorics_graph_prop_of_finrank_lem_6 (hH : IsMvpolyPolyLePred26) (hS : MvpolyPolyDerivStruct30) (hM : IsFinrankNatDegExistsPred6) (zmodDef_324 : CoreArithmeticRingNs)
    {X b N : ℕ} (hX : 2 ≤ X) {K : artinGaloisDef_462 s} [FiniteDimensional (artinGaloisDef_1536 s) K] (𝒟 : ArtinGaloisNs1078 K) (i : Fin s)
    (hN : Module.finrank (artinGaloisDef_1536 s) K ≤ N) (y : artinGaloisDef_1112 s) (hy : (y : artinGaloisDef_666 s) ∈ K) (h_eq_hyp_1518 : PolynomialRingsNs56 X b y) :
    ArtinGaloisClosureNs X (IsFinrankLePred42 N b s) (𝒟.D i ⟨y, hy⟩) := by
  classical
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, IsPolyCoeffNatDegLePred6, -⟩ := hM X b N s K y hy hX hN h_eq_hyp_1518
  obtain ⟨m, hm⟩ : ∃ m, m = minpoly (mvpolyPolyDef_380 s) y := ⟨_, rfl⟩
  rw [← hm] at polynomial_rings_eq_of_mvpoly_poly_lem_560 IsPolyCoeffNatDegLePred6
  obtain ⟨n, hn⟩ : ∃ n, n = m.natDegree := ⟨_, rfl⟩
  rw [← hn] at IsPolyCoeffNatDegLePred6
  obtain ⟨e, he⟩ : ∃ e, e = (s + 1) * (N * b + N) := ⟨_, rfl⟩
  rw [← he] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨Y, h_exists_hyp_348⟩ : ∃ Y : K, (Y : artinGaloisDef_666 s) = y := ⟨⟨y, hy⟩, rfl⟩
  have h_step_hyp_6808 : (⟨y, hy⟩ : K) = Y := Subtype.ext h_exists_hyp_348.symm
  rw [h_step_hyp_6808]
  have hv1 : ∀ c : mvpolyPolyDef_380 s, K.val (injDef_138 K c) = (artinGaloisDef_1112 s).val (artinGaloisDef_46 c) := fun _ => rfl
  have matrix_linear_eq_lem_4296 : K.val Y = (artinGaloisDef_1112 s).val y := h_exists_hyp_348
  have hint : IsIntegral (mvpolyPolyDef_380 s) y := integralClosure.isIntegral y
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval y m = 0 := hm ▸ minpoly.aeval (mvpolyPolyDef_380 s) y
  have hnpos : n ≠ 0 := by rw [hn, hm]; exact (minpoly.natDegree_pos hint).ne'
  have diff_deriv_eq_lem_12 : Polynomial.aeval y (Polynomial.derivative m) ≠ 0 := by
    have h_step_hyp_14538 : IsIntegral (mvpolyPolyDef_380 s) (y : artinGaloisDef_666 s) := y.2
    have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (artinGaloisDef_1536 s) h_step_hyp_14538
    have heq : minpoly (mvpolyPolyDef_380 s) (y : artinGaloisDef_666 s) = m := by
      rw [hm]; exact minpoly.algebraMap_eq Subtype.val_injective y
    have hsep : (minpoly (artinGaloisDef_1536 s) (y : artinGaloisDef_666 s)).Separable :=
      (minpoly.irreducible h_step_hyp_14538.tower_top).separable
    have coeff_ne_zero_of_val_lem := hsep.aeval_derivative_ne_zero (minpoly.aeval (artinGaloisDef_1536 s) (y : artinGaloisDef_666 s))
    rw [hF, heq, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at coeff_ne_zero_of_val_lem
    intro h0
    apply coeff_ne_zero_of_val_lem
    have := Polynomial.aeval_algebraMap_apply (artinGaloisDef_666 s) y (Polynomial.derivative m)
    rw [h0, map_zero] at this
    exact this
  have h_step_hyp_1454 : ∑ k ∈ Finset.range (n + 1), injDef_138 K (m.coeff k) * Y ^ k = 0 := by
    apply Subtype.ext
    show K.val _ = K.val 0
    have h := congrArg (artinGaloisDef_1112 s).val witt_subspace_prop_of_mvpoly_poly_lem_138
    rw [Polynomial.aeval_eq_sum_range, ← hn] at h
    simp only [Algebra.smul_def, map_sum, map_mul, map_pow, map_zero] at h ⊢
    simp only [hv1, matrix_linear_eq_lem_4296]
    exact h
  have hD : 𝒟.D i (∑ k ∈ Finset.range (n + 1), injDef_138 K (m.coeff k) * Y ^ k) =
      (∑ k ∈ Finset.range (n + 1), injDef_138 K (m.coeff k) * ((k : K) * Y ^ (k - 1))) * 𝒟.D i Y +
        ∑ k ∈ Finset.range (n + 1), Y ^ k * injDef_138 K (pderiv i (m.coeff k)) := by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, deriv_eq_lem_234 zmodDef_324]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  rw [h_step_hyp_1454, map_zero] at hD
  have h_sum_hyp_230 : Polynomial.aeval y (Polynomial.derivative m) =
      ∑ k ∈ Finset.range n, artinGaloisDef_46 (m.coeff (k + 1)) * ((k + 1 : ℕ) : artinGaloisDef_1112 s) * y ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (n := n)
      (by rw [hn]; exact Polynomial.natDegree_derivative_lt (hn ▸ hnpos))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul, map_add (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s)),
      map_natCast (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s)), map_one (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s)), Nat.cast_succ]
  have hA : (artinGaloisDef_1112 s).val (Polynomial.aeval y (Polynomial.derivative m)) =
      K.val (∑ k ∈ Finset.range (n + 1), injDef_138 K (m.coeff k) * ((k : K) * Y ^ (k - 1))) := by
    rw [h_sum_hyp_230, Finset.sum_range_succ']
    simp only [map_sum, map_mul, map_pow, map_natCast, Nat.cast_zero, zero_mul, mul_zero, add_zero,
      Nat.add_sub_cancel, hv1, matrix_linear_eq_lem_4296]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  obtain ⟨B, hB⟩ : ∃ B : artinGaloisDef_1112 s, B = ∑ k ∈ Finset.range (n + 1), artinGaloisDef_46 (pderiv i (m.coeff k)) * y ^ k :=
    ⟨_, rfl⟩
  have hBc : (artinGaloisDef_1112 s).val B = K.val (∑ k ∈ Finset.range (n + 1), Y ^ k * injDef_138 K (pderiv i (m.coeff k))) := by
    rw [hB]
    simp only [map_sum, map_mul, map_pow, hv1, matrix_linear_eq_lem_4296]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hk : ∀ k ∈ Finset.range (n + 1), k ≤ N := fun k hk => by
    have := Finset.mem_range.mp hk; omega
  have h_le_hyp_2816 : PolynomialRingsNs56 X (IsFinrankLePred42 N b s) (Polynomial.aeval y (Polynomial.derivative m)) := by
    rw [h_sum_hyp_230]
    have h_abs_hyp_36 : ∀ k ∈ Finset.range n,
        PolynomialRingsNs56 X (e + N + N * b) (artinGaloisDef_46 (m.coeff (k + 1)) * ((k + 1 : ℕ) : artinGaloisDef_1112 s) * y ^ k) := by
      intro k matrix_linear_eq_lem_14132
      have h_le_hyp_13218 : k + 1 ≤ N := by have := Finset.mem_range.mp matrix_linear_eq_lem_14132; omega
      have h1 := combinatorics_graph_eq_lem_5010 hH hX (polynomial_rings_eq_of_mvpoly_poly_lem_560.2 (k + 1))
      have h2 : PolynomialRingsNs56 X N ((k + 1 : ℕ) : artinGaloisDef_1112 s) := combinatorics_graph_eq_lem_3968 hH hX (polynomial_rings_eq_lem_4120 hX (k + 1)) h_le_hyp_13218
      have h3 : PolynomialRingsNs56 X (N * b) (y ^ k) :=
        combinatorics_graph_eq_lem_3968 hH hX (abs_sum_lt_lem hH hX h_eq_hyp_1518 k) (Nat.mul_le_mul_right b (by omega))
      exact combinatorics_graph_le_lem_846 hH hX (combinatorics_graph_le_lem_846 hH hX h1 h2) h3
    have := card_sum_mem_lem_66 hH hX _ _ h_abs_hyp_36
    refine combinatorics_graph_eq_lem_3968 hH hX this ?_
    rw [Finset.card_range, IsFinrankLePred42, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h_lt_hyp_1598 : PolynomialRingsNs56 X (IsFinrankLePred42 N b s) (-B) := by
    refine combinatorics_graph_eq_lem_3242 hH hX ?_
    rw [hB]
    have h_abs_hyp_36 : ∀ k ∈ Finset.range (n + 1),
        PolynomialRingsNs56 X (2 * e + N * b) (artinGaloisDef_46 (pderiv i (m.coeff k)) * y ^ k) := by
      intro k matrix_linear_eq_lem_14132
      have h1 := combinatorics_graph_eq_lem_5010 hH hX ((hS (Fin s) X e e (m.coeff k) (m.coeff k) hX).2.2.2.2.1 i (polynomial_rings_eq_of_mvpoly_poly_lem_560.2 k))
      have h3 : PolynomialRingsNs56 X (N * b) (y ^ k) :=
        combinatorics_graph_eq_lem_3968 hH hX (abs_sum_lt_lem hH hX h_eq_hyp_1518 k) (Nat.mul_le_mul_right b (hk k matrix_linear_eq_lem_14132))
      exact combinatorics_graph_le_lem_846 hH hX h1 h3
    have := card_sum_mem_lem_66 hH hX _ _ h_abs_hyp_36
    refine combinatorics_graph_eq_lem_3968 hH hX this ?_
    rw [Finset.card_range, IsFinrankLePred42, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨-B, Polynomial.aeval y (Polynomial.derivative m), ?_, ?_, h_lt_hyp_1598, h_le_hyp_2816, diff_deriv_eq_lem_12, ?_⟩
  · show (artinGaloisDef_1112 s).val (-B) ∈ K
    rw [map_neg, hBc]; exact K.neg_mem (Subtype.prop _)
  · show (artinGaloisDef_1112 s).val _ ∈ K
    rw [hA]; exact Subtype.prop _
  · show K.val (𝒟.D i Y) * (artinGaloisDef_1112 s).val _ = (artinGaloisDef_1112 s).val (-B)
    rw [hA, map_neg, hBc, ← map_mul, ← map_neg]
    exact congrArg K.val (by linear_combination -hD)

def IsFinrankLePred38 (b : ℕ) : ℕ := 4 * b + 2 * IsFinrankLePred42 b b b + 1

theorem combinatorics_graph_prop_of_finrank_lem (hH : IsMvpolyPolyLePred26) (hS : MvpolyPolyDerivStruct30) (hM : IsFinrankNatDegExistsPred6) (zmodDef_324 : CoreArithmeticRingNs)
    {X b : ℕ} (hX : 2 ≤ X) {K : artinGaloisDef_462 s} [FiniteDimensional (artinGaloisDef_1536 s) K] (𝒟 : ArtinGaloisNs1078 K) (i : Fin s)
    (hs : s ≤ b) (hK : Module.finrank (artinGaloisDef_1536 s) K ≤ b) {f : K} (h : ArtinGaloisClosureNs X b f) :
    ArtinGaloisClosureNs X (IsFinrankLePred38 b) (𝒟.D i f) := by
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, he⟩ := h
  have hz' : (z : artinGaloisDef_666 s) ≠ 0 := by simpa using h_step_hyp_21172
  have hf : f = ⟨y, hy⟩ * (⟨z, hz⟩ : K)⁻¹ := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
    show (f : artinGaloisDef_666 s) = (y : artinGaloisDef_666 s) * (z : artinGaloisDef_666 s)⁻¹
    rw [eq_mul_inv_iff_mul_eq₀ hz', he]
  have hY := mvpoly_poly_exists_lem_128 (K := K) hX y hy h_eq_hyp_1518
  have h_step_hyp_14122 := combinatorics_graph_eq_zero_lem_456 hX (mvpoly_poly_exists_lem_128 (K := K) hX z hz h_mem_hyp_3410)
  have h_step_hyp_3816 := combinatorics_graph_prop_of_finrank_lem_6 hH hS hM zmodDef_324 hX 𝒟 i hK y hy h_eq_hyp_1518
  have val_fld_5042 := combinatorics_graph_prop_of_finrank_lem_6 hH hS hM zmodDef_324 hX 𝒟 i hK z hz h_mem_hyp_3410
  rw [hf, Derivation.leibniz, Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  have t1 := schemes_curves_exists_lem_204 hH hX hY (schemes_curves_exists_lem_204 hH hX (tensor_liouville_eq_zero_lem_32 hH hX (abs_eq_lem_726 hH hX h_step_hyp_14122 2)) val_fld_5042)
  have t2 := schemes_curves_exists_lem_204 hH hX h_step_hyp_14122 h_step_hyp_3816
  refine core_arithmetic_prop_lem_3116 hH hX (schemes_curves_exists_lem_256 hH hX t1 t2) ?_
  have : IsFinrankLePred42 b b s ≤ IsFinrankLePred42 b b b := by unfold IsFinrankLePred42; gcongr
  rw [IsFinrankLePred38]
  omega

end Deriv

section WittSubspaceWeightNs6
variable {s : ℕ}

def IsFinrankDetLePred (b : ℕ) : ℕ := b.factorial * (b * IsFinrankLePred38 b + 1)

theorem det_prop_of_finrank_lem (hH : IsMvpolyPolyLePred26) (hS : MvpolyPolyDerivStruct30) (hM : IsFinrankNatDegExistsPred6) (zmodDef_324 : CoreArithmeticRingNs)
    {X b : ℕ} (hX : 2 ≤ X) {K : artinGaloisDef_462 s} [FiniteDimensional (artinGaloisDef_1536 s) K] (𝒟 : ArtinGaloisNs1078 K)
    (hs : s ≤ b) (hK : Module.finrank (artinGaloisDef_1536 s) K ≤ b) (v : Fin s → K) (core_arithmetic_eq_lem_15176 : ∀ a, ArtinGaloisClosureNs X b (v a)) :
    ArtinGaloisClosureNs X (IsFinrankDetLePred b) (𝒟.det v) := by
  classical
  rw [ArtinGaloisNs1078.det, Matrix.det_apply]
  have h_abs_hyp_36 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      ArtinGaloisClosureNs X (b * IsFinrankLePred38 b) (Equiv.Perm.sign σ • ∏ i, (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i) := by
    intro σ _
    refine abs_eq_lem_1136 hH hX ?_ _
    have := card_prod_mem_lem_24 hH hX Finset.univ (fun i => (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i)
      (a := IsFinrankLePred38 b) (fun i _ => by simpa using combinatorics_graph_prop_of_finrank_lem hH hS hM zmodDef_324 hX 𝒟 i hs hK (core_arithmetic_eq_lem_15176 (σ i)))
    refine core_arithmetic_prop_lem_3116 hH hX this ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hs
  have := card_sum_mem_lem_26 hH hX _ _ h_abs_hyp_36
  refine core_arithmetic_prop_lem_3116 hH hX this ?_
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, IsFinrankDetLePred]
  exact Nat.mul_le_mul (Nat.factorial_le hs) le_rfl

def IsMvpolyPolyCardLePred32 (b : ℕ) : ℕ := (b + 1) ^ b * (b + b * (b * b) + 1)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_146 (hH : IsMvpolyPolyLePred26) {X b : ℕ} (hX : 2 ≤ X) {K : artinGaloisDef_462 s} {ι : Type} [Fintype ι]
    (v : ι → K) (P : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ b) (core_arithmetic_eq_lem_15176 : ∀ i, ArtinGaloisClosureNs X b (v i))
    (hP : ConvexMeasurePermNs X b P) : ArtinGaloisClosureNs X (IsMvpolyPolyCardLePred32 b) (aeval v P) := by
  classical
  rw [aeval_def, eval₂_eq']
  have IsPolyCoeffNatDegLePred6 : ∀ d ∈ P.support, ∀ i, d i ≤ b := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP.1
  have hcard : P.support.card ≤ (b + 1) ^ b := by
    calc P.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (b + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun d => ⇑d) ?_ ?_
          · intro d hd
            exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (IsPolyCoeffNatDegLePred6 d hd i))
          · intro d _ d' _ h
            exact DFunLike.coe_injective h
      _ = (b + 1) ^ Fintype.card ι := by simp
      _ ≤ (b + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos b) hι
  have h_abs_hyp_36 : ∀ d ∈ P.support,
      ArtinGaloisClosureNs X (b + b * (b * b)) (algebraMap ℤ K (P.coeff d) * ∏ i, v i ^ d i) := by
    intro d hd
    have hc : ArtinGaloisClosureNs X b (algebraMap ℤ K (P.coeff d)) := by
      rw [eq_intCast]
      refine combinatorics_graph_le_lem_2904 hX _ (le_trans ?_ hP.2)
      exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd
    have hm : ArtinGaloisClosureNs X (b * (b * b)) (∏ i, v i ^ d i) := by
      have := card_prod_mem_lem_24 hH hX Finset.univ (fun i => v i ^ d i) (a := b * b)
        (fun i _ => core_arithmetic_prop_lem_3116 hH hX (abs_eq_lem_726 hH hX (core_arithmetic_eq_lem_15176 i) (d i)) (Nat.mul_le_mul_right b (IsPolyCoeffNatDegLePred6 d hd i)))
      refine core_arithmetic_prop_lem_3116 hH hX this ?_
      rw [Finset.card_univ]
      exact Nat.mul_le_mul_right _ hι
    exact schemes_curves_exists_lem_204 hH hX hc hm
  have := card_sum_mem_lem_26 hH hX _ _ h_abs_hyp_36
  refine core_arithmetic_prop_lem_3116 hH hX this ?_
  rw [IsMvpolyPolyCardLePred32]
  exact Nat.mul_le_mul hcard le_rfl

def combinatoricsGraphDef_50 (b : ℕ) : ℕ := IsFinrankLePred38 b + IsFinrankDetLePred b + IsMvpolyPolyCardLePred32 b

end WittSubspaceWeightNs6

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.CombinatoricsGraphHouseNs4

namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

theorem combinatorics_graph_le_lem_2676 : IsArtinGaloisEqPred1784 := by
  intro hS hH hM zmodDef_324
  refine ⟨CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50, fun G _ hG => ?_⟩
  intro X b s K _ 𝒟 hX hs hK
  have hle : ∀ {c : ℕ}, c ≤ CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 b → c ≤ G b := fun h => h.trans (hG b)
  refine ⟨fun f hf => ⟨CombinatoricsGraphHouseNs4.combinatorics_graph_eq_zero_lem_456 hX hf, fun i => ?_⟩, fun v core_arithmetic_eq_lem_15176 => ?_, fun ι _ v P hι core_arithmetic_eq_lem_15176 hP => ?_⟩
  · exact CombinatoricsGraphHouseNs4.core_arithmetic_prop_lem_3116 hH hX (CombinatoricsGraphHouseNs4.combinatorics_graph_prop_of_finrank_lem hH hS hM zmodDef_324 hX 𝒟 i hs hK hf)
      (hle (by unfold CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50; omega))
  · exact CombinatoricsGraphHouseNs4.core_arithmetic_prop_lem_3116 hH hX (CombinatoricsGraphHouseNs4.det_prop_of_finrank_lem hH hS hM zmodDef_324 hX 𝒟 hs hK v core_arithmetic_eq_lem_15176)
      (hle (by unfold CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50; omega))
  · exact CombinatoricsGraphHouseNs4.core_arithmetic_prop_lem_3116 hH hX (CombinatoricsGraphHouseNs4.combinatorics_graph_prop_of_mvpoly_poly_lem_146 hH hX v P hι core_arithmetic_eq_lem_15176 hP)
      (hle (by unfold CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50; omega))

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

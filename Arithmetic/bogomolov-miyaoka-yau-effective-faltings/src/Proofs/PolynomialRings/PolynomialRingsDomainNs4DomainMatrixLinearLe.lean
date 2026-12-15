import Proofs.PolynomialRings.PolynomialRingsDomainNs2DomainSuppCoeffSum
import Proofs.PolynomialRings.PolynomialRingsNs170MatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsNs528PolynomialRingsEq

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs4

open Arithmetic2.MilnorWood.PolynomialRingsNs482 Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs2

variable {R : Type} [CommRing R]

private lemma matrix_linear_le_lem_1900 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma matrix_linear_le_lem_178 {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma matrix_linear_le_lem_1782 {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, matrix_linear_le_lem_1900]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


def polynomial_rings_eq_of_mvpoly_poly_lem_1040 : PolynomialRingsNs232 R →ₐ[R] PolynomialRingsNs232 R := aeval ![MvPolynomial.X 0, 1, MvPolynomial.X 2]

lemma polynomial_rings_eq_lem_2890 (m : Fin 3 →₀ ℕ) (c : R) :
    polynomial_rings_eq_of_mvpoly_poly_lem_1040 (monomial m c) = monomial (Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2)) c := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1040, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, algebraMap_eq]
  rw [monomial_eq, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  simp [Finsupp.prod_single_index, mul_comm, mul_left_comm, mul_assoc]

lemma coeff_eq_lem_338 (F : PolynomialRingsNs232 R) (i k : ℕ) :
    suppCoeffSumDef_6 F i k = (polynomial_rings_eq_of_mvpoly_poly_lem_1040 F).coeff (Finsupp.single 0 i + Finsupp.single 2 k) := by
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, polynomial_rings_eq_lem_2890, coeff_sum, coeff_monomial, suppCoeffSumDef_6]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h2⟩
    rw [h0, h2]
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h2 := DFunLike.congr_fun h 2
    simp at h0 h2
    exact ⟨h0, h2⟩

lemma polynomial_rings_eq_lem_3612 (F F' : PolynomialRingsNs232 R) (i k : ℕ) : suppCoeffSumDef_6 (F + F') i k = suppCoeffSumDef_6 F i k + suppCoeffSumDef_6 F' i k := by
  simp [coeff_eq_lem_338]

lemma polynomial_rings_eq_lem_7212 (F F' : PolynomialRingsNs232 R) (i k : ℕ) : suppCoeffSumDef_6 (F - F') i k = suppCoeffSumDef_6 F i k - suppCoeffSumDef_6 F' i k := by
  simp [coeff_eq_lem_338]

lemma sum_mem_lem_1456 (a : R) (F : PolynomialRingsNs232 R) (i k : ℕ) : suppCoeffSumDef_6 (C a * F) i k = a * suppCoeffSumDef_6 F i k := by
  simp [coeff_eq_lem_338]

lemma sum_mem_lem_704 {ι : Type} (s : Finset ι) (F : ι → PolynomialRingsNs232 R) (i k : ℕ) :
    suppCoeffSumDef_6 (∑ x ∈ s, F x) i k = ∑ x ∈ s, suppCoeffSumDef_6 (F x) i k := by
  simp [coeff_eq_lem_338, coeff_sum]

lemma mvpoly_poly_le_lem_258 (p : ℕ) (F : PolynomialRingsNs232 R) (i k : ℕ) :
    suppCoeffSumDef_6 (MvPolynomial.X 0 ^ p * F) i k = if p ≤ i then suppCoeffSumDef_6 F (i - p) k else 0 := by
  rw [coeff_eq_lem_338, map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_1040, aeval_X]
  simp only [Matrix.cons_val_zero]
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  by_cases h : p ≤ i
  · rw [if_pos, if_pos h, one_mul, coeff_eq_lem_338]
    · congr 1
      ext a
      fin_cases a <;> simp [Finsupp.single_apply]
    · intro a
      fin_cases a <;> simp [Finsupp.single_apply, h]
  · rw [if_neg, if_neg h]
    intro hle
    have := hle 0
    simp at this
    exact h this

lemma polynomial_rings_eq_zero_lem_252 {H : PolynomialRingsNs232 R} {n : ℕ} (hH : H.IsHomogeneous n) {i k : ℕ}
    (h : n < i + k) : suppCoeffSumDef_6 H i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, h0, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := hH (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma mvpoly_poly_deg_lt_lem_2 {F : PolynomialRingsNs232 R} {δ : ℕ} (h : degreeOf 2 F < δ) (p : ℕ) :
    degreeOf 2 (MvPolynomial.X 0 ^ p * F) < δ := by
  refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_X_pow_of_ne p (by decide : (2 : Fin 3) ≠ 0), zero_add]
  exact h

lemma polynomial_rings_eq_zero_lem_198 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) :
    aeval X G = 0 := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  exact hρ.1

lemma polynomial_rings_lt_lem_184 [Nontrivial R] {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) :
    0 < δ := by
  by_contra h
  have hδ : δ = 0 := by omega
  have hG := hP.1
  rw [hδ, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hG
  have h1 := hP.2.2.1
  rw [hδ, Finsupp.single_zero] at h1
  have h0 := polynomial_rings_eq_zero_lem_198 hP
  rw [hG, h1, map_one, map_one] at h0
  exact one_ne_zero h0

lemma witt_subspace_prop_of_prime_spectrum_ideal_lem {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) (hδ : 0 < δ)
    (A : PolynomialRingsNs232 R) : ∃ PolynomialRingsNs498 : PolynomialRingsNs232 R, degreeOf 2 PolynomialRingsNs498 < δ ∧ aeval X PolynomialRingsNs498 = aeval X A := by
  obtain ⟨Q, PolynomialRingsNs498, -, IsPolyCoeffNatDegLePred6, hA⟩ := ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs1668.nat_deg_exists_of_matrix_det_lem hδ hP.1 hP.2.2.1
    (polynomial_rings_le_of_poly_lem (F := A) le_rfl)
  refine ⟨PolynomialRingsNs498, IsPolyCoeffNatDegLePred6, ?_⟩
  rw [← artin_galois_eq_of_mvpoly_poly_lem_270 hP.2.2.2.2.1 A.totalDegree A, hA, map_add, map_mul,
    polynomial_rings_eq_zero_lem_198 hP, zero_mul, zero_add]

lemma deg_lt_lem_44 {δ n : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X)
    (hδ : 0 < δ) {H : PolynomialRingsNs232 R} (hH : H.IsHomogeneous n) :
    ∃ H0 : PolynomialRingsNs232 R, H0.IsHomogeneous n ∧ degreeOf 2 H0 < δ ∧ aeval X H0 = aeval X H := by
  obtain ⟨Q, H0, h_ne_zero_hyp_280, IsPolyCoeffNatDegLePred6, hA⟩ := ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs1668.nat_deg_exists_of_matrix_det_lem hδ hP.1 hP.2.2.1 hH
  refine ⟨H0, h_ne_zero_hyp_280, IsPolyCoeffNatDegLePred6, ?_⟩
  rw [hA, map_add, map_mul, polynomial_rings_eq_zero_lem_198 hP, zero_mul, zero_add]

lemma polynomial_rings_eq_zero_of_deg_lem {D : Type} [CommRing D] [IsDomain D] (hK : IsMvpolyPolySumExistsPred2) {δ : ℕ}
    {G : PolynomialRingsNs232 D} {X : Fin 3 → D⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) {F : PolynomialRingsNs232 D} (hF : degreeOf 2 F < δ)
    {M n : ℕ} {a b : D⸨X⸩} (ha : a ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range) {H : PolynomialRingsNs232 D}
    (hH : H.IsHomogeneous n) (hb : b * X 0 ^ n = aeval X H) (h : (a + b) * X 0 ^ M = aeval X F)
    {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_step_hyp_31540 : j ≤ M) : suppCoeffSumDef_6 F (M - j) k = 0 := by
  have hδ := polynomial_rings_lt_lem_184 hP
  obtain ⟨A, hA⟩ := ha
  have hA' : aeval X A = a := hA
  subst hA'
  obtain ⟨PolynomialRingsNs498, h_step_hyp_55282, h_ne_zero_hyp_1368⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem hP hδ A
  obtain ⟨H0, h_ne_zero_hyp_280, h_step_hyp_50996, h_step_hyp_57830⟩ := deg_lt_lem_44 hP hδ hH
  set Φ := MvPolynomial.X 0 ^ n * F - MvPolynomial.X 0 ^ (M + n) * PolynomialRingsNs498 - MvPolynomial.X 0 ^ M * H0 with h_step_hyp_9482
  have hΦ : aeval X Φ = 0 := by
    simp only [h_step_hyp_9482, map_sub, map_mul, map_pow, aeval_X, h_ne_zero_hyp_1368, h_step_hyp_57830, ← h, ← hb]
    ring
  have IsPolyCoeffNatDegLePred6 : degreeOf 2 Φ < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (lt_of_le_of_lt (degreeOf_sub_le _ _ _)
      (max_lt (mvpoly_poly_deg_lt_lem_2 hF _) (mvpoly_poly_deg_lt_lem_2 h_step_hyp_55282 _))) (mvpoly_poly_deg_lt_lem_2 h_step_hyp_50996 _))
  have := polynomial_rings_eq_zero_of_deg_lem_4 hK hP IsPolyCoeffNatDegLePred6 hΦ (M - j + n) k
  rw [h_step_hyp_9482, polynomial_rings_eq_lem_7212, polynomial_rings_eq_lem_7212, mvpoly_poly_le_lem_258, mvpoly_poly_le_lem_258, mvpoly_poly_le_lem_258,
    if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
  split_ifs at this with hM
  · rw [polynomial_rings_eq_zero_lem_252 h_ne_zero_hyp_280 (by omega : n < M - j + n - M + k)] at this
    simpa using this
  · simpa using this


private lemma polynomial_rings_le_lem_414 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma polynomial_rings_le_lem_92 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma coeff_eq_zero_lem_130 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : PolynomialRingsNs232 R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have h_step_hyp_30152 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := matrix_linear_le_lem_178 (polynomial_rings_le_lem_92 hP) (n + 1)
    have h2 := matrix_linear_le_lem_1782 (polynomial_rings_le_lem_414 hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) h_step_hyp_30152)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def polynomialRingsDef_646 (X : Fin 3 → D⸨X⸩) (E : ℕ → PolynomialRingsNs232 D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma polynomial_rings_eq_lem_1020 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → PolynomialRingsNs232 D)
    (n : ℕ) : polynomialRingsDef_646 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [polynomialRingsDef_646, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma coeff_eq_lem_402 {δ : ℕ} {G : PolynomialRingsNs232 D} {X : Fin 3 → D⸨X⸩} (hP : IsCoeffExistsPred28 δ G X)
    {E : ℕ → PolynomialRingsNs232 D} (hE : IsDegExistsPred6 δ X E) (n m : ℕ) :
    (polynomialRingsDef_646 X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [polynomialRingsDef_646, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [coeff_eq_zero_lem_130 hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma polynomial_rings_mem_lem_316 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → PolynomialRingsNs232 D} (hE : IsDegExistsPred6 δ X E) (n : ℕ) :
    polynomialRingsDef_646 X E n * X 2 ^ (n + 1) ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : polynomialRingsDef_646 X E n * X 2 ^ (n + 1) = w := by
    rw [polynomialRingsDef_646, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw

theorem polynomial_rings_eq_zero_of_coeff_lem_4 (hB : PolynomialRingsNs634) (hK : IsMvpolyPolySumExistsPred2) {δ : ℕ} {G : PolynomialRingsNs232 D} {X : Fin 3 → D⸨X⸩}
    (hP : IsCoeffExistsPred28 δ G X) {E : ℕ → PolynomialRingsNs232 D} (hE : IsDegExistsPred6 δ X E) (c : ℕ →₀ D) {y : D⸨X⸩}
    (hy : y ∈ lin_indep_eq_lem X) (hc : ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    (c.sum fun n a => a • IsPolynomialRingsLePred156 δ E n) = 0 := by
  have hδ := polynomial_rings_lt_lem_184 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  have hreg : LinearRecurrenceNs X y := (((hB δ D G hP.1).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, h_le_hyp_5110⟩, ⟨N', H', h_lt_hyp_1960, h_step_hyp_11936⟩⟩ :=
    (ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs528.polynomial_rings_iff_of_coeff_lem (by rw [hs]; simp) (by rw [h1]; simp)
      (hz 0 le_rfl) y).mp hreg
  set L := c.support.sup id + δ + N + N' + 1 with hL
  have h_le_hyp_7124 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * polynomialRingsDef_646 X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have h_le_hyp_2188 : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← polynomial_rings_eq_lem_1020 hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := h_le_hyp_7124 n hn; omega, pow_add]
    ring
  have h_cont_hyp_88 : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, matrix_linear_le_lem_1900, HahnSeries.coeff_single_mul, sub_zero,
      coeff_eq_lem_402 hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  set v := y - W with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : ∀ i < 0, v.coeff i = 0 := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -((m + 1 : ℕ) : ℤ) := ⟨(-i - 1).toNat, by omega⟩
    rw [core_arithmetic_eq_lem_15176, HahnSeries.coeff_sub, hc, h_cont_hyp_88, sub_self]
  have h_mem_hyp_390 : ∀ i, X i ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hvs : v * X 0 ^ L ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range := by
    rw [core_arithmetic_eq_lem_15176, sub_mul, h_le_hyp_2188]
    refine Subalgebra.sub_mem _ ?_ ⟨F, rfl⟩
    rw [show L = N + (L - N) by omega, pow_add, ← mul_assoc, h_le_hyp_5110]
    exact Subalgebra.mul_mem _ ⟨H, rfl⟩ (Subalgebra.pow_mem _ (h_mem_hyp_390 0) _)
  have h_step_hyp_30824 : v * X 2 ^ L ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range := by
    rw [core_arithmetic_eq_lem_15176, sub_mul]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [show L = N' + (L - N') by omega, pow_add, ← mul_assoc, h_step_hyp_11936]
      exact Subalgebra.mul_mem _ ⟨H', rfl⟩ (Subalgebra.pow_mem _ (h_mem_hyp_390 2) _)
    · rw [hW, Finset.sum_mul]
      refine Subalgebra.sum_mem _ fun n hn => ?_
      rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := h_le_hyp_7124 n hn; omega, pow_add,
        ← mul_assoc (polynomialRingsDef_646 X E n)]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
        (polynomial_rings_mem_lem_316 hs hE n) (Subalgebra.pow_mem _ (h_mem_hyp_390 2) _))
  obtain ⟨h_finrank_le_hyp_44, ⟨u, hu, h_submodule_mem_hyp_8⟩, ⟨w, hw, h_step_hyp_55148⟩, ⟨t, ht, het⟩⟩ := hE (L - 1)
  rw [show L - 1 + 1 = L by omega] at h_submodule_mem_hyp_8 h_step_hyp_55148
  have h_mem_hyp_2832 := ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs170.polynomial_rings_prop_of_coeff_lem_6 hs h1 hz le_rfl ⟨E (L - 1), rfl⟩
    ⟨u, hu, h_submodule_mem_hyp_8⟩ ⟨w, hw, h_step_hyp_55148⟩ ⟨t, ht, het⟩ abs_sum_le_lem_246 hvs h_step_hyp_30824
  have h_le_hyp_9360 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : PolynomialRingsNs232 D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (mvpoly_poly_deg_lt_lem_2 (hE n).1 _)
  have hsum : (-v + y) * X 0 ^ L = aeval X F := by rw [← h_le_hyp_2188, core_arithmetic_eq_lem_15176]; ring
  have h_mem_hyp_1406 := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_lt_hyp_4 : j ≤ L) =>
    polynomial_rings_eq_zero_of_deg_lem hK hP h_le_hyp_9360 (Subalgebra.neg_mem _ h_mem_hyp_2832) hH h_le_hyp_5110 hsum hj hjk h_lt_hyp_4
  funext ι
  obtain ⟨⟨k, j⟩, hkj⟩ := absDef_100 δ ι
  have hmem := (absDef_100 δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply]
  have key : suppCoeffSumDef_6 F (L - (absDef_100 δ ι).1.2) (absDef_100 δ ι).1.1 =
      ∑ n ∈ c.support, (c n • IsPolynomialRingsLePred156 δ E n) ι := by
    rw [hF, sum_mem_lem_704]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := h_le_hyp_7124 n hn
    rw [sum_mem_lem_1456, mvpoly_poly_le_lem_258, Pi.smul_apply, smul_eq_mul, IsPolynomialRingsLePred156]
    congr 1
    by_cases hjn : (absDef_100 δ ι).1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key]
  exact h_mem_hyp_1406 hmem.2.1 hmem.2.2 (by omega)

end Domain

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs4

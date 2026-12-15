module
public import Proofs.CoreArithmetic.CoreArithmeticNs3454PolynomialRingsNs934

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial Corollaries.Curves IntermediateField

namespace ArtinGaloisModelNs

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

def matrixLinearDef_18 (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem artin_galois_eq_lem_6114 (p : k[X]) : algebraMap k⟮t⟯ K (matrixLinearDef_18 t p) = aeval t p := by
  rw [matrixLinearDef_18, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

theorem artin_galois_eq_lem_7906 (P : k[X][X]) :
    aeval y (P.map (matrixLinearDef_18 t)) = P.eval₂ (aeval t).toRingHom y := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext artin_galois_eq_lem_6114

theorem inj_prop_lem_54 (ht : Transcendental k t) : Function.Injective (matrixLinearDef_18 (k := k) t) := by
  intro p q h
  have := congrArg (algebraMap k⟮t⟯ K) h
  rw [artin_galois_eq_lem_6114, artin_galois_eq_lem_6114] at this
  exact (transcendental_iff_injective.mp ht) this

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) : aeval t p ≠ 0 := fun h =>
  hp ((transcendental_iff_injective.mp ht) (h.trans (map_zero _).symm))

theorem matrix_linear_eq_lem_48 (hM : IsModel G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem artin_galois_eq_lem_5068 (hM : IsModel G t y) : adjoin k⟮t⟯ {y} = ⊤ := by
  apply restrictScalars_injective k
  rw [adjoin_adjoin_left, restrictScalars_top, Set.singleton_union]
  exact hM.adjoin_eq

theorem nat_deg_le_of_finrank_lem (hM : IsModel G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := matrix_linear_eq_lem_48 hM
  rw [hM.natDegree_eq, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k⟮t⟯ y),
    artin_galois_eq_lem_5068 hM, IntermediateField.finrank_top']

theorem polynomial_rings_eq_zero_of_supp_lem (hM : IsModel G t y) {P : k[X][X]} (hP : P.natDegree < G.natDegree)
    (h0 : P.eval₂ (aeval t).toRingHom y = 0) : P = 0 := by
  have := matrix_linear_eq_lem_48 hM
  have hinj := inj_prop_lem_54 hM.transcendental
  have h1 : aeval y (P.map (matrixLinearDef_18 t)) = 0 := by rw [artin_galois_eq_lem_7906]; exact h0
  by_contra coeff_ne_zero_of_val_lem
  have hne' : P.map (matrixLinearDef_18 t) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr coeff_ne_zero_of_val_lem
  have := natDegree_le_of_dvd (minpoly.dvd _ _ h1) hne'
  rw [nat_deg_le_of_finrank_lem hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem witt_subspace_exists_lem_80 (p : k⟮t⟯[X]) :
    ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧ P.map (matrixLinearDef_18 t) = C (matrixLinearDef_18 t b) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P₁, b₁, hb₁, h₁⟩ := hp
    obtain ⟨P₂, b₂, hb₂, h₂⟩ := hq
    refine ⟨P₁ * C b₂ + P₂ * C b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, h₁, h₂, map_mul]
    ring
  | monomial m a =>
    by_cases ha : a = 0
    · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : K)).mp a.2
    have hs : aeval t s ≠ 0 := by
      intro h
      apply ha
      have : (a : K) = 0 := by rw [hrs, h, div_zero]
      exact_mod_cast this
    refine ⟨monomial m r, s, ?_, ?_⟩
    · rintro rfl
      simp at hs
    · rw [Polynomial.map_monomial, C_mul_monomial]
      congr 1
      apply (algebraMap k⟮t⟯ K).injective
      rw [map_mul, artin_galois_eq_lem_6114, artin_galois_eq_lem_6114, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem artin_galois_eq_lem_4666 (hM : IsModel G t y) (x : K) : ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧
    P.natDegree < G.natDegree ∧ P.eval₂ (aeval t).toRingHom y = aeval t b * x := by
  have := matrix_linear_eq_lem_48 hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := inj_prop_lem_54 hM.transcendental
  have hx : x ∈ Algebra.adjoin k⟮t⟯ {y} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    show x ∈ adjoin k⟮t⟯ {y}
    rw [artin_galois_eq_lem_5068 hM]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hm : (minpoly k⟮t⟯ y).Monic := minpoly.monic hint
  have hm1 : minpoly k⟮t⟯ y ≠ 1 := by
    intro h
    have := nat_deg_le_of_finrank_lem hM
    rw [h, natDegree_one] at this
    exact hM.natDegree_pos.ne this
  obtain ⟨P, b, hb, hP⟩ := witt_subspace_exists_lem_80 (p %ₘ minpoly k⟮t⟯ y)
  have hb' : matrixLinearDef_18 t b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  refine ⟨P, b, hb, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_C_mul hb', ← nat_deg_le_of_finrank_lem hM]
    exact natDegree_modByMonic_lt _ hm hm1
  · rw [← artin_galois_eq_lem_7906, hP, map_mul, aeval_C, aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _),
      artin_galois_eq_lem_6114]
    rfl

theorem mvpoly_poly_ne_zero_of_finrank_lem_2 (hM : IsModel G t y) {H : k[X][X]} (hH : H.eval₂ (aeval t).toRingHom y = 0) :
    ∃ (E : k[X]) (Q : k[X][X]), E ≠ 0 ∧ C E * H = G * Q := by
  have := matrix_linear_eq_lem_48 hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := inj_prop_lem_54 hM.transcendental
  set c := (G.map (matrixLinearDef_18 t)).leadingCoeff with hc
  have hG : G.map (matrixLinearDef_18 t) = C c * minpoly k⟮t⟯ y :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (minpoly.dvd _ _ (by rw [artin_galois_eq_lem_7906]; exact hM.root))
      (by rw [natDegree_map_eq_of_injective hinj, nat_deg_le_of_finrank_lem hM])
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, leadingCoeff_eq_zero, Polynomial.map_eq_zero_iff hinj]
    exact ne_zero_of_natDegree_gt hM.natDegree_pos
  obtain ⟨q, hq⟩ := minpoly.dvd k⟮t⟯ y (p := H.map (matrixLinearDef_18 t)) (by rw [artin_galois_eq_lem_7906]; exact hH)
  obtain ⟨Q, E, hE, hQ⟩ := witt_subspace_exists_lem_80 (C c⁻¹ * q)
  refine ⟨E, Q, hE, ?_⟩
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hQ, hq, hG]
  have : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
  linear_combination (-(C (matrixLinearDef_18 t E) * minpoly k⟮t⟯ y * q)) * this

end Model


section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

def IsMvpolyPolySuppLePred16 (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range (r + 1), C (C (μ.coeff i)) * P ^ i * C b ^ (r - i)

theorem artin_galois_eq_lem_9650 (f : R →+* S) (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) :
    (IsMvpolyPolySuppLePred16 μ P b r).map (mapRingHom f) = IsMvpolyPolySuppLePred16 (μ.map f) (P.map (mapRingHom f)) (b.map f) r := by
  simp [IsMvpolyPolySuppLePred16, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

def mvpolyPolyMatrixDef_126 (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) : R :=
  (P.coeff j).coeff i * b.coeff i₀ - (P.coeff 0).coeff i₀ * ((C b).coeff j).coeff i

theorem artin_galois_eq_lem_4574 (f : R →+* S) (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) :
    mvpolyPolyMatrixDef_126 (P.map (mapRingHom f)) (b.map f) j i i₀ = f (mvpolyPolyMatrixDef_126 P b j i i₀) := by
  simp only [mvpolyPolyMatrixDef_126, coeff_map, coeff_C, coe_mapRingHom, map_sub, map_mul]
  split_ifs <;> simp [coeff_map]

theorem coeff_eq_zero_lem_20 (c : R) (b : R[X]) (j i i₀ : ℕ) : mvpolyPolyMatrixDef_126 (C (C c * b)) b j i i₀ = 0 := by
  simp only [mvpolyPolyMatrixDef_126, coeff_C]
  split_ifs <;> simp
  ring

def sumDef_42 {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → R) : R[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1), C (C (c p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

theorem artin_galois_eq_lem_4500 {n : ℕ} (f : R →+* S) (c : Fin (n + 1) × Fin (n + 1) → R) :
    (sumDef_42 c).map (mapRingHom f) = sumDef_42 (fun p => f (c p)) := by
  simp [sumDef_42, Polynomial.map_sum]

theorem artin_galois_eq_of_coeff_nat_deg_lem_2 {n : ℕ} {G : R[X][X]} (hG : G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n) :
    sumDef_42 (mvpolyPolyDef_92 n G) = G := by
  ext j i
  have h_abs_hyp_36 : ∀ p : Fin (n + 1) × Fin (n + 1),
      ((C (C (mvpolyPolyDef_92 n G p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) : R[X][X]).coeff j).coeff i =
        if (p.2 : ℕ) = j ∧ (p.1 : ℕ) = i then (G.coeff j).coeff i else 0 := by
    intro p
    rw [coeff_mul_X_pow', ← C_mul, coeff_C]
    by_cases h2 : (p.2 : ℕ) = j
    · subst h2
      simp only [le_refl, ite_true, Nat.sub_self, C_mul_X_pow_eq_monomial, coeff_monomial, true_and, mvpolyPolyDef_92]
      split_ifs with h1 <;> simp_all
    · have coeff_ne_zero_of_val_lem : ¬ ((p.2 : ℕ) = j ∧ (p.1 : ℕ) = i) := fun h => h2 h.1
      simp only [coeff_ne_zero_of_val_lem, ite_false]
      split_ifs with h3 h4
      · exact absurd (by omega) h2
      · simp
      · rfl
  simp only [sumDef_42, finsetSum_coeff, h_abs_hyp_36]
  by_cases hj : j ≤ n
  · by_cases hi : i ≤ n
    · rw [Finset.sum_eq_single (⟨⟨i, by omega⟩, ⟨j, by omega⟩⟩ : Fin (n + 1) × Fin (n + 1))]
      · simp
      · rintro ⟨a, b⟩ _ coeff_ne_zero_of_val_lem
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) coeff_ne_zero_of_val_lem
      · simp
    · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt ((hG.2 j).trans_lt (by omega))]
      rintro ⟨a, b⟩ _
      rw [ite_eq_right_iff]
      rintro ⟨_, h2⟩
      have := a.isLt
      omega
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (hG.1.trans_lt (by omega)), coeff_zero]
    rintro ⟨a, b⟩ _
    rw [ite_eq_right_iff]
    rintro ⟨h1, _⟩
    have := b.isLt
    omega

def mvpolyPolyDef_422 [DecidableEq R] (P : R[X][X]) : Finset R := P.support.biUnion fun j => (P.coeff j).coeffs

theorem coeff_mem_of_mvpoly_poly_lem_26 [DecidableEq R] {P : R[X][X]} {j i : ℕ} (h : (P.coeff j).coeff i ≠ 0) :
    (P.coeff j).coeff i ∈ mvpolyPolyDef_422 P := by
  refine Finset.mem_biUnion.mpr ⟨j, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

theorem artin_galois_ne_zero_lem_810 [DecidableEq R] {P : R[X][X]} {z : R} (hz : z ∈ mvpolyPolyDef_422 P) : z ≠ 0 := by
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨i, hi, rfl⟩ := mem_coeffs_iff.mp hj
  exact mem_support_iff.mp hi

theorem convex_measure_prop_lem_20 (f : R →+* S) (p : S[X]) (h : ∀ i, p.coeff i ∈ Set.range f) : ∃ q : R[X], q.map f = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr h)

theorem artin_galois_eq_lem_8810 (f : R →+* S) (P : S[X][X]) (h : ∀ j i, (P.coeff j).coeff i ∈ Set.range f) :
    ∃ Q : R[X][X], Q.map (mapRingHom f) = P :=
  convex_measure_prop_lem_20 (mapRingHom f) P fun j => by
    obtain ⟨q, hq⟩ := convex_measure_prop_lem_20 f (P.coeff j) (h j)
    exact ⟨q, hq⟩

theorem artin_galois_ne_zero_of_coeff_lem [Nontrivial S] (f : R →+* S) {p : R[X]} {m : ℕ} (h : IsUnit (p.coeff m)) :
    p.map f ≠ 0 := fun h0 => (h.map f).ne_zero (by rw [← coeff_map, h0, coeff_zero])

end Algebra

section h_step_hyp_4684
variable {A k : Type} [CommRing A] [IsDomain A] [Field k] [Algebra A k] [IsFractionRing A k]

def artinGaloisDef_1110 (S : Finset k) : A :=
  ∏ z ∈ S, ((IsLocalization.sec (nonZeroDivisors A) z).1 * (IsLocalization.sec (nonZeroDivisors A) z).2)

theorem artin_galois_ne_zero_lem_724 {S : Finset k} (hS : ∀ z ∈ S, z ≠ 0) : artinGaloisDef_1110 (A := A) S ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun z hz => mul_ne_zero ?_ (nonZeroDivisors.coe_ne_zero _)
  intro h0
  have := IsLocalization.sec_spec (nonZeroDivisors A) z
  rw [h0, map_zero] at this
  have hs : algebraMap A k (IsLocalization.sec (nonZeroDivisors A) z).2 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsLocalization.sec (nonZeroDivisors A) z).2.prop
  exact mul_ne_zero (hS z hz) hs this

variable (S : Finset k) (hS : ∀ z ∈ S, z ≠ 0) (R : Type) [CommRing R] [Algebra A R]
  [IsLocalization.Away (artinGaloisDef_1110 (A := A) S) R] (h : IsUnit (algebraMap A k (artinGaloisDef_1110 S)))
include hS

theorem inj_eq_lem_8 : Function.Injective (IsLocalization.Away.lift (artinGaloisDef_1110 S) h : R →+* k) := by
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro a b
  rw [(IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors (artin_galois_ne_zero_lem_724 hS))).eq_iff,
    (IsFractionRing.injective A k).eq_iff]

omit hS in
theorem artin_galois_eq_lem_5034 {z : k} (hz : z ∈ S) :
    ∃ u : R, IsUnit u ∧ IsLocalization.Away.lift (artinGaloisDef_1110 S) h u = z := by
  set a := (IsLocalization.sec (nonZeroDivisors A) z).1
  set s := (IsLocalization.sec (nonZeroDivisors A) z).2
  have hdvd : a * (s : A) ∣ artinGaloisDef_1110 S := Finset.dvd_prod_of_mem _ hz
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := R) (artinGaloisDef_1110 (A := A) S)
  have ha : IsUnit (algebraMap A R a) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_right a _).trans hdvd)) hunit
  have hs : IsUnit (algebraMap A R s) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_left _ a).trans hdvd)) hunit
  refine ⟨algebraMap A R a * ↑hs.unit⁻¹, ha.mul (Units.isUnit _), ?_⟩
  rw [map_mul, map_units_inv, IsUnit.unit_spec, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    ← IsLocalization.sec_spec (nonZeroDivisors A) z, mul_inv_cancel_right₀]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.prop

theorem artin_galois_eq_lem_10406 {u : R} (hu : IsLocalization.Away.lift (artinGaloisDef_1110 S) h u ∈ S) : IsUnit u := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, hvu⟩ := artin_galois_eq_lem_5034 S R h hu
  rwa [← inj_eq_lem_8 S hS R h hvu]

end h_step_hyp_4684

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1354 {k K : Type} [Field k] [Field K] [Algebra k K] (μ : k[X]) (P : k[X][X]) (b : k[X]) {r : ℕ}
    (hr : μ.natDegree ≤ r) {t y x : K} (hx : P.eval₂ (aeval t).toRingHom y = aeval t b * x) :
    (IsMvpolyPolySuppLePred16 μ P b r).eval₂ (aeval t).toRingHom y = aeval t b ^ r * aeval x μ := by
  rw [aeval_eq_sum_range' (n := r + 1) (by omega) x, Finset.mul_sum]
  simp only [IsMvpolyPolySuppLePred16, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_C, hx]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ : ∃ m, r = i + m := ⟨r - i, by simp at hi; omega⟩
  rw [Nat.add_sub_cancel_left, Algebra.smul_def]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
  ring

theorem nat_deg_exists_lem_24 {k : Type} [Field k] {P : k[X][X]} {b : k[X]} (hb : b ≠ 0)
    (h : ∀ c, P ≠ C (C c * b)) : ∃ j i, mvpolyPolyMatrixDef_126 P b j i b.natDegree ≠ 0 := by
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  have hi₀ : b.coeff b.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hb
  apply h ((P.coeff 0).coeff b.natDegree / b.coeff b.natDegree)
  ext j i
  have key := core_arithmetic_eq_lem_7230 j i
  rw [mvpolyPolyMatrixDef_126, sub_eq_zero] at key
  have hC : ∀ c : k, (C (C c * b)).coeff j = C c * (C b).coeff j := by
    intro c
    simp only [coeff_C]
    split_ifs <;> simp
  rw [hC, coeff_C_mul, div_mul_eq_mul_div, eq_div_iff hi₀]
  exact key

end ArtinGaloisModelNs

open ArtinGaloisModelNs in
theorem artin_galois_exists_lem_1024 : ArtinGaloisModelNs := by
  classical
  intro n ℘ _ K _ _ t y hM hnc
  obtain ⟨x, h_eq_hyp_1800, h_step_hyp_31132⟩ : ∃ x : K, IsAlgebraic (MvpolyPolyStruct124 ℘) x ∧ ∀ c, algebraMap _ K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, matrix_linear_eq_lem_48 hM⟩, hcon⟩
  obtain ⟨μ, hμ0, h_step_hyp_19850⟩ := h_eq_hyp_1800
  obtain ⟨P, b, polynomial_rings_eq_lem_496, hPdeg, hPx⟩ := artin_galois_eq_lem_4666 hM x
  obtain ⟨E, Q, h_step_hyp_4904, h_le_hyp_1350⟩ := mvpoly_poly_ne_zero_of_finrank_lem_2 hM (H := IsMvpolyPolySuppLePred16 μ P b μ.natDegree)
    (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1354 μ P b le_rfl hPx, h_step_hyp_19850, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply h_step_hyp_31132 c
    have hb' := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hM.transcendental polynomial_rings_eq_lem_496
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := nat_deg_exists_lem_24 polynomial_rings_eq_lem_496 hPb
  set G₀ := mvpolyPolyIdealDef_10 ℘ with hG₀
  set d := G₀.natDegree
  have hlc : (G₀.coeff d).coeff (G₀.coeff d).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hM.natDegree_pos))
  set S : Finset (MvpolyPolyStruct124 ℘) := mvpolyPolyDef_422 P ∪ mvpolyPolyDef_422 (C b) ∪ mvpolyPolyDef_422 (C μ) ∪ mvpolyPolyDef_422 (C E) ∪
    mvpolyPolyDef_422 Q ∪ {mvpolyPolyMatrixDef_126 P b j i b.natDegree, (G₀.coeff d).coeff (G₀.coeff d).natDegree} with h_step_hyp_29150
  have hS : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    simp only [h_step_hyp_29150, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (((((h | h) | h) | h) | h) | h | h)
    all_goals first
      | exact artin_galois_ne_zero_lem_810 h
      | (subst h; assumption)
  have core_arithmetic_eq_zero_lem_46 := artin_galois_ne_zero_lem_724 (A := MvpolyPolyStruct360 n ⧸ ℘) hS
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S)
  refine ⟨f, fun h_step_hyp_7484 => core_arithmetic_eq_zero_lem_46 ?_, ?_⟩
  · rw [← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_step_hyp_7484
  have h_step_hyp_39322 : IsUnit (algebraMap (MvpolyPolyStruct360 n ⧸ ℘) (MvpolyPolyStruct124 ℘) (artinGaloisDef_1110 S)) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr core_arithmetic_eq_zero_lem_46).isUnit
  have h_inj_hyp_116 := inj_eq_lem_8 S hS (Localization.Away (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S)) h_step_hyp_39322
  have hrange := fun {z : MvpolyPolyStruct124 ℘} (hz : z ∈ S) =>
    artin_galois_eq_lem_5034 S (Localization.Away (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S)) h_step_hyp_39322 hz
  have hU := fun {u : Localization.Away (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S)} (hu : _ ∈ S) =>
    artin_galois_eq_lem_10406 S hS (Localization.Away (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S)) h_step_hyp_39322 (u := u) hu
  have h_step_hyp_30568 := IsLocalization.Away.lift_eq (S := Localization.Away (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S))
    (artinGaloisDef_1110 S) h_step_hyp_39322
  set ι := IsLocalization.Away.lift (S := Localization.Away (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S))
    (artinGaloisDef_1110 S) h_step_hyp_39322
  have norm_le_lem_480 : ∀ T : (MvpolyPolyStruct124 ℘)[X][X], mvpolyPolyDef_422 T ⊆ S → ∀ j i, (T.coeff j).coeff i ∈ Set.range ι := by
    intro T hT j i
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · obtain ⟨u, -, hu⟩ := hrange (hT (coeff_mem_of_mvpoly_poly_lem_26 h0))
      exact ⟨u, hu⟩
  have hr1 : ∀ p : (MvpolyPolyStruct124 ℘)[X], mvpolyPolyDef_422 (C p) ⊆ S → ∀ i, p.coeff i ∈ Set.range ι := by
    intro p hp i
    simpa using norm_le_lem_480 (C p) hp 0 i
  have h_subset_hyp_222 : mvpolyPolyDef_422 P ⊆ S := fun z hz => by simp [h_step_hyp_29150, hz]
  have h_step_hyp_28490 : mvpolyPolyDef_422 (C b) ⊆ S := fun z hz => by simp [h_step_hyp_29150, hz]
  have h_step_hyp_24598 : mvpolyPolyDef_422 (C μ) ⊆ S := fun z hz => by simp [h_step_hyp_29150, hz]
  have h_step_hyp_54346 : mvpolyPolyDef_422 (C E) ⊆ S := fun z hz => by simp [h_step_hyp_29150, hz]
  have h_subset_hyp_214 : mvpolyPolyDef_422 Q ⊆ S := fun z hz => by simp [h_step_hyp_29150, hz]
  obtain ⟨P', hP'⟩ := artin_galois_eq_lem_8810 ι P (norm_le_lem_480 P h_subset_hyp_222)
  obtain ⟨Q', hQ'⟩ := artin_galois_eq_lem_8810 ι Q (norm_le_lem_480 Q h_subset_hyp_214)
  obtain ⟨b', hb'⟩ := convex_measure_prop_lem_20 ι b (hr1 b h_step_hyp_28490)
  obtain ⟨μ', hμ'⟩ := convex_measure_prop_lem_20 ι μ (hr1 μ h_step_hyp_24598)
  obtain ⟨E', h_exp_le_hyp_114⟩ := convex_measure_prop_lem_20 ι E (hr1 E h_step_hyp_54346)
  obtain ⟨G', h_step_hyp_41718⟩ : ∃ G' : (Localization.Away (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S))[X][X],
      G' = sumDef_42 (fun p => algebraMap (MvpolyPolyStruct360 n ⧸ ℘) _ (Ideal.Quotient.mk ℘ (MvPolynomial.X p))) := ⟨_, rfl⟩
  have hG' : G'.map (mapRingHom ι) = G₀ := by
    rw [h_step_hyp_41718, artin_galois_eq_lem_4500, hG₀, mvpolyPolyIdealDef_10, sumDef_42]
    simp only [h_step_hyp_30568]
  have h_inj_hyp_176 : Function.Injective (Polynomial.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ h_inj_hyp_116)
  have coreArithmeticDef_2274 : C E' * IsMvpolyPolySuppLePred16 μ' P' b' μ.natDegree = G' * Q' := by
    apply h_inj_hyp_176
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, artin_galois_eq_lem_9650, coe_mapRingHom, h_exp_le_hyp_114, hμ', hP', hb', hG', hQ',
      h_le_hyp_1350]
  have hUp : ∀ (p' : (Localization.Away (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S))[X]) (p : (MvpolyPolyStruct124 ℘)[X]),
      p'.map ι = p → p ≠ 0 → mvpolyPolyDef_422 (C p) ⊆ S → IsUnit (p'.coeff p.natDegree) := by
    rintro p' p rfl hp hsub
    apply hU
    rw [← coeff_map]
    have hmem := coeff_mem_of_mvpoly_poly_lem_26 (P := C (p'.map ι)) (j := 0) (i := (p'.map ι).natDegree)
      (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
    rw [coeff_C_zero] at hmem
    exact hsub hmem
  have h_le_hyp_642 := hUp E' E h_exp_le_hyp_114 h_step_hyp_4904 h_step_hyp_54346
  have h_subset_hyp_30 := hUp b' b hb' polynomial_rings_eq_lem_496 h_step_hyp_28490
  have hμU := hUp μ' μ hμ' hμ0 h_step_hyp_24598
  have h_mem_hyp_2694 : IsUnit (mvpolyPolyMatrixDef_126 P' b' j i b.natDegree) := by
    apply hU
    rw [← artin_galois_eq_lem_4574, hP', hb']
    simp [h_step_hyp_29150]
  have h_step_hyp_32068 : IsUnit ((G'.coeff d).coeff (G₀.coeff d).natDegree) := by
    apply hU
    rw [show ι ((G'.coeff d).coeff (G₀.coeff d).natDegree) =
      ((G'.map (mapRingHom ι)).coeff d).coeff (G₀.coeff d).natDegree by simp [coeff_map], hG']
    simp [h_step_hyp_29150]
  intro F _ _ K' _ _ G t' y' h_mem_hyp_2010 hM' IsPolyCoeffNatDegLePred6 h_eq_hyp_5870
  let φ : MvpolyPolyStruct360 n ⧸ ℘ →+* F :=
    Ideal.Quotient.lift ℘ (MvPolynomial.aeval (mvpolyPolyDef_92 n G)).toRingHom (fun p hp => h_eq_hyp_5870.1 p hp)
  have hφ : ∀ p, φ (Ideal.Quotient.mk ℘ p) = MvPolynomial.aeval (mvpolyPolyDef_92 n G) p := fun p => rfl
  have h_ne_zero_hyp_570 : IsUnit (φ (artinGaloisDef_1110 S)) := by
    rw [← hf, hφ]
    exact h_eq_hyp_5870.2.isUnit
  have h_step_hyp_58592 := IsLocalization.Away.lift_eq (S := Localization.Away (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S))
    (artinGaloisDef_1110 S) h_ne_zero_hyp_570
  set ψ := IsLocalization.Away.lift (S := Localization.Away (artinGaloisDef_1110 (A := MvpolyPolyStruct360 n ⧸ ℘) S))
    (artinGaloisDef_1110 S) h_ne_zero_hyp_570
  have h_eq_hyp_9400 : G'.map (mapRingHom ψ) = G := by
    rw [h_step_hyp_41718, artin_galois_eq_lem_4500]
    conv_rhs => rw [← artin_galois_eq_of_coeff_nat_deg_lem_2 (G := G) IsPolyCoeffNatDegLePred6]
    congr 1
    funext p
    rw [h_step_hyp_58592, hφ, MvPolynomial.aeval_X]
  have h_eq_hyp_7670 : G.coeff d ≠ 0 := by
    intro h0
    apply (h_step_hyp_32068.map ψ).ne_zero
    rw [← coeff_map, ← coe_mapRingHom, ← coeff_map, h_eq_hyp_9400, h0, coeff_zero]
  have h_step_hyp_40814 : C (E'.map ψ) * IsMvpolyPolySuppLePred16 (μ'.map ψ) (P'.map (mapRingHom ψ)) (b'.map ψ) μ.natDegree =
      G * Q'.map (mapRingHom ψ) := by
    have := congrArg (Polynomial.map (mapRingHom ψ)) coreArithmeticDef_2274
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, artin_galois_eq_lem_9650, h_eq_hyp_9400, coe_mapRingHom] at this
  have h_eq_hyp_6106 := artin_galois_ne_zero_of_coeff_lem ψ h_le_hyp_642
  have h_eq_hyp_1580 := artin_galois_ne_zero_of_coeff_lem ψ h_subset_hyp_30
  have h_eq_hyp_1856 := artin_galois_ne_zero_of_coeff_lem ψ hμU
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') h_step_hyp_40814
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have hbt := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hM'.transcendental h_eq_hyp_1580
  set x' := (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map ψ)
  have hx' : (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map ψ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have h_nat_deg_le_hyp_8 : (μ'.map ψ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective h_inj_hyp_116])
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1354 _ _ _ h_nat_deg_le_hyp_8 hx'] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval x' (μ'.map ψ) = 0 := by
    rcases mul_eq_zero.mp matrix_linear_eq_of_mvpoly_poly_lem_12 with h | h
    · exact absurd h (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hM'.transcendental h_eq_hyp_6106)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := h_mem_hyp_2010.2 x' ⟨μ'.map ψ, h_eq_hyp_1856, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have witt_subspace_eq_zero_lem_174 : P'.map (mapRingHom ψ) - C (C c * b'.map ψ) = 0 := by
    apply polynomial_rings_eq_zero_of_supp_lem hM'
    · calc (P'.map (mapRingHom ψ) - C (C c * b'.map ψ)).natDegree
          ≤ max (P'.map (mapRingHom ψ)).natDegree (C (C c * b'.map ψ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom ψ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective (Polynomial.map_injective _ h_inj_hyp_116)]
        _ < d := hPdeg
        _ ≤ G.natDegree := le_natDegree_of_ne_zero h_eq_hyp_7670
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  apply (h_mem_hyp_2694.map ψ).ne_zero
  rw [← artin_galois_eq_lem_4574, sub_eq_zero.mp witt_subspace_eq_zero_lem_174, coeff_eq_zero_lem_20]

end Arithmetic2.CoreArithmeticNs3454

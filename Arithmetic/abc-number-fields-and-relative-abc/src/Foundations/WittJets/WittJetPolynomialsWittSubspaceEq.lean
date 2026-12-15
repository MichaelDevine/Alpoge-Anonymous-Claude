module
public import Foundations.WittJets.WittJetPolynomialsWittPolynomialRingsNs1934

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace PolynomialRingsNs590
theorem witt_subspace_eq_lem_186 {M : Type*} [AddCommMonoid M] (u : σ → M) (v : σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem mvpoly_poly_supp_eq_zero_lem_12 {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1124 {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha
end PolynomialRingsNs590

open PolynomialRingsNs590

theorem PolynomialRingsNs1934.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : PolynomialRingsNs1934 w N P) (hN : N ≤ N') : PolynomialRingsNs1934 w N' P :=
  fun a ha => (h a ha).trans hN
theorem PolynomialRingsNs1090.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : PolynomialRingsNs1090 w s P) (hs : s' ≤ s) : PolynomialRingsNs1090 w s' P :=
  fun a ha => hs.trans (h a ha)
theorem PolynomialRingsNs1934.mvpoly_poly_eq_lem_20 (N : ℕ) : PolynomialRingsNs1934 w N (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem PolynomialRingsNs1090.mvpoly_poly_eq_lem_20 (s : ℕ) : PolynomialRingsNs1090 w s (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem PolynomialRingsNs1090.IsWittSubspaceLePred2 (P : MvPolynomial σ R) : PolynomialRingsNs1090 w 0 P := fun _ _ => Nat.zero_le _
theorem PolynomialRingsNs1934.C (N : ℕ) (c : R) : PolynomialRingsNs1934 w N (C c : MvPolynomial σ R) := fun a ha => by
  rw [mvpoly_poly_supp_eq_zero_lem_12 ha]; simp
theorem PolynomialRingsNs1934.add {N : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialRingsNs1934 w N P) (h' : PolynomialRingsNs1934 w N Q) : PolynomialRingsNs1934 w N (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem PolynomialRingsNs1090.add {s : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialRingsNs1090 w s P) (h' : PolynomialRingsNs1090 w s Q) : PolynomialRingsNs1090 w s (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem PolynomialRingsNs1934.mvpoly_poly_eq_lem_14 {N : ℕ} {P : MvPolynomial σ R} (h : PolynomialRingsNs1934 w N P) : PolynomialRingsNs1934 w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem PolynomialRingsNs1090.mvpoly_poly_eq_lem_14 {s : ℕ} {P : MvPolynomial σ R} (h : PolynomialRingsNs1090 w s P) : PolynomialRingsNs1090 w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem PolynomialRingsNs1934.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : PolynomialRingsNs1934 w N P) : PolynomialRingsNs1934 w N (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem PolynomialRingsNs1090.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : PolynomialRingsNs1090 w s P) : PolynomialRingsNs1090 w s (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem PolynomialRingsNs1934.core_arithmetic_prop_lem_8 {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, PolynomialRingsNs1934 w N (P i)) : PolynomialRingsNs1934 w N (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using PolynomialRingsNs1934.mvpoly_poly_eq_lem_20 N
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem PolynomialRingsNs1090.core_arithmetic_prop_lem_8 {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, PolynomialRingsNs1090 w s (P i)) : PolynomialRingsNs1090 w s (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using PolynomialRingsNs1090.mvpoly_poly_eq_lem_20 s
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem PolynomialRingsNs1934.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialRingsNs1934 w N P) (h' : PolynomialRingsNs1934 w N' Q) :
    PolynomialRingsNs1934 w (N + N') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem PolynomialRingsNs1090.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialRingsNs1090 w s P) (h' : PolynomialRingsNs1090 w s' Q) :
    PolynomialRingsNs1090 w (s + s') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem PolynomialRingsNs1934.sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, PolynomialRingsNs1934 w (N i) (P i)) : PolynomialRingsNs1934 w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (PolynomialRingsNs1934.C (w := w) 0 (1 : R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem PolynomialRingsNs1090.sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, PolynomialRingsNs1090 w (s i) (P i)) : PolynomialRingsNs1090 w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (PolynomialRingsNs1090.IsWittSubspaceLePred2 (w := w) (1 : MvPolynomial σ R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem mvpoly_poly_iff_lem_134 (N : ℕ) (P : MvPolynomial σ R) : PolynomialRingsNs1934 w N P ↔ weightedTotalDegree w P ≤ N := by
  simp [PolynomialRingsNs1934, weightedTotalDegree, Finset.sup_le_iff]

namespace PolynomialRingsNs590
variable (w) in
def IsAbsMvpolyPolyEqZeroPred : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem poly_eq_lem_172 (a : σ →₀ ℕ) (c : R) :
    IsAbsMvpolyPolyEqZeroPred w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  classical
  rw [IsAbsMvpolyPolyEqZeroPred, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, algebraMap_eq, smul_eq_mul]
  rw [mul_assoc]; congr 3
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

theorem coeff_eq_of_mvpoly_poly_lem_124 (P : MvPolynomial σ R) (j : ℕ) :
    (IsAbsMvpolyPolyEqZeroPred w P).coeff j = weightedHomogeneousComponent w j P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, weightedHomogeneousComponent_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [poly_eq_lem_172, Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight w a = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_240 {P : MvPolynomial σ R} (h : IsAbsMvpolyPolyEqZeroPred w P = 0) : P = 0 := by
  classical
  ext a
  have h1 := congrArg (fun q => q.coeff (Finsupp.weight w a)) h
  simp only [coeff_eq_of_mvpoly_poly_lem_124, Polynomial.coeff_zero] at h1
  have := coeff_eq_of_mvpoly_poly_lem_290 a h1
  simpa [coeff_weightedHomogeneousComponent] using this

theorem nat_deg_eq_of_mvpoly_poly_lem_20 {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (IsAbsMvpolyPolyEqZeroPred w P).natDegree = weightedTotalDegree w P := by
  classical
  have coeff_ne_zero_of_val_lem : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image P.support (Finsupp.weight w) coeff_ne_zero_of_val_lem
  have htop : weightedTotalDegree w P = Finsupp.weight w a :=
    le_antisymm (Finset.sup_le hmax) (le_weightedTotalDegree w ha)
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_eq_of_mvpoly_poly_lem_124]
    exact weightedHomogeneousComponent_eq_zero _ _ hj
  · rw [coeff_eq_of_mvpoly_poly_lem_124, htop]
    intro h0
    have := coeff_eq_of_mvpoly_poly_lem_290 a h0
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

theorem poly_iff_of_mvpoly_lem_2 (s : ℕ) (P : MvPolynomial σ R) :
    PolynomialRingsNs1090 w s P ↔ Polynomial.X ^ s ∣ IsAbsMvpolyPolyEqZeroPred w P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h d hd
    rw [coeff_eq_of_mvpoly_poly_lem_124]
    apply weightedHomogeneousComponent_eq_zero'
    intro a ha hw
    have := h a ha
    omega
  · intro h a ha
    by_contra hlt
    push_neg at hlt
    have h2 := h _ hlt
    rw [coeff_eq_of_mvpoly_poly_lem_124] at h2
    have := coeff_eq_of_mvpoly_poly_lem_290 a h2
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

open Classical in
theorem supp_iff_of_mvpoly_poly_lem_12 (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ PolynomialRingsNs1934 (fun v => if v ∈ t then 0 else 1) 0 P := by
  rw [mem_supported]
  constructor
  · intro h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro v core_arithmetic_eq_lem_15176
    have : v ∈ t := h (Finset.mem_coe.2 ((mem_vars v).2 ⟨a, ha, core_arithmetic_eq_lem_15176⟩))
    simp [this]
  · intro h v core_arithmetic_eq_lem_15176
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 (Finset.mem_coe.1 core_arithmetic_eq_lem_15176)
    by_contra hvt
    have h1 := h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h1
    have h2 := h1 v hva
    simp [hvt] at h2
    exact (Finsupp.mem_support_iff.1 hva) h2
end PolynomialRingsNs590

theorem polynomial_rings_eq_of_mvpoly_poly_lem_196 [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  rw [← nat_deg_eq_of_mvpoly_poly_lem_20 (mul_ne_zero hP hQ), ← nat_deg_eq_of_mvpoly_poly_lem_20 hP, ← nat_deg_eq_of_mvpoly_poly_lem_20 hQ, map_mul]
  exact Polynomial.natDegree_mul (fun h => hP (polynomial_rings_eq_zero_of_mvpoly_poly_lem_240 h)) (fun h => hQ (polynomial_rings_eq_zero_of_mvpoly_poly_lem_240 h))
theorem PolynomialRingsNs1934.polynomial_rings_eq_lem_88 [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialRingsNs1934 w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : PolynomialRingsNs1934 w N Q := by
  obtain ⟨S, rfl⟩ := hd
  have hQ : Q ≠ 0 := left_ne_zero_of_mul hP
  have hS : S ≠ 0 := right_ne_zero_of_mul hP
  rw [mvpoly_poly_iff_lem_134] at h ⊢
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_196 hQ hS] at h
  omega
theorem PolynomialRingsNs1090.polynomial_rings_eq_lem_18 [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : PolynomialRingsNs1090 w s (U * P))
    (hU : constantCoeff U ≠ 0) : PolynomialRingsNs1090 w s P := by
  rw [poly_iff_of_mvpoly_lem_2] at h ⊢
  rw [map_mul] at h
  refine Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X s ?_ h
  rw [Polynomial.X_dvd_iff, coeff_eq_of_mvpoly_poly_lem_124]
  intro h0
  have := coeff_eq_of_mvpoly_poly_lem_290 0 h0
  apply hU
  simpa [constantCoeff_eq, coeff_weightedHomogeneousComponent] using this
theorem supp_mem_of_mvpoly_poly_lem_2 [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [supp_iff_of_mvpoly_poly_lem_12] at h ⊢
  exact h.polynomial_rings_eq_lem_88 hP hd

def mvpolyPolyDef_300 (R : Type*) [CommRing R] (u : σ → ℤ) : FilteredRingGrading (MvPolynomial σ R) where
  F x := { carrier := {P | ∀ a ∈ P.support, Finsupp.weight u a ≤ x}
           zero_mem' := fun a ha => by simp at ha
           add_mem' := fun {P Q} hP hQ a ha => by
             classical
             rcases Finset.mem_union.mp (support_add ha) with h | h
             exacts [hP a h, hQ a h]
           neg_mem' := fun {P} hP a ha => hP a (by simpa using ha) }
  one := by
    show ∀ a ∈ (1 : MvPolynomial σ R).support, Finsupp.weight u a ≤ 0
    intro a ha
    rw [← C_1] at ha
    rw [mvpoly_poly_supp_eq_zero_lem_12 ha]; simp
  mul := by
    intro x y a b ha hb
    show ∀ c ∈ (a * b).support, Finsupp.weight u c ≤ x + y
    classical
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul a b hc)
    rw [map_add]; exact add_le_add (ha d hd) (hb e he)
theorem supp_iff_of_mvpoly_poly_lem_8 {u : σ → ℤ} {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ (mvpolyPolyDef_300 R u).F x ↔ ∀ a ∈ P.support, Finsupp.weight u a ≤ x := Iff.rfl
theorem mono_mem_lem_14 (u : σ → ℤ) : Monotone (mvpolyPolyDef_300 R u).F := fun x y hxy P hP =>
  supp_iff_of_mvpoly_poly_lem_8.2 fun a ha => (supp_iff_of_mvpoly_poly_lem_8.1 hP a ha).trans hxy
theorem polynomial_rings_mem_lem_514 (u : σ → ℤ) (c : R) : C c ∈ (mvpolyPolyDef_300 R u).F 0 :=
  supp_iff_of_mvpoly_poly_lem_8.2 fun a ha => by rw [mvpoly_poly_supp_eq_zero_lem_12 ha]; simp
theorem polynomial_rings_mem_lem_580 (u : σ → ℤ) (v : σ) : X v ∈ (mvpolyPolyDef_300 R u).F (u v) :=
  supp_iff_of_mvpoly_poly_lem_8.2 fun a ha => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1124 ha, witt_subspace_eq_lem_186]
theorem supp_sum_mem_lem_52 (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul]
theorem polynomial_rings_iff_of_mvpoly_poly_lem_46 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvpolyPolyDef_300 R fun v => (w v : ℤ)).F N ↔ PolynomialRingsNs1934 w N P := by
  rw [supp_iff_of_mvpoly_poly_lem_8]
  refine forall₂_congr fun a _ => ?_
  rw [supp_sum_mem_lem_52, Nat.cast_le]
theorem polynomial_rings_iff_of_mvpoly_poly_lem_128 {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvpolyPolyDef_300 R fun v => -(w v : ℤ)).F (-s) ↔ PolynomialRingsNs1090 w s P := by
  rw [supp_iff_of_mvpoly_poly_lem_8]
  refine forall₂_congr fun a _ => ?_
  have : Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
    rw [← supp_sum_mem_lem_52]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [this, neg_le_neg_iff, Nat.cast_le]

theorem FilteredRingGrading.pow {S : Type*} [CommRing S] (Φ : FilteredRingGrading S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih =>
    have := Φ.mul ih h
    rw [pow_succ]
    convert this using 2
    push_cast; ring
theorem FilteredRingGrading.sum_prod_mem_of_mvpoly_poly_lem {S ι : Type*} [CommRing S] (Φ : FilteredRingGrading S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem FilteredRingGrading.combinatorics_graph_eq_lem_22 {S : Type*} [CommRing S] (Φ : FilteredRingGrading S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  rw [← zsmul_one]
  exact AddSubgroup.zsmul_mem _ Φ.one c

namespace PolynomialRingsNs590
theorem FilteredRingGrading.term {S : Type*} [CommRing S] [Algebra R S] (Φ : FilteredRingGrading S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (Finsupp.weight u a) := by
  have h2 : ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (∑ i ∈ a.support, (a i : ℤ) * u i) :=
    WittJetPolynomials.FilteredRingGrading.sum_prod_mem_of_mvpoly_poly_lem Φ fun i hi => WittJetPolynomials.FilteredRingGrading.pow Φ (hg i ((mem_vars i).2 ⟨a, ha, hi⟩)) (a i)
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) h2
  rw [zero_add] at this
  convert this using 2
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
end PolynomialRingsNs590

theorem FilteredRingGrading.mvpoly_poly_supp_eq_lem {S : Type*} [CommRing S] [Algebra R S] (Φ : FilteredRingGrading S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hP a ha]
  exact PolynomialRingsNs590.FilteredRingGrading.term Φ hR u g P hg a ha
theorem FilteredRingGrading.mvpoly_poly_supp_le_lem_80 {S : Type*} [CommRing S] [Algebra R S] (Φ : FilteredRingGrading S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  exact hm (hP a ha) (PolynomialRingsNs590.FilteredRingGrading.term Φ hR u g P hg a ha)

end WittJetPolynomials

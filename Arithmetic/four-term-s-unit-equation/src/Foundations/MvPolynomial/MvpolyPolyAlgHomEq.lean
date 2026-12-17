module
public import Foundations.WittVector.WittMvpolyPoly3

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace MvpolyPolyNs22
theorem finsupp_eq_lem_10 {M : Type*} [AddCommMonoid M] (u : σ → M) (v : σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem eq_zero_of_mvpoly_lem_23 {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha

theorem finsupp_eq_of_mvpoly_lem_2 {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha
end MvpolyPolyNs22

open MvpolyPolyNs22

theorem AuxNs5760.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : AuxNs5760 w N P) (hN : N ≤ N') : AuxNs5760 w N' P :=
  fun a ha => (h a ha).trans hN
theorem AuxNs3256.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : AuxNs3256 w s P) (hs : s' ≤ s) : AuxNs3256 w s' P :=
  fun a ha => hs.trans (h a ha)
theorem AuxNs5760.aux_sym_256 (N : ℕ) : AuxNs5760 w N (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem AuxNs3256.aux_sym_256 (s : ℕ) : AuxNs3256 w s (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem AuxNs3256.aux_decl_417 (P : MvPolynomial σ R) : AuxNs3256 w 0 P := fun _ _ => Nat.zero_le _
theorem AuxNs5760.C (N : ℕ) (c : R) : AuxNs5760 w N (C c : MvPolynomial σ R) := fun a ha => by
  rw [eq_zero_of_mvpoly_lem_23 ha]; simp
theorem AuxNs5760.add {N : ℕ} {P Q : MvPolynomial σ R} (h : AuxNs5760 w N P) (h' : AuxNs5760 w N Q) : AuxNs5760 w N (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem AuxNs3256.add {s : ℕ} {P Q : MvPolynomial σ R} (h : AuxNs3256 w s P) (h' : AuxNs3256 w s Q) : AuxNs3256 w s (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem AuxNs5760.aux_sym_191 {N : ℕ} {P : MvPolynomial σ R} (h : AuxNs5760 w N P) : AuxNs5760 w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem AuxNs3256.aux_sym_191 {s : ℕ} {P : MvPolynomial σ R} (h : AuxNs3256 w s P) : AuxNs3256 w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem AuxNs5760.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : AuxNs5760 w N P) : AuxNs5760 w N (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem AuxNs3256.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : AuxNs3256 w s P) : AuxNs3256 w s (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem AuxNs5760.aux_sym_39 {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, AuxNs5760 w N (P i)) : AuxNs5760 w N (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using AuxNs5760.aux_sym_256 N
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem AuxNs3256.aux_sym_39 {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, AuxNs3256 w s (P i)) : AuxNs3256 w s (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using AuxNs3256.aux_sym_256 s
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem AuxNs5760.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : AuxNs5760 w N P) (h' : AuxNs5760 w N' Q) :
    AuxNs5760 w (N + N') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem AuxNs3256.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : AuxNs3256 w s P) (h' : AuxNs3256 w s' Q) :
    AuxNs3256 w (s + s') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem AuxNs5760.aux_decl_100 {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, AuxNs5760 w (N i) (P i)) : AuxNs5760 w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (AuxNs5760.C (w := w) 0 (1 : R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem AuxNs3256.aux_decl_100 {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, AuxNs3256 w (s i) (P i)) : AuxNs3256 w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (AuxNs3256.aux_decl_417 (w := w) (1 : MvPolynomial σ R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem iff_of_mvpoly_lem_25 (N : ℕ) (P : MvPolynomial σ R) : AuxNs5760 w N P ↔ weightedTotalDegree w P ≤ N := by
  simp [AuxNs5760, weightedTotalDegree, Finset.sup_le_iff]

namespace MvpolyPolyNs22
variable (w) in
def aux_decl_106 : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem poly_finsupp_eq_lem (a : σ →₀ ℕ) (c : R) :
    aux_decl_106 w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  classical
  rw [aux_decl_106, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, algebraMap_eq, smul_eq_mul]
  rw [mul_assoc]; congr 3
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

theorem coeff_eq_of_mvpoly_lem_26 (P : MvPolynomial σ R) (j : ℕ) :
    (aux_decl_106 w P).coeff j = weightedHomogeneousComponent w j P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, weightedHomogeneousComponent_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [poly_finsupp_eq_lem, Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight w a = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem eq_zero_of_mvpoly_lem_42 {P : MvPolynomial σ R} (h : aux_decl_106 w P = 0) : P = 0 := by
  classical
  ext a
  have h1 := congrArg (fun q => q.coeff (Finsupp.weight w a)) h
  simp only [coeff_eq_of_mvpoly_lem_26, Polynomial.coeff_zero] at h1
  have := coeff_eq_of_mvpoly_lem_62 a h1
  simpa [coeff_weightedHomogeneousComponent] using this

theorem poly_eq_of_mvpoly_lem_19 {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (aux_decl_106 w P).natDegree = weightedTotalDegree w P := by
  classical
  have aux_sym_8036 : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image P.support (Finsupp.weight w) aux_sym_8036
  have htop : weightedTotalDegree w P = Finsupp.weight w a :=
    le_antisymm (Finset.sup_le hmax) (le_weightedTotalDegree w ha)
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_eq_of_mvpoly_lem_26]
    exact weightedHomogeneousComponent_eq_zero _ _ hj
  · rw [coeff_eq_of_mvpoly_lem_26, htop]
    intro h0
    have := coeff_eq_of_mvpoly_lem_62 a h0
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

theorem poly_iff_of_mvpoly_lem (s : ℕ) (P : MvPolynomial σ R) :
    AuxNs3256 w s P ↔ Polynomial.X ^ s ∣ aux_decl_106 w P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h d hd
    rw [coeff_eq_of_mvpoly_lem_26]
    apply weightedHomogeneousComponent_eq_zero'
    intro a ha hw
    have := h a ha
    omega
  · intro h a ha
    by_contra hlt
    push_neg at hlt
    have h2 := h _ hlt
    rw [coeff_eq_of_mvpoly_lem_26] at h2
    have := coeff_eq_of_mvpoly_lem_62 a h2
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

open Classical in
theorem iff_of_mvpoly_lem_35 (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ AuxNs5760 (fun v => if v ∈ t then 0 else 1) 0 P := by
  rw [mem_supported]
  constructor
  · intro h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro v aux_sym_6589
    have : v ∈ t := h (Finset.mem_coe.2 ((mem_vars v).2 ⟨a, ha, aux_sym_6589⟩))
    simp [this]
  · intro h v aux_sym_6589
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 (Finset.mem_coe.1 aux_sym_6589)
    by_contra hvt
    have h1 := h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h1
    have h2 := h1 v hva
    simp [hvt] at h2
    exact (Finsupp.mem_support_iff.1 hva) h2
end MvpolyPolyNs22

theorem eq_of_mvpoly_lem_44 [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  rw [← poly_eq_of_mvpoly_lem_19 (mul_ne_zero hP hQ), ← poly_eq_of_mvpoly_lem_19 hP, ← poly_eq_of_mvpoly_lem_19 hQ, map_mul]
  exact Polynomial.natDegree_mul (fun h => hP (eq_zero_of_mvpoly_lem_42 h)) (fun h => hQ (eq_zero_of_mvpoly_lem_42 h))
theorem AuxNs5760.aux_sym_339 [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : AuxNs5760 w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : AuxNs5760 w N Q := by
  obtain ⟨S, rfl⟩ := hd
  have hQ : Q ≠ 0 := left_ne_zero_of_mul hP
  have hS : S ≠ 0 := right_ne_zero_of_mul hP
  rw [iff_of_mvpoly_lem_25] at h ⊢
  rw [eq_of_mvpoly_lem_44 hQ hS] at h
  omega
theorem AuxNs3256.aux_lem_43 [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : AuxNs3256 w s (U * P))
    (hU : constantCoeff U ≠ 0) : AuxNs3256 w s P := by
  rw [poly_iff_of_mvpoly_lem] at h ⊢
  rw [map_mul] at h
  refine Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X s ?_ h
  rw [Polynomial.X_dvd_iff, coeff_eq_of_mvpoly_lem_26]
  intro h0
  have := coeff_eq_of_mvpoly_lem_62 0 h0
  apply hU
  simpa [constantCoeff_eq, coeff_weightedHomogeneousComponent] using this
theorem mem_of_mvpoly_lem_3 [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [iff_of_mvpoly_lem_35] at h ⊢
  exact h.aux_sym_339 hP hd

def mvpolyFinsetFinsuppDef_3 (R : Type*) [CommRing R] (u : σ → ℤ) : aux_sym_6440 (MvPolynomial σ R) where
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
    rw [eq_zero_of_mvpoly_lem_23 ha]; simp
  mul := by
    intro x y a b ha hb
    show ∀ c ∈ (a * b).support, Finsupp.weight u c ≤ x + y
    classical
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul a b hc)
    rw [map_add]; exact add_le_add (ha d hd) (hb e he)
theorem finsupp_iff_of_mvpoly_lem_3 {u : σ → ℤ} {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ (mvpolyFinsetFinsuppDef_3 R u).F x ↔ ∀ a ∈ P.support, Finsupp.weight u a ≤ x := Iff.rfl
theorem aux_mono_lem_153 (u : σ → ℤ) : Monotone (mvpolyFinsetFinsuppDef_3 R u).F := fun x y hxy P hP =>
  finsupp_iff_of_mvpoly_lem_3.2 fun a ha => (finsupp_iff_of_mvpoly_lem_3.1 hP a ha).trans hxy
theorem aux_mem_lem_2219 (u : σ → ℤ) (c : R) : C c ∈ (mvpolyFinsetFinsuppDef_3 R u).F 0 :=
  finsupp_iff_of_mvpoly_lem_3.2 fun a ha => by rw [eq_zero_of_mvpoly_lem_23 ha]; simp
theorem aux_mem_lem_2527 (u : σ → ℤ) (v : σ) : X v ∈ (mvpolyFinsetFinsuppDef_3 R u).F (u v) :=
  finsupp_iff_of_mvpoly_lem_3.2 fun a ha => by rw [finsupp_eq_of_mvpoly_lem_2 ha, finsupp_eq_lem_10]
theorem finsupp_eq_lem_164 (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul]
theorem iff_of_mvpoly_lem_13 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvpolyFinsetFinsuppDef_3 R fun v => (w v : ℤ)).F N ↔ AuxNs5760 w N P := by
  rw [finsupp_iff_of_mvpoly_lem_3]
  refine forall₂_congr fun a _ => ?_
  rw [finsupp_eq_lem_164, Nat.cast_le]
theorem iff_of_mvpoly_lem_40 {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvpolyFinsetFinsuppDef_3 R fun v => -(w v : ℤ)).F (-s) ↔ AuxNs3256 w s P := by
  rw [finsupp_iff_of_mvpoly_lem_3]
  refine forall₂_congr fun a _ => ?_
  have : Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
    rw [← finsupp_eq_lem_164]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [this, neg_le_neg_iff, Nat.cast_le]

theorem aux_sym_6440.pow {S : Type*} [CommRing S] (Φ : aux_sym_6440 S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih =>
    have := Φ.mul ih h
    rw [pow_succ]
    convert this using 2
    push_cast; ring
theorem aux_sym_6440.aux_decl_100 {S ι : Type*} [CommRing S] (Φ : aux_sym_6440 S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem aux_sym_6440.aux_lem_279 {S : Type*} [CommRing S] (Φ : aux_sym_6440 S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  rw [← zsmul_one]
  exact AddSubgroup.zsmul_mem _ Φ.one c

namespace MvpolyPolyNs22
theorem aux_sym_6440.term {S : Type*} [CommRing S] [Algebra R S] (Φ : aux_sym_6440 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (Finsupp.weight u a) := by
  have h2 : ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (∑ i ∈ a.support, (a i : ℤ) * u i) :=
    aux_sym_6310.aux_sym_6440.aux_decl_100 Φ fun i hi => aux_sym_6310.aux_sym_6440.pow Φ (hg i ((mem_vars i).2 ⟨a, ha, hi⟩)) (a i)
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) h2
  rw [zero_add] at this
  convert this using 2
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
end MvpolyPolyNs22

theorem aux_sym_6440.aeval_of_mvpoly_lem {S : Type*} [CommRing S] [Algebra R S] (Φ : aux_sym_6440 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hP a ha]
  exact MvpolyPolyNs22.aux_sym_6440.term Φ hR u g P hg a ha
theorem aux_sym_6440.aeval_of_mvpoly_alg_hom_lem {S : Type*} [CommRing S] [Algebra R S] (Φ : aux_sym_6440 S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  exact hm (hP a ha) (MvpolyPolyNs22.aux_sym_6440.term Φ hR u g P hg a ha)

end aux_sym_6310

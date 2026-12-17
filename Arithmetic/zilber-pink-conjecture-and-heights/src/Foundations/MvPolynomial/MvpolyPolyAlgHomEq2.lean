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
  simp [Finsupp.weight_single]
theorem eq_zero_of_mvpoly_lem_23 {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) :
    a = 0 := by
  rw [C_apply] at ha; exact Finset.mem_singleton.mp (support_monomial_subset ha)
theorem finsupp_eq_of_mvpoly_lem_2 {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  exact Finset.mem_singleton.mp (support_monomial_subset ha)
end MvpolyPolyNs22

open MvpolyPolyNs22

theorem AuxNs5760.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : AuxNs5760 w N P) (hN : N ≤ N') : AuxNs5760 w N' P :=
  fun a ha => (h a ha).trans hN
theorem AuxNs3256.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : AuxNs3256 w s P) (hs : s' ≤ s) : AuxNs3256 w s' P :=
  fun a ha => hs.trans (h a ha)
theorem AuxNs5760.aux_sym_256 (N : ℕ) : AuxNs5760 w N (0 : MvPolynomial σ R) := by
  simp [AuxNs5760]
theorem AuxNs3256.aux_sym_256 (s : ℕ) : AuxNs3256 w s (0 : MvPolynomial σ R) := by
  simp [AuxNs3256]
theorem AuxNs3256.aux_decl_417 (P : MvPolynomial σ R) : AuxNs3256 w 0 P := fun _ _ => Nat.zero_le _
theorem AuxNs5760.C (N : ℕ) (c : R) : AuxNs5760 w N (C c : MvPolynomial σ R) :=
  fun a ha => by simp [eq_zero_of_mvpoly_lem_23 ha]
theorem AuxNs5760.add {N : ℕ} {P Q : MvPolynomial σ R} (h : AuxNs5760 w N P) (h' : AuxNs5760 w N Q) :
    AuxNs5760 w N (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem AuxNs3256.add {s : ℕ} {P Q : MvPolynomial σ R} (h : AuxNs3256 w s P) (h' : AuxNs3256 w s Q) :
    AuxNs3256 w s (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem AuxNs5760.aux_sym_191 {N : ℕ} {P : MvPolynomial σ R} (h : AuxNs5760 w N P) : AuxNs5760 w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem AuxNs3256.aux_sym_191 {s : ℕ} {P : MvPolynomial σ R} (h : AuxNs3256 w s P) : AuxNs3256 w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem AuxNs5760.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : AuxNs5760 w N P) : AuxNs5760 w N (c • P) :=
  fun a ha => h a (support_smul ha)
theorem AuxNs3256.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : AuxNs3256 w s P) : AuxNs3256 w s (c • P) :=
  fun a ha => h a (support_smul ha)
theorem AuxNs5760.aux_sym_39 {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, AuxNs5760 w N (P i)) : AuxNs5760 w N (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => AuxNs5760.add) (AuxNs5760.aux_sym_256 N) h
theorem AuxNs3256.aux_sym_39 {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, AuxNs3256 w s (P i)) : AuxNs3256 w s (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => AuxNs3256.add) (AuxNs3256.aux_sym_256 s) h
theorem AuxNs5760.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : AuxNs5760 w N P) (h' : AuxNs5760 w N' Q) :
    AuxNs5760 w (N + N') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem AuxNs3256.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : AuxNs3256 w s P) (h' : AuxNs3256 w s' Q) :
    AuxNs3256 w (s + s') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem AuxNs5760.aux_decl_100 {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, AuxNs5760 w (N i) (P i)) : AuxNs5760 w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using AuxNs5760.C (w := w) 0 (1 : R)
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem AuxNs3256.aux_decl_100 {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, AuxNs3256 w (s i) (P i)) : AuxNs3256 w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact AuxNs3256.aux_decl_417 _
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem iff_of_mvpoly_lem_25 (N : ℕ) (P : MvPolynomial σ R) : AuxNs5760 w N P ↔ weightedTotalDegree w P ≤ N :=
  Finset.sup_le_iff.symm
namespace MvpolyPolyNs22
variable (w) in
def aux_decl_106 : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem poly_finsupp_eq_lem (a : σ →₀ ℕ) (c : R) :
    aux_decl_106 w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  rw [aux_decl_106, aeval_monomial, monomial_eq, Finsupp.weight_apply, Finsupp.sum,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, map_mul, map_prod, map_pow, mul_pow, ← pow_mul', Finset.prod_mul_distrib,
    smul_eq_mul, Polynomial.algebraMap_apply, algebraMap_eq, mul_assoc]
theorem coeff_eq_of_mvpoly_lem_26 (P : MvPolynomial σ R) (j : ℕ) :
    (aux_decl_106 w P).coeff j = weightedHomogeneousComponent w j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [poly_finsupp_eq_lem, Polynomial.coeff_C_mul_X_pow]
    have hm := isWeightedHomogeneous_monomial w a c rfl
    split_ifs with e
    · subst e; exact hm.weightedHomogeneousComponent_same.symm
    · exact (hm.weightedHomogeneousComponent_ne _ e).symm
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
theorem eq_zero_of_mvpoly_lem_42 {P : MvPolynomial σ R} (h : aux_decl_106 w P = 0) : P = 0 := by
  ext d
  simpa [coeff_weightedHomogeneousComponent, h] using
    (congr_arg (·.coeff d) (coeff_eq_of_mvpoly_lem_26 (w := w) P (Finsupp.weight w d))).symm
theorem poly_eq_of_mvpoly_lem_19 {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (aux_decl_106 w P).natDegree = weightedTotalDegree w P := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
    (Finset.sup_le fun d hd => Polynomial.le_natDegree_of_ne_zero ?_) <;> rw [coeff_eq_of_mvpoly_lem_26]
  · exact weightedHomogeneousComponent_eq_zero (h := hj)
  · exact fun e => mem_support_iff.1 hd
      (by simpa [coeff_weightedHomogeneousComponent] using congr_arg (·.coeff d) e)
theorem poly_iff_of_mvpoly_lem (s : ℕ) (P : MvPolynomial σ R) :
    AuxNs3256 w s P ↔ Polynomial.X ^ s ∣ aux_decl_106 w P := by
  rw [Polynomial.X_pow_dvd_iff]
  refine ⟨fun h d hd => ?_, fun h a ha => not_lt.1 fun hl => mem_support_iff.1 ha ?_⟩
  · rw [coeff_eq_of_mvpoly_lem_26]
    exact weightedHomogeneousComponent_eq_zero' (h := fun a ha e => Nat.not_lt.2 (h a ha) (e ▸ hd))
  · simpa [coeff_weightedHomogeneousComponent] using
      congr_arg (·.coeff a) ((coeff_eq_of_mvpoly_lem_26 P _).symm.trans (h _ hl))
open Classical in
theorem iff_of_mvpoly_lem_35 (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ AuxNs5760 (fun v => if v ∈ t then 0 else 1) 0 P := by
  simp [mem_supported, AuxNs5760, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff,
    Set.subset_def, mem_vars_iff_mem_support]
  grind
end MvpolyPolyNs22

theorem eq_of_mvpoly_lem_44 [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  have h0 : ∀ {Q : MvPolynomial σ R}, Q ≠ 0 → aux_decl_106 w Q ≠ 0 := fun h e => h (eq_zero_of_mvpoly_lem_42 e)
  rw [← poly_eq_of_mvpoly_lem_19 hP, ← poly_eq_of_mvpoly_lem_19 hQ, ← poly_eq_of_mvpoly_lem_19 (mul_ne_zero hP hQ), map_mul,
    Polynomial.natDegree_mul (h0 hP) (h0 hQ)]
theorem AuxNs5760.aux_sym_339 [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : AuxNs5760 w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : AuxNs5760 w N Q := by
  obtain ⟨U, rfl⟩ := hd
  rw [iff_of_mvpoly_lem_25] at h ⊢
  rw [eq_of_mvpoly_lem_44 (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)] at h
  omega
theorem AuxNs3256.aux_lem_43 [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : AuxNs3256 w s (U * P))
    (hU : constantCoeff U ≠ 0) : AuxNs3256 w s P := by
  rw [poly_iff_of_mvpoly_lem, map_mul] at h
  rw [poly_iff_of_mvpoly_lem]
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left s ?_ h
  rw [Polynomial.X_dvd_iff, coeff_eq_of_mvpoly_lem_26]
  exact fun e => hU (by
    simpa [coeff_weightedHomogeneousComponent, constantCoeff_eq] using congr_arg (·.coeff 0) e)
theorem mem_of_mvpoly_lem_3 [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [iff_of_mvpoly_lem_35] at h ⊢; exact h.aux_sym_339 hP hd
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
theorem aux_mono_lem_153 (u : σ → ℤ) : Monotone (mvpolyFinsetFinsuppDef_3 R u).F :=
  fun _ _ hxy _ hP => finsupp_iff_of_mvpoly_lem_3.2 fun a ha => (finsupp_iff_of_mvpoly_lem_3.1 hP a ha).trans hxy
theorem aux_mem_lem_2219 (u : σ → ℤ) (c : R) : C c ∈ (mvpolyFinsetFinsuppDef_3 R u).F 0 :=
  finsupp_iff_of_mvpoly_lem_3.2 fun a ha => by simp [eq_zero_of_mvpoly_lem_23 ha]
theorem aux_mem_lem_2527 (u : σ → ℤ) (v : σ) : X v ∈ (mvpolyFinsetFinsuppDef_3 R u).F (u v) :=
  finsupp_iff_of_mvpoly_lem_3.2 fun a ha => by rw [finsupp_eq_of_mvpoly_lem_2 ha, finsupp_eq_lem_10]
theorem finsupp_eq_lem_164 (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum]
theorem iff_of_mvpoly_lem_13 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvpolyFinsetFinsuppDef_3 R fun v => (w v : ℤ)).F N ↔ AuxNs5760 w N P := by
  simp [finsupp_iff_of_mvpoly_lem_3, AuxNs5760, finsupp_eq_lem_164]
theorem iff_of_mvpoly_lem_40 {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvpolyFinsetFinsuppDef_3 R fun v => -(w v : ℤ)).F (-s) ↔ AuxNs3256 w s P := by
  have e (a : σ →₀ ℕ) :
      Finsupp.weight (fun v => -(w v : ℤ)) a = -Finsupp.weight (fun v => (w v : ℤ)) a := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp [finsupp_iff_of_mvpoly_lem_3, AuxNs3256, e, finsupp_eq_lem_164]
theorem aux_sym_6440.pow {S : Type*} [CommRing S] (Φ : aux_sym_6440 S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact Φ.mul ih h
theorem aux_sym_6440.aux_decl_100 {S ι : Type*} [CommRing S] (Φ : aux_sym_6440 S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem aux_sym_6440.aux_lem_279 {S : Type*} [CommRing S] (Φ : aux_sym_6440 S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  simpa using zsmul_mem Φ.one c
namespace MvpolyPolyNs22
theorem aux_sym_6440.term {S : Type*} [CommRing S] [Algebra R S] (Φ : aux_sym_6440 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈
      Φ.F (Finsupp.weight u a) := by
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) (Φ.aux_decl_100 fun i hi =>
    Φ.pow (hg i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i))
  simpa [Finsupp.weight_apply, Finsupp.sum] using this
end MvpolyPolyNs22

theorem aux_sym_6440.aeval_of_mvpoly_lem {S : Type*} [CommRing S] [Algebra R S] (Φ : aux_sym_6440 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ)
    (P : MvPolynomial σ R) (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => by rw [← hP a ha]; exact aux_sym_6440.term Φ hR u g P hg a ha
theorem aux_sym_6440.aeval_of_mvpoly_alg_hom_lem {S : Type*} [CommRing S] [Algebra R S] (Φ : aux_sym_6440 S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => hm (hP a ha) (aux_sym_6440.term Φ hR u g P hg a ha)
end aux_sym_6310

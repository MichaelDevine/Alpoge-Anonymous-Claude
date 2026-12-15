import Mathlib

open Polynomial

namespace SchemesCurvesNs936

variable {R : Type*} [CommRing R]

private theorem ideal_mem_lem_226 (I : Ideal R) {a : R} (ha : a ∈ I) : a ∈ I ^ 1 := by
  rwa [pow_one]

private theorem ideal_submodule_mem_lem_6 (I : Ideal R) (r : R) : r ∈ I ^ 0 := by
  rw [pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

noncomputable def polySubmoduleIdealDef (I : Ideal R) (n : ℕ) : Submodule R ↥(reesAlgebra I) :=
  Submodule.comap (reesAlgebra I).val.toLinearMap
    (LinearMap.range (Polynomial.monomial (R := R) n))

theorem poly_iff_of_ideal_lem (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ polySubmoduleIdealDef I n ↔ ∃ r ∈ I ^ n, (p : R[X]) = Polynomial.monomial n r := by
  have hmem : p ∈ polySubmoduleIdealDef I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [hmem]
  constructor
  · rintro ⟨r, hr⟩
    have hp : (p : R[X]).coeff n ∈ I ^ n := (mem_reesAlgebra_iff I _).mp p.2 n
    have h_step_hyp_40776 : (Polynomial.monomial n r : R[X]).coeff n = r := by simp
    rw [← hr, h_step_hyp_40776] at hp
    exact ⟨r, hp, hr.symm⟩
  · rintro ⟨r, -, hpr⟩
    exact ⟨r, hpr.symm⟩

theorem coeff_iff_of_ideal_lem (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ polySubmoduleIdealDef I n ↔ ∀ i, i ≠ n → (p : R[X]).coeff i = 0 := by
  have key : p ∈ polySubmoduleIdealDef I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [key]
  constructor
  · rintro ⟨r, hr⟩ i hi
    rw [← hr, Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
  · intro h
    refine ⟨(p : R[X]).coeff n, ?_⟩
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simp
    · simp [Polynomial.coeff_monomial, Ne.symm hi, h i hi]

theorem poly_mem_of_ideal_lem_4 (I : Ideal R) : (1 : ↥(reesAlgebra I)) ∈ polySubmoduleIdealDef I 0 := by
  show ((1 : ↥(reesAlgebra I)) : R[X]) ∈ LinearMap.range (Polynomial.monomial (R := R) 0)
  refine LinearMap.mem_range.2 ⟨1, ?_⟩
  simp

theorem matrix_linear_mem_of_ideal_lem_52 (I : Ideal R) {m n : ℕ} {p q : ↥(reesAlgebra I)}
    (hp : p ∈ polySubmoduleIdealDef I m) (hq : q ∈ polySubmoduleIdealDef I n) :
    p * q ∈ polySubmoduleIdealDef I (m + n) := by
  have key : ∀ (k : ℕ) (x : ↥(reesAlgebra I)),
      x ∈ polySubmoduleIdealDef I k ↔ ∃ r : R, Polynomial.monomial k r = (x : R[X]) :=
    fun _ _ => Iff.rfl
  obtain ⟨a, ha⟩ := (key m p).1 hp
  obtain ⟨b, hb⟩ := (key n q).1 hq
  refine (key (m + n) (p * q)).2 ⟨a * b, ?_⟩
  have hpq : ((p * q : ↥(reesAlgebra I)) : R[X]) = (p : R[X]) * (q : R[X]) := rfl
  rw [hpq, ← ha, ← hb, Polynomial.monomial_mul_monomial]

instance h_step_hyp_28398 (I : Ideal R) : SetLike.GradedMonoid (polySubmoduleIdealDef I) where
  one_mem := poly_mem_of_ideal_lem_4 I
  mul_mem := @fun _ _ _ _ hp hq => matrix_linear_mem_of_ideal_lem_52 I hp hq

theorem submodule_coeff_eq_zero_of_ideal_lem (I : Ideal R) : iSupIndep (polySubmoduleIdealDef I) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have hcoeff : ∀ i, i ≠ n → (p : R[X]).coeff i = 0 :=
    (coeff_iff_of_ideal_lem I n p).1 hp
  have det_exists_lem_30 : (⨆ (j : ℕ) (_ : j ≠ n), polySubmoduleIdealDef I j) ≤
      LinearMap.ker ((Polynomial.lcoeff R n).comp ((reesAlgebra I).val.toLinearMap)) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    have hx' := (coeff_iff_of_ideal_lem I j x).1 hx n (Ne.symm hj)
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using hx'
  have hpn : (p : R[X]).coeff n = 0 := by
    have h := det_exists_lem_30 hp'
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using h
  have hp0 : (p : R[X]) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using hcoeff i hi
  exact Subtype.ext (by simpa using hp0)

private theorem coeff_mem_of_ideal_lem (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((p : R[X])).coeff i ∈ I ^ i := p.2 i

private theorem poly_mem_of_ideal_lem (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    (⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : ↥(reesAlgebra I))
      ∈ polySubmoduleIdealDef I n := by
  refine (coeff_iff_of_ideal_lem I n _).2 fun i hi => ?_
  show (Polynomial.monomial n r : R[X]).coeff i = 0
  rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]

theorem submodule_eq_of_ideal_lem (I : Ideal R) : (⨆ n : ℕ, polySubmoduleIdealDef I n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have zmodDef_48 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (coeff_mem_of_ideal_lem I p i)⟩ : ↥(reesAlgebra I)) :=
    zmodDef_48 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i
    (poly_mem_of_ideal_lem I (coeff_mem_of_ideal_lem I p i))

theorem ideal_eq_lem_92 (I : Ideal R) : DirectSum.IsInternal (polySubmoduleIdealDef I) := by
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (polySubmoduleIdealDef I)).2
    ⟨submodule_coeff_eq_zero_of_ideal_lem I, submodule_eq_of_ideal_lem I⟩

private noncomputable def idealDef_118 (I : Ideal R) :
    DirectSum ℕ (fun n => ↥(polySubmoduleIdealDef I n)) ≃ ↥(reesAlgebra I) :=
  Equiv.ofBijective (DirectSum.coeAddMonoidHom (polySubmoduleIdealDef I)) (ideal_eq_lem_92 I)

private theorem matrix_linear_prop_of_ideal_lem_30 (I : Ideal R) :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (polySubmoduleIdealDef I))
      ⇑(idealDef_118 I).symm :=
  fun x => (idealDef_118 I).apply_symm_apply x

private theorem matrix_linear_prop_of_ideal_lem_2 (I : Ideal R) :
    Function.RightInverse (DirectSum.coeAddMonoidHom (polySubmoduleIdealDef I))
      ⇑(idealDef_118 I).symm :=
  fun x => (idealDef_118 I).symm_apply_apply x

noncomputable instance h_step_hyp_50252 (I : Ideal R) :
    GradedAlgebra (polySubmoduleIdealDef I) where
  __ := h_step_hyp_28398 I
  decompose' := ⇑(idealDef_118 I).symm
  left_inv := matrix_linear_prop_of_ideal_lem_30 I
  right_inv := matrix_linear_prop_of_ideal_lem_2 I

theorem matrix_linear_mem_of_ideal_lem_36 (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r ∈ polySubmoduleIdealDef I 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (poly_mem_of_ideal_lem_4 I)

noncomputable def idealDef_258 (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ↥(reesAlgebra I) :=
  ⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩

@[simp] theorem poly_eq_of_ideal_lem_2 (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ((idealDef_258 I n r hr : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial n r := rfl

theorem matrix_linear_mem_of_ideal_lem_18 (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    idealDef_258 I n r hr ∈ polySubmoduleIdealDef I n := by
  rw [poly_iff_of_ideal_lem]
  exact ⟨r, hr, poly_eq_of_ideal_lem_2 I n r hr⟩

noncomputable def polyIdealIdealDef_2 (I : Ideal R) (a : R) (ha : a ∈ I) : ↥(reesAlgebra I) :=
  idealDef_258 I 1 a (ideal_mem_lem_226 I ha)

@[simp] theorem poly_eq_of_ideal_lem_14 (I : Ideal R) (a : R) (ha : a ∈ I) :
    ((polyIdealIdealDef_2 I a ha : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 a := rfl

theorem matrix_linear_mem_of_ideal_lem_44 (I : Ideal R) {a : R} (ha : a ∈ I) :
    polyIdealIdealDef_2 I a ha ∈ polySubmoduleIdealDef I 1 :=
  matrix_linear_mem_of_ideal_lem_18 I (ideal_mem_lem_226 I ha)

noncomputable def polyIdealIdealDef (I : Ideal R) (a : ↥I) : ↥(reesAlgebra I) :=
  polyIdealIdealDef_2 I (a : R) a.2

@[simp] theorem poly_eq_of_ideal_lem_4 (I : Ideal R) (a : ↥I) :
    ((polyIdealIdealDef I a : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 (a : R) := rfl

theorem ideal_mem_lem_16 (I : Ideal R) (a : ↥I) : polyIdealIdealDef I a ∈ polySubmoduleIdealDef I 1 :=
  matrix_linear_mem_of_ideal_lem_44 I a.2

private noncomputable def idealDef_286 (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ↥(reesAlgebra I) :=
  idealDef_258 I i ((p : R[X]).coeff i) (coeff_mem_of_ideal_lem I p i)

private theorem poly_coeff_eq_of_ideal_lem (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((idealDef_286 I p i : ↥(reesAlgebra I)) : R[X])
      = Polynomial.monomial i ((p : R[X]).coeff i) := rfl

private theorem matrix_linear_mem_of_ideal_lem_4 (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    idealDef_286 I p i ∈ polySubmoduleIdealDef I i := by
  refine (coeff_iff_of_ideal_lem I i _).2 fun j hj => ?_
  rw [poly_coeff_eq_of_ideal_lem, Polynomial.coeff_monomial, if_neg (Ne.symm hj)]

private theorem supp_sum_mem_of_ideal_lem (I : Ideal R) (p : ↥(reesAlgebra I)) :
    p = ∑ i ∈ (p : R[X]).support, idealDef_286 I p i := by
  have zmodDef_48 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  exact zmodDef_48 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)

private theorem poly_ideal_mem_lem_4 (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ (n + 1) →
      ∀ x : ↥(reesAlgebra I), (x : R[X]) = Polynomial.monomial (n + 1) r →
        x ∈ Ideal.span (Set.range (polyIdealIdealDef I)) := by
  intro n
  induction n with
  | zero =>
    intro r hr x hx
    have hr' : r ∈ I := by simpa using hr
    have hxe : x = polyIdealIdealDef I ⟨r, hr'⟩ := Subtype.ext (hx.trans rfl)
    rw [hxe]
    exact Ideal.subset_span (Set.mem_range_self _)
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on'
      (C := fun s _ => ∀ x : ↥(reesAlgebra I),
        (x : R[X]) = Polynomial.monomial (n + 1 + 1) s →
          x ∈ Ideal.span (Set.range (polyIdealIdealDef I))) ?_ ?_ hr
    · intro m hm a ha x hx
      have hy : idealDef_258 I (n + 1) m hm ∈ Ideal.span (Set.range (polyIdealIdealDef I)) :=
        ih m hm (idealDef_258 I (n + 1) m hm) rfl
      have matrix_linear_eq_lem_10524 : ((idealDef_258 I (n + 1) m hm * polyIdealIdealDef I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
          = Polynomial.monomial (n + 1 + 1) (m * a) := by
        show (Polynomial.monomial (n + 1) m : R[X]) * Polynomial.monomial 1 a
            = Polynomial.monomial (n + 1 + 1) (m * a)
        rw [Polynomial.monomial_mul_monomial]
      have hxe : x = idealDef_258 I (n + 1) m hm * polyIdealIdealDef I ⟨a, ha⟩ :=
        Subtype.ext (hx.trans matrix_linear_eq_lem_10524.symm)
      rw [hxe]
      exact Ideal.mul_mem_right _ _ hy
    · intro s hs t ht hs' ht' x hx
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 : s ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact hs
      have htm : t ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact ht
      have hxe : x = idealDef_258 I (n + 1 + 1) s polynomial_rings_eq_of_mvpoly_poly_lem_560
          + idealDef_258 I (n + 1 + 1) t htm := by
        refine Subtype.ext ?_
        show (x : R[X]) = Polynomial.monomial (n + 1 + 1) s + Polynomial.monomial (n + 1 + 1) t
        rw [hx]
        exact map_add (Polynomial.monomial (R := R) (n + 1 + 1)) s t
      rw [hxe]
      exact add_mem (hs' _ rfl) (ht' _ rfl)

theorem ideal_le_lem_106 (I : Ideal R) :
    (HomogeneousIdeal.irrelevant (polySubmoduleIdealDef I)).toIdeal ≤
      Ideal.span (Set.range (polyIdealIdealDef I)) := by
  intro p hp
  have hp1 : p ∈ HomogeneousIdeal.irrelevant (polySubmoduleIdealDef I) := hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp1
  have hsum : p = ∑ i ∈ (p : R[X]).support, idealDef_286 I p i := supp_sum_mem_of_ideal_lem I p
  have h_step_hyp_23452 : (GradedRing.proj (polySubmoduleIdealDef I) 0)
        (∑ i ∈ (p : R[X]).support, idealDef_286 I p i)
      = ∑ i ∈ (p : R[X]).support, (GradedRing.proj (polySubmoduleIdealDef I) 0) (idealDef_286 I p i) :=
    map_sum (GradedRing.proj (polySubmoduleIdealDef I) 0) (fun i => idealDef_286 I p i)
      ((p : R[X]).support)
  have h_sum_mem_hyp_56 : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (polySubmoduleIdealDef I) 0) (idealDef_286 I p i) = 0 := by
    rw [← h_step_hyp_23452, ← hsum]
    exact hp1
  have h_prod_hyp_2 : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (polySubmoduleIdealDef I) 0) (idealDef_286 I p i)
      = (GradedRing.proj (polySubmoduleIdealDef I) 0) (idealDef_286 I p 0) := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h0 => ?_)
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne (polySubmoduleIdealDef I) (matrix_linear_mem_of_ideal_lem_4 I p i) hi
    · have hc : (p : R[X]).coeff 0 = 0 :=
        not_not.mp (fun h => h0 (Polynomial.mem_support_iff.mpr h))
      have hz : idealDef_286 I p 0 = 0 := by
        refine Subtype.ext ?_
        show Polynomial.monomial 0 ((p : R[X]).coeff 0) = (0 : R[X])
        rw [hc, map_zero]
      rw [hz, map_zero]
  have h_step_hyp_21172 : idealDef_286 I p 0 = 0 := by
    have h1 : (GradedRing.proj (polySubmoduleIdealDef I) 0) (idealDef_286 I p 0) = 0 := by
      rw [← h_prod_hyp_2]
      exact h_sum_mem_hyp_56
    rw [GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same (polySubmoduleIdealDef I) (matrix_linear_mem_of_ideal_lem_4 I p 0)] at h1
    exact h1
  rw [hsum]
  refine sum_mem fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [h_step_hyp_21172]
    exact zero_mem _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact poly_ideal_mem_lem_4 I k ((p : R[X]).coeff (k + 1))
      (coeff_mem_of_ideal_lem I p (k + 1)) (idealDef_286 I p (k + 1))
      (poly_coeff_eq_of_ideal_lem I p (k + 1))

private theorem poly_mem_of_ideal_lem_6 (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ n →
      ∃ x : ↥(reesAlgebra I), x ∈ Algebra.adjoin R (Set.range (polyIdealIdealDef I)) ∧
        (x : R[X]) = Polynomial.monomial n r := by
  intro n
  induction n with
  | zero =>
    intro r _
    refine ⟨algebraMap R ↥(reesAlgebra I) r, Subalgebra.algebraMap_mem _ r, ?_⟩
    rw [Polynomial.monomial_zero_left, Polynomial.C_eq_algebraMap]
    rfl
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      obtain ⟨x, hx, hxv⟩ := ih a ha
      refine ⟨x * polyIdealIdealDef I ⟨b, hb⟩,
        mul_mem hx (Algebra.subset_adjoin ⟨⟨b, hb⟩, rfl⟩), ?_⟩
      have hcoe : ((x * polyIdealIdealDef I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X])
          = (x : R[X]) * ((polyIdealIdealDef I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) := rfl
      have hg : ((polyIdealIdealDef I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 b := rfl
      rw [hcoe, hxv, hg, Polynomial.monomial_mul_monomial]
    · rintro u v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
      refine ⟨x + y, add_mem hx hy, ?_⟩
      have h_eq_hyp_6852 : ((x + y : ↥(reesAlgebra I)) : R[X]) = (x : R[X]) + (y : R[X]) := rfl
      rw [h_eq_hyp_6852, hxv, hyv, map_add]

theorem matrix_linear_eq_of_ideal_lem_42 (I : Ideal R) :
    Algebra.adjoin R (Set.range (polyIdealIdealDef I)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p => ?_
  have zmodDef_48 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (coeff_mem_of_ideal_lem I p i)⟩ : ↥(reesAlgebra I)) :=
    zmodDef_48 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  refine sum_mem fun i _ => ?_
  obtain ⟨x, hx, hxv⟩ :=
    poly_mem_of_ideal_lem_6 I i ((p : R[X]).coeff i)
      (coeff_mem_of_ideal_lem I p i)
  have hxe : x = (⟨Polynomial.monomial i ((p : R[X]).coeff i),
      reesAlgebra.monomial_mem.mpr (coeff_mem_of_ideal_lem I p i)⟩ : ↥(reesAlgebra I)) :=
    Subtype.ext hxv
  subst hxe
  exact hx

private theorem poly_ideal_exists_lem (I : Ideal R) (m : ℕ) (r : R)
    (hr : r ∈ I ^ (m + 1)) :
    ∃ q ∈ Ideal.span (Set.range (polyIdealIdealDef I)), (q : R[X]) = Polynomial.monomial (m + 1) r := by
  rw [pow_succ] at hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro x hx a ha
    refine ⟨idealDef_258 I m x hx * polyIdealIdealDef I ⟨a, ha⟩,
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)), ?_⟩
    show ((idealDef_258 I m x hx : ↥(reesAlgebra I)) : R[X])
        * ((polyIdealIdealDef I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x * ((⟨a, ha⟩ : ↥I) : R))
    rw [poly_eq_of_ideal_lem_2, poly_eq_of_ideal_lem_4, Polynomial.monomial_mul_monomial]
  · rintro x y ⟨qx, h_ideal_hyp_46, hx⟩ ⟨h_step_hyp_7324, h_step_hyp_36240, hy⟩
    refine ⟨qx + h_step_hyp_7324, Ideal.add_mem _ h_ideal_hyp_46 h_step_hyp_36240, ?_⟩
    show ((qx : ↥(reesAlgebra I)) : R[X]) + ((h_step_hyp_7324 : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x + y)
    rw [hx, hy, map_add]

theorem ideal_mem_lem_2 (I : Ideal R) {n : ℕ} (hn : 0 < n) {r : R}
    (hr : r ∈ I ^ n) :
    idealDef_258 I n r hr ∈ Ideal.span (Set.range (polyIdealIdealDef I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨q, hq, hcoe⟩ := poly_ideal_exists_lem I m r hr
  have h_step_hyp_14030 : idealDef_258 I (m + 1) r hr = q :=
    Subtype.ext (by
      show Polynomial.monomial (m + 1) r = (q : R[X])
      exact hcoe.symm)
  rw [h_step_hyp_14030]
  exact hq

noncomputable def idealIdealDef_38 (I : Ideal R) (a : ↥I) : ↥(polySubmoduleIdealDef I 1) :=
  ⟨polyIdealIdealDef I a, ideal_mem_lem_16 I a⟩

private theorem matrix_linear_eq_of_ideal_lem_52 (I : Ideal R) (a b : ↥I) :
    idealIdealDef_38 I (a + b) = idealIdealDef_38 I a + idealIdealDef_38 I b := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 1 ((a : R) + (b : R)) : R[X])
      = Polynomial.monomial 1 (a : R) + Polynomial.monomial 1 (b : R)
  rw [map_add]

private theorem matrix_linear_eq_of_ideal_lem_46 (I : Ideal R) (r : R) (a : ↥I) :
    idealIdealDef_38 I (r • a) = r • idealIdealDef_38 I a := by
  have key : (Polynomial.monomial 1 ((r • a : ↥I) : R) : R[X])
      = r • (Polynomial.monomial 1 ((a : ↥I) : R) : R[X]) := by
    simp [Polynomial.smul_monomial]
  exact Subtype.ext (Subtype.ext key)

noncomputable def idealDef_308 (I : Ideal R) : ↥I →ₗ[R] ↥(polySubmoduleIdealDef I 1) where
  toFun := idealIdealDef_38 I
  map_add' := matrix_linear_eq_of_ideal_lem_52 I
  map_smul' := fun r a => matrix_linear_eq_of_ideal_lem_46 I r a

noncomputable def idealIdealDef_44 (I : Ideal R) (r : R) : ↥(polySubmoduleIdealDef I 0) :=
  ⟨idealDef_258 I 0 r (ideal_submodule_mem_lem_6 I r),
    matrix_linear_mem_of_ideal_lem_18 I (ideal_submodule_mem_lem_6 I r)⟩

private theorem poly_ideal_eq_lem (I : Ideal R) : idealIdealDef_44 I 1 = 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (1 : R) : R[X]) = _
  exact Polynomial.monomial_zero_one

private theorem matrix_linear_eq_of_ideal_lem_50 (I : Ideal R) (r s : R) :
    idealIdealDef_44 I (r * s) = idealIdealDef_44 I r * idealIdealDef_44 I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r * s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) * (Polynomial.monomial 0 s : R[X])
  exact (Polynomial.monomial_mul_monomial 0 0 r s).symm

private theorem poly_ideal_eq_zero_lem (I : Ideal R) : idealIdealDef_44 I 0 = 0 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (0 : R) : R[X]) = 0
  rw [map_zero]

private theorem matrix_linear_eq_of_ideal_lem_26 (I : Ideal R) (r s : R) :
    idealIdealDef_44 I (r + s) = idealIdealDef_44 I r + idealIdealDef_44 I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r + s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) + (Polynomial.monomial 0 s : R[X])
  exact map_add (Polynomial.monomial (R := R) 0) r s

noncomputable def idealDef_58 (I : Ideal R) : R →+* ↥(polySubmoduleIdealDef I 0) where
  toFun := idealIdealDef_44 I
  map_one' := poly_ideal_eq_lem I
  map_mul' := matrix_linear_eq_of_ideal_lem_50 I
  map_zero' := poly_ideal_eq_zero_lem I
  map_add' := matrix_linear_eq_of_ideal_lem_26 I

@[simp] theorem poly_eq_of_ideal_lem_6 (I : Ideal R) (r : R) :
    ((idealDef_58 I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  show (Polynomial.monomial 0 r : R[X]) = Polynomial.C r
  simp

theorem inj_prop_of_ideal_lem (I : Ideal R) :
    Function.Injective (idealDef_58 I) := by
  intro r s h
  have h1 := congrArg (fun x : ↥(polySubmoduleIdealDef I 0) => ((x : ↥(reesAlgebra I)) : R[X])) h
  have h2 : (Polynomial.monomial 0 r : R[X]) = Polynomial.monomial 0 s := h1
  have h3 : (Polynomial.monomial 0 r : R[X]).coeff 0 = (Polynomial.monomial 0 s : R[X]).coeff 0 :=
    congrArg (fun p : R[X] => p.coeff 0) h2
  simpa using h3

theorem surj_prop_of_ideal_lem (I : Ideal R) :
    Function.Surjective (idealDef_58 I) := by
  rintro ⟨x, hx⟩
  have matrix_linear_eq_lem_10524 : ∀ i, i ≠ 0 → ((x : ↥(reesAlgebra I)) : R[X]).coeff i = 0 :=
    (coeff_iff_of_ideal_lem I 0 x).1 hx
  refine ⟨((x : ↥(reesAlgebra I)) : R[X]).coeff 0, Subtype.ext (Subtype.ext ?_)⟩
  show (Polynomial.monomial 0 (((x : ↥(reesAlgebra I)) : R[X]).coeff 0) : R[X])
      = ((x : ↥(reesAlgebra I)) : R[X])
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
    exact (matrix_linear_eq_lem_10524 i hi).symm

theorem bij_prop_of_ideal_lem_2 (I : Ideal R) :
    Function.Bijective (idealDef_58 I) :=
  ⟨inj_prop_of_ideal_lem I, surj_prop_of_ideal_lem I⟩

noncomputable def idealBijIdealDef (I : Ideal R) : R ≃+* ↥(polySubmoduleIdealDef I 0) :=
  RingEquiv.ofBijective (idealDef_58 I) (bij_prop_of_ideal_lem_2 I)

@[simp] theorem matrix_linear_eq_of_ideal_lem_76 (I : Ideal R) (r : R) :
    idealBijIdealDef I r = idealDef_58 I r := rfl

theorem poly_eq_of_ideal_lem_10 (I : Ideal R) (r : R) :
    ((idealBijIdealDef I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  simp only [matrix_linear_eq_of_ideal_lem_76, poly_eq_of_ideal_lem_6]

end SchemesCurvesNs936

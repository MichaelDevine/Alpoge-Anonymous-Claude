import Mathlib

open Polynomial

namespace AuxNs6572

variable {R : Type*} [CommRing R]

private theorem mem_of_ideal_lem_61 (I : Ideal R) {a : R} (ha : a ∈ I) : a ∈ I ^ 1 := by
  rwa [pow_one]

private theorem mem_of_ideal_lem_46 (I : Ideal R) (r : R) : r ∈ I ^ 0 := by
  rw [pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

noncomputable def polySubmoduleLinearMapDef (I : Ideal R) (n : ℕ) : Submodule R ↥(reesAlgebra I) :=
  Submodule.comap (reesAlgebra I).val.toLinearMap
    (LinearMap.range (Polynomial.monomial (R := R) n))

theorem poly_iff_of_ideal_lem (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ polySubmoduleLinearMapDef I n ↔ ∃ r ∈ I ^ n, (p : R[X]) = Polynomial.monomial n r := by
  have hmem : p ∈ polySubmoduleLinearMapDef I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [hmem]
  constructor
  · rintro ⟨r, hr⟩
    have hp : (p : R[X]).coeff n ∈ I ^ n := (mem_reesAlgebra_iff I _).mp p.2 n
    have h_step_36023 : (Polynomial.monomial n r : R[X]).coeff n = r := by simp
    rw [← hr, h_step_36023] at hp
    exact ⟨r, hp, hr.symm⟩
  · rintro ⟨r, -, hpr⟩
    exact ⟨r, hpr.symm⟩

theorem poly_coeff_iff_of_ideal_lem (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ polySubmoduleLinearMapDef I n ↔ ∀ i, i ≠ n → (p : R[X]).coeff i = 0 := by
  have key : p ∈ polySubmoduleLinearMapDef I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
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

theorem mem_of_ideal_lem_47 (I : Ideal R) : (1 : ↥(reesAlgebra I)) ∈ polySubmoduleLinearMapDef I 0 := by
  show ((1 : ↥(reesAlgebra I)) : R[X]) ∈ LinearMap.range (Polynomial.monomial (R := R) 0)
  refine LinearMap.mem_range.2 ⟨1, ?_⟩
  simp

theorem mem_of_ideal_lem_40 (I : Ideal R) {m n : ℕ} {p q : ↥(reesAlgebra I)}
    (hp : p ∈ polySubmoduleLinearMapDef I m) (hq : q ∈ polySubmoduleLinearMapDef I n) :
    p * q ∈ polySubmoduleLinearMapDef I (m + n) := by
  have key : ∀ (k : ℕ) (x : ↥(reesAlgebra I)),
      x ∈ polySubmoduleLinearMapDef I k ↔ ∃ r : R, Polynomial.monomial k r = (x : R[X]) :=
    fun _ _ => Iff.rfl
  obtain ⟨a, ha⟩ := (key m p).1 hp
  obtain ⟨b, hb⟩ := (key n q).1 hq
  refine (key (m + n) (p * q)).2 ⟨a * b, ?_⟩
  have hpq : ((p * q : ↥(reesAlgebra I)) : R[X]) = (p : R[X]) * (q : R[X]) := rfl
  rw [hpq, ← ha, ← hb, Polynomial.monomial_mul_monomial]

instance h_step_25108 (I : Ideal R) : SetLike.GradedMonoid (polySubmoduleLinearMapDef I) where
  one_mem := mem_of_ideal_lem_47 I
  mul_mem := @fun _ _ _ _ hp hq => mem_of_ideal_lem_40 I hp hq

theorem of_ideal_lem_11 (I : Ideal R) : iSupIndep (polySubmoduleLinearMapDef I) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have hcoeff : ∀ i, i ≠ n → (p : R[X]).coeff i = 0 :=
    (poly_coeff_iff_of_ideal_lem I n p).1 hp
  have aux_sym_5181 : (⨆ (j : ℕ) (_ : j ≠ n), polySubmoduleLinearMapDef I j) ≤
      LinearMap.ker ((Polynomial.lcoeff R n).comp ((reesAlgebra I).val.toLinearMap)) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    have hx' := (poly_coeff_iff_of_ideal_lem I j x).1 hx n (Ne.symm hj)
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using hx'
  have hpn : (p : R[X]).coeff n = 0 := by
    have h := aux_sym_5181 hp'
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using h
  have hp0 : (p : R[X]) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using hcoeff i hi
  exact Subtype.ext (by simpa using hp0)

private theorem poly_coeff_mem_of_ideal_lem (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((p : R[X])).coeff i ∈ I ^ i := p.2 i

private theorem poly_mem_of_ideal_lem (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    (⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : ↥(reesAlgebra I))
      ∈ polySubmoduleLinearMapDef I n := by
  refine (poly_coeff_iff_of_ideal_lem I n _).2 fun i hi => ?_
  show (Polynomial.monomial n r : R[X]).coeff i = 0
  rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]

theorem i_sup_eq_of_ideal_lem_2 (I : Ideal R) : (⨆ n : ℕ, polySubmoduleLinearMapDef I n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have aux_sym_1515 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (poly_coeff_mem_of_ideal_lem I p i)⟩ : ↥(reesAlgebra I)) :=
    aux_sym_1515 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i
    (poly_mem_of_ideal_lem I (poly_coeff_mem_of_ideal_lem I p i))

theorem of_ideal_lem_17 (I : Ideal R) : DirectSum.IsInternal (polySubmoduleLinearMapDef I) := by
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (polySubmoduleLinearMapDef I)).2
    ⟨of_ideal_lem_11 I, i_sup_eq_of_ideal_lem_2 I⟩

private noncomputable def idealDef_55 (I : Ideal R) :
    DirectSum ℕ (fun n => ↥(polySubmoduleLinearMapDef I n)) ≃ ↥(reesAlgebra I) :=
  Equiv.ofBijective (DirectSum.coeAddMonoidHom (polySubmoduleLinearMapDef I)) (of_ideal_lem_17 I)

private theorem of_ideal_lem_63 (I : Ideal R) :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (polySubmoduleLinearMapDef I))
      ⇑(idealDef_55 I).symm :=
  fun x => (idealDef_55 I).apply_symm_apply x

private theorem of_ideal_lem_8 (I : Ideal R) :
    Function.RightInverse (DirectSum.coeAddMonoidHom (polySubmoduleLinearMapDef I))
      ⇑(idealDef_55 I).symm :=
  fun x => (idealDef_55 I).symm_apply_apply x

noncomputable instance h_step_44477 (I : Ideal R) :
    GradedAlgebra (polySubmoduleLinearMapDef I) where
  __ := h_step_25108 I
  decompose' := ⇑(idealDef_55 I).symm
  left_inv := of_ideal_lem_63 I
  right_inv := of_ideal_lem_8 I

theorem alg_hom_mem_of_ideal_lem_3 (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r ∈ polySubmoduleLinearMapDef I 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (mem_of_ideal_lem_47 I)

noncomputable def polyIdealDef_2 (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ↥(reesAlgebra I) :=
  ⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩

@[simp] theorem poly_eq_of_ideal_lem (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ((polyIdealDef_2 I n r hr : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial n r := rfl

theorem mem_of_ideal_lem_11 (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    polyIdealDef_2 I n r hr ∈ polySubmoduleLinearMapDef I n := by
  rw [poly_iff_of_ideal_lem]
  exact ⟨r, hr, poly_eq_of_ideal_lem I n r hr⟩

noncomputable def idealDef_61 (I : Ideal R) (a : R) (ha : a ∈ I) : ↥(reesAlgebra I) :=
  polyIdealDef_2 I 1 a (mem_of_ideal_lem_61 I ha)

@[simp] theorem poly_eq_of_ideal_lem_6 (I : Ideal R) (a : R) (ha : a ∈ I) :
    ((idealDef_61 I a ha : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 a := rfl

theorem mem_of_ideal_lem_31 (I : Ideal R) {a : R} (ha : a ∈ I) :
    idealDef_61 I a ha ∈ polySubmoduleLinearMapDef I 1 :=
  mem_of_ideal_lem_11 I (mem_of_ideal_lem_61 I ha)

noncomputable def idealDef_40 (I : Ideal R) (a : ↥I) : ↥(reesAlgebra I) :=
  idealDef_61 I (a : R) a.2

@[simp] theorem poly_eq_of_ideal_lem_2 (I : Ideal R) (a : ↥I) :
    ((idealDef_40 I a : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 (a : R) := rfl

theorem mem_of_ideal_lem_8 (I : Ideal R) (a : ↥I) : idealDef_40 I a ∈ polySubmoduleLinearMapDef I 1 :=
  mem_of_ideal_lem_31 I a.2

private noncomputable def polyIdealCoeffDef_3 (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ↥(reesAlgebra I) :=
  polyIdealDef_2 I i ((p : R[X]).coeff i) (poly_coeff_mem_of_ideal_lem I p i)

private theorem poly_coeff_eq_of_ideal_lem (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((polyIdealCoeffDef_3 I p i : ↥(reesAlgebra I)) : R[X])
      = Polynomial.monomial i ((p : R[X]).coeff i) := rfl

private theorem mem_of_ideal_lem_3 (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    polyIdealCoeffDef_3 I p i ∈ polySubmoduleLinearMapDef I i := by
  refine (poly_coeff_iff_of_ideal_lem I i _).2 fun j hj => ?_
  rw [poly_coeff_eq_of_ideal_lem, Polynomial.coeff_monomial, if_neg (Ne.symm hj)]

private theorem poly_sum_eq_of_ideal_lem (I : Ideal R) (p : ↥(reesAlgebra I)) :
    p = ∑ i ∈ (p : R[X]).support, polyIdealCoeffDef_3 I p i := by
  have aux_sym_1515 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  exact aux_sym_1515 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)

private theorem poly_ideal_eq_lem_6 (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ (n + 1) →
      ∀ x : ↥(reesAlgebra I), (x : R[X]) = Polynomial.monomial (n + 1) r →
        x ∈ Ideal.span (Set.range (idealDef_40 I)) := by
  intro n
  induction n with
  | zero =>
    intro r hr x hx
    have hr' : r ∈ I := by simpa using hr
    have hxe : x = idealDef_40 I ⟨r, hr'⟩ := Subtype.ext (hx.trans rfl)
    rw [hxe]
    exact Ideal.subset_span (Set.mem_range_self _)
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on'
      (C := fun s _ => ∀ x : ↥(reesAlgebra I),
        (x : R[X]) = Polynomial.monomial (n + 1 + 1) s →
          x ∈ Ideal.span (Set.range (idealDef_40 I))) ?_ ?_ hr
    · intro m hm a ha x hx
      have hy : polyIdealDef_2 I (n + 1) m hm ∈ Ideal.span (Set.range (idealDef_40 I)) :=
        ih m hm (polyIdealDef_2 I (n + 1) m hm) rfl
      have aux_sym_8282 : ((polyIdealDef_2 I (n + 1) m hm * idealDef_40 I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
          = Polynomial.monomial (n + 1 + 1) (m * a) := by
        show (Polynomial.monomial (n + 1) m : R[X]) * Polynomial.monomial 1 a
            = Polynomial.monomial (n + 1 + 1) (m * a)
        rw [Polynomial.monomial_mul_monomial]
      have hxe : x = polyIdealDef_2 I (n + 1) m hm * idealDef_40 I ⟨a, ha⟩ :=
        Subtype.ext (hx.trans aux_sym_8282.symm)
      rw [hxe]
      exact Ideal.mul_mem_right _ _ hy
    · intro s hs t ht hs' ht' x hx
      have aux_sym_4595 : s ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact hs
      have htm : t ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact ht
      have hxe : x = polyIdealDef_2 I (n + 1 + 1) s aux_sym_4595
          + polyIdealDef_2 I (n + 1 + 1) t htm := by
        refine Subtype.ext ?_
        show (x : R[X]) = Polynomial.monomial (n + 1 + 1) s + Polynomial.monomial (n + 1 + 1) t
        rw [hx]
        exact map_add (Polynomial.monomial (R := R) (n + 1 + 1)) s t
      rw [hxe]
      exact add_mem (hs' _ rfl) (ht' _ rfl)

theorem ideal_le_lem_38 (I : Ideal R) :
    (HomogeneousIdeal.irrelevant (polySubmoduleLinearMapDef I)).toIdeal ≤
      Ideal.span (Set.range (idealDef_40 I)) := by
  intro p hp
  have hp1 : p ∈ HomogeneousIdeal.irrelevant (polySubmoduleLinearMapDef I) := hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp1
  have hsum : p = ∑ i ∈ (p : R[X]).support, polyIdealCoeffDef_3 I p i := poly_sum_eq_of_ideal_lem I p
  have h_step_20756 : (GradedRing.proj (polySubmoduleLinearMapDef I) 0)
        (∑ i ∈ (p : R[X]).support, polyIdealCoeffDef_3 I p i)
      = ∑ i ∈ (p : R[X]).support, (GradedRing.proj (polySubmoduleLinearMapDef I) 0) (polyIdealCoeffDef_3 I p i) :=
    map_sum (GradedRing.proj (polySubmoduleLinearMapDef I) 0) (fun i => polyIdealCoeffDef_3 I p i)
      ((p : R[X]).support)
  have h_step_19241 : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (polySubmoduleLinearMapDef I) 0) (polyIdealCoeffDef_3 I p i) = 0 := by
    rw [← h_step_20756, ← hsum]
    exact hp1
  have h_step_13455 : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (polySubmoduleLinearMapDef I) 0) (polyIdealCoeffDef_3 I p i)
      = (GradedRing.proj (polySubmoduleLinearMapDef I) 0) (polyIdealCoeffDef_3 I p 0) := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h0 => ?_)
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne (polySubmoduleLinearMapDef I) (mem_of_ideal_lem_3 I p i) hi
    · have hc : (p : R[X]).coeff 0 = 0 :=
        not_not.mp (fun h => h0 (Polynomial.mem_support_iff.mpr h))
      have hz : polyIdealCoeffDef_3 I p 0 = 0 := by
        refine Subtype.ext ?_
        show Polynomial.monomial 0 ((p : R[X]).coeff 0) = (0 : R[X])
        rw [hc, map_zero]
      rw [hz, map_zero]
  have h_step_18726 : polyIdealCoeffDef_3 I p 0 = 0 := by
    have h1 : (GradedRing.proj (polySubmoduleLinearMapDef I) 0) (polyIdealCoeffDef_3 I p 0) = 0 := by
      rw [← h_step_13455]
      exact h_step_19241
    rw [GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same (polySubmoduleLinearMapDef I) (mem_of_ideal_lem_3 I p 0)] at h1
    exact h1
  rw [hsum]
  refine sum_mem fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [h_step_18726]
    exact zero_mem _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact poly_ideal_eq_lem_6 I k ((p : R[X]).coeff (k + 1))
      (poly_coeff_mem_of_ideal_lem I p (k + 1)) (polyIdealCoeffDef_3 I p (k + 1))
      (poly_coeff_eq_of_ideal_lem I p (k + 1))

private theorem poly_eq_of_ideal_lem_7 (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ n →
      ∃ x : ↥(reesAlgebra I), x ∈ Algebra.adjoin R (Set.range (idealDef_40 I)) ∧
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
      refine ⟨x * idealDef_40 I ⟨b, hb⟩,
        mul_mem hx (Algebra.subset_adjoin ⟨⟨b, hb⟩, rfl⟩), ?_⟩
      have hcoe : ((x * idealDef_40 I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X])
          = (x : R[X]) * ((idealDef_40 I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) := rfl
      have hg : ((idealDef_40 I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 b := rfl
      rw [hcoe, hxv, hg, Polynomial.monomial_mul_monomial]
    · rintro u v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
      refine ⟨x + y, add_mem hx hy, ?_⟩
      have h_step_39357 : ((x + y : ↥(reesAlgebra I)) : R[X]) = (x : R[X]) + (y : R[X]) := rfl
      rw [h_step_39357, hxv, hyv, map_add]

theorem eq_of_ideal_lem_40 (I : Ideal R) :
    Algebra.adjoin R (Set.range (idealDef_40 I)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p => ?_
  have aux_sym_1515 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (poly_coeff_mem_of_ideal_lem I p i)⟩ : ↥(reesAlgebra I)) :=
    aux_sym_1515 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  refine sum_mem fun i _ => ?_
  obtain ⟨x, hx, hxv⟩ :=
    poly_eq_of_ideal_lem_7 I i ((p : R[X]).coeff i)
      (poly_coeff_mem_of_ideal_lem I p i)
  have hxe : x = (⟨Polynomial.monomial i ((p : R[X]).coeff i),
      reesAlgebra.monomial_mem.mpr (poly_coeff_mem_of_ideal_lem I p i)⟩ : ↥(reesAlgebra I)) :=
    Subtype.ext hxv
  subst hxe
  exact hx

private theorem poly_ideal_eq_lem_4 (I : Ideal R) (m : ℕ) (r : R)
    (hr : r ∈ I ^ (m + 1)) :
    ∃ q ∈ Ideal.span (Set.range (idealDef_40 I)), (q : R[X]) = Polynomial.monomial (m + 1) r := by
  rw [pow_succ] at hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro x hx a ha
    refine ⟨polyIdealDef_2 I m x hx * idealDef_40 I ⟨a, ha⟩,
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)), ?_⟩
    show ((polyIdealDef_2 I m x hx : ↥(reesAlgebra I)) : R[X])
        * ((idealDef_40 I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x * ((⟨a, ha⟩ : ↥I) : R))
    rw [poly_eq_of_ideal_lem, poly_eq_of_ideal_lem_2, Polynomial.monomial_mul_monomial]
  · rintro x y ⟨qx, h_step_14307, hx⟩ ⟨h_step_6418, h_step_31961, hy⟩
    refine ⟨qx + h_step_6418, Ideal.add_mem _ h_step_14307 h_step_31961, ?_⟩
    show ((qx : ↥(reesAlgebra I)) : R[X]) + ((h_step_6418 : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x + y)
    rw [hx, hy, map_add]

theorem ideal_mem_lem (I : Ideal R) {n : ℕ} (hn : 0 < n) {r : R}
    (hr : r ∈ I ^ n) :
    polyIdealDef_2 I n r hr ∈ Ideal.span (Set.range (idealDef_40 I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨q, hq, hcoe⟩ := poly_ideal_eq_lem_4 I m r hr
  have h_step_12378 : polyIdealDef_2 I (m + 1) r hr = q :=
    Subtype.ext (by
      show Polynomial.monomial (m + 1) r = (q : R[X])
      exact hcoe.symm)
  rw [h_step_12378]
  exact hq

noncomputable def idealDef_83 (I : Ideal R) (a : ↥I) : ↥(polySubmoduleLinearMapDef I 1) :=
  ⟨idealDef_40 I a, mem_of_ideal_lem_8 I a⟩

private theorem eq_of_ideal_lem_50 (I : Ideal R) (a b : ↥I) :
    idealDef_83 I (a + b) = idealDef_83 I a + idealDef_83 I b := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 1 ((a : R) + (b : R)) : R[X])
      = Polynomial.monomial 1 (a : R) + Polynomial.monomial 1 (b : R)
  rw [map_add]

private theorem eq_of_ideal_lem_47 (I : Ideal R) (r : R) (a : ↥I) :
    idealDef_83 I (r • a) = r • idealDef_83 I a := by
  have key : (Polynomial.monomial 1 ((r • a : ↥I) : R) : R[X])
      = r • (Polynomial.monomial 1 ((a : ↥I) : R) : R[X]) := by
    simp [Polynomial.smul_monomial]
  exact Subtype.ext (Subtype.ext key)

noncomputable def linearMapIdealDef_2 (I : Ideal R) : ↥I →ₗ[R] ↥(polySubmoduleLinearMapDef I 1) where
  toFun := idealDef_83 I
  map_add' := eq_of_ideal_lem_50 I
  map_smul' := fun r a => eq_of_ideal_lem_47 I r a

noncomputable def idealDef_87 (I : Ideal R) (r : R) : ↥(polySubmoduleLinearMapDef I 0) :=
  ⟨polyIdealDef_2 I 0 r (mem_of_ideal_lem_46 I r),
    mem_of_ideal_lem_11 I (mem_of_ideal_lem_46 I r)⟩

private theorem eq_of_ideal_lem (I : Ideal R) : idealDef_87 I 1 = 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (1 : R) : R[X]) = _
  exact Polynomial.monomial_zero_one

private theorem eq_of_ideal_lem_49 (I : Ideal R) (r s : R) :
    idealDef_87 I (r * s) = idealDef_87 I r * idealDef_87 I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r * s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) * (Polynomial.monomial 0 s : R[X])
  exact (Polynomial.monomial_mul_monomial 0 0 r s).symm

private theorem eq_zero_of_ideal_lem (I : Ideal R) : idealDef_87 I 0 = 0 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (0 : R) : R[X]) = 0
  rw [map_zero]

private theorem eq_of_ideal_lem_22 (I : Ideal R) (r s : R) :
    idealDef_87 I (r + s) = idealDef_87 I r + idealDef_87 I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r + s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) + (Polynomial.monomial 0 s : R[X])
  exact map_add (Polynomial.monomial (R := R) 0) r s

noncomputable def idealRingHomDef_5 (I : Ideal R) : R →+* ↥(polySubmoduleLinearMapDef I 0) where
  toFun := idealDef_87 I
  map_one' := eq_of_ideal_lem I
  map_mul' := eq_of_ideal_lem_49 I
  map_zero' := eq_zero_of_ideal_lem I
  map_add' := eq_of_ideal_lem_22 I

@[simp] theorem poly_eq_of_ideal_lem_4 (I : Ideal R) (r : R) :
    ((idealRingHomDef_5 I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  show (Polynomial.monomial 0 r : R[X]) = Polynomial.C r
  simp

theorem injective_of_ideal_lem (I : Ideal R) :
    Function.Injective (idealRingHomDef_5 I) := by
  intro r s h
  have h1 := congrArg (fun x : ↥(polySubmoduleLinearMapDef I 0) => ((x : ↥(reesAlgebra I)) : R[X])) h
  have h2 : (Polynomial.monomial 0 r : R[X]) = Polynomial.monomial 0 s := h1
  have h3 : (Polynomial.monomial 0 r : R[X]).coeff 0 = (Polynomial.monomial 0 s : R[X]).coeff 0 :=
    congrArg (fun p : R[X] => p.coeff 0) h2
  simpa using h3

theorem surjective_of_ideal_lem (I : Ideal R) :
    Function.Surjective (idealRingHomDef_5 I) := by
  rintro ⟨x, hx⟩
  have aux_sym_8282 : ∀ i, i ≠ 0 → ((x : ↥(reesAlgebra I)) : R[X]).coeff i = 0 :=
    (poly_coeff_iff_of_ideal_lem I 0 x).1 hx
  refine ⟨((x : ↥(reesAlgebra I)) : R[X]).coeff 0, Subtype.ext (Subtype.ext ?_)⟩
  show (Polynomial.monomial 0 (((x : ↥(reesAlgebra I)) : R[X]).coeff 0) : R[X])
      = ((x : ↥(reesAlgebra I)) : R[X])
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
    exact (aux_sym_8282 i hi).symm

theorem bijective_of_ideal_lem_2 (I : Ideal R) :
    Function.Bijective (idealRingHomDef_5 I) :=
  ⟨injective_of_ideal_lem I, surjective_of_ideal_lem I⟩

noncomputable def idealRingHomDef_13 (I : Ideal R) : R ≃+* ↥(polySubmoduleLinearMapDef I 0) :=
  RingEquiv.ofBijective (idealRingHomDef_5 I) (bijective_of_ideal_lem_2 I)

@[simp] theorem eq_of_ideal_lem_79 (I : Ideal R) (r : R) :
    idealRingHomDef_13 I r = idealRingHomDef_5 I r := rfl

theorem poly_eq_of_ideal_lem_5 (I : Ideal R) (r : R) :
    ((idealRingHomDef_13 I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  simp only [eq_of_ideal_lem_79, poly_eq_of_ideal_lem_4]

end AuxNs6572

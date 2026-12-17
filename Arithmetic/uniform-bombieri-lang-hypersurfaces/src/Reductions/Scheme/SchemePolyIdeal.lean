import Mathlib
import Reductions.Polynomial.PolySubmoduleLinearMapMem

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

universe u

variable {R : Type u} [CommRing R]

private theorem poly_of_ideal_lem (I : Ideal R) (a : ↥I) :
    ((idealDef_40 I a : ↥(reesAlgebra I)) : Polynomial R) =
      Polynomial.C (a : R) * Polynomial.X := by
  rw [poly_eq_of_ideal_lem_2, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]

private theorem localization_iff_of_submonoid_lem {A : Type u} [CommRing A] {M : Submonoid A} (x : A)
    (s : ↥M) : Localization.mk x s = (0 : Localization M) ↔ ∃ c : ↥M, (c : A) * x = 0 := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_eq_zero_iff x s

noncomputable def schemeIdealDef_5 (I : Ideal R) : Scheme.{u} :=
  AlgebraicGeometry.Proj (polySubmoduleLinearMapDef I)

theorem eq_of_ideal_lem_26 (I : Ideal R) :
    schemeIdealDef_5 I = AlgebraicGeometry.Proj (polySubmoduleLinearMapDef I) := rfl

namespace SchemePolyNs

noncomputable def schemeIdealRingHomDef (I : Ideal R) :
    schemeIdealDef_5 I ⟶ AlgebraicGeometry.Spec (CommRingCat.of R) :=
  AlgebraicGeometry.Proj.toSpecZero (polySubmoduleLinearMapDef I) ≫
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom
        ((idealRingHomDef_13 I : R ≃+* ↥(polySubmoduleLinearMapDef I 0)) : R →+* ↥(polySubmoduleLinearMapDef I 0)))

theorem scheme_ring_hom_of_ideal_lem (I : Ideal R) :
    schemeIdealRingHomDef I =
      AlgebraicGeometry.Proj.toSpecZero (polySubmoduleLinearMapDef I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((idealRingHomDef_13 I : R ≃+* ↥(polySubmoduleLinearMapDef I 0)) : R →+* ↥(polySubmoduleLinearMapDef I 0))) := rfl

end SchemePolyNs

noncomputable def schemeIdealDef (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.Spec
        (CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a))) ⟶
      schemeIdealDef_5 I :=
  AlgebraicGeometry.Proj.awayι (polySubmoduleLinearMapDef I) (idealDef_40 I a) (mem_of_ideal_lem_8 I a)
    Nat.one_pos

theorem of_ideal_lem_76 (I : Ideal R) (a : ↥I) :
    schemeIdealDef I a =
      AlgebraicGeometry.Proj.awayι (polySubmoduleLinearMapDef I) (idealDef_40 I a) (mem_of_ideal_lem_8 I a)
        Nat.one_pos := rfl

instance h_step_10846 (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.IsOpenImmersion (schemeIdealDef I a) :=
  inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
    (AlgebraicGeometry.Proj.awayι (polySubmoduleLinearMapDef I) (idealDef_40 I a) (mem_of_ideal_lem_8 I a)
      Nat.one_pos))

theorem of_ideal_lem_87 (I : Ideal R) (a : ↥I) :
    (schemeIdealDef I a).opensRange =
      AlgebraicGeometry.Proj.basicOpen (polySubmoduleLinearMapDef I) (idealDef_40 I a) :=
  AlgebraicGeometry.Proj.opensRange_awayι ..

theorem i_sup_eq_of_ideal_lem (I : Ideal R) :
    (⨆ a : ↥I, AlgebraicGeometry.Proj.basicOpen (polySubmoduleLinearMapDef I) (idealDef_40 I a)) = ⊤ := by
  apply AlgebraicGeometry.Proj.iSup_basicOpen_eq_top
  exact ideal_le_lem_38 I

private theorem mem_of_ideal_lem_25 (I : Ideal R) (x : ↥(schemeIdealDef_5 I)) :
    ∃ a : ↥I, x ∈ Set.range (schemeIdealDef I a).base := by
  have h2 : (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (polySubmoduleLinearMapDef I) (idealDef_40 I a) :
          (AlgebraicGeometry.Proj (polySubmoduleLinearMapDef I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (polySubmoduleLinearMapDef I)))) = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_iSup, i_sup_eq_of_ideal_lem]
    simp
  have hx : x ∈ (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (polySubmoduleLinearMapDef I) (idealDef_40 I a) :
          (AlgebraicGeometry.Proj (polySubmoduleLinearMapDef I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (polySubmoduleLinearMapDef I)))) := by
    rw [h2]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  refine ⟨a, ?_⟩
  have hs : Set.range (schemeIdealDef I a).base =
      ((AlgebraicGeometry.Proj.basicOpen (polySubmoduleLinearMapDef I) (idealDef_40 I a) :
          (AlgebraicGeometry.Proj (polySubmoduleLinearMapDef I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (polySubmoduleLinearMapDef I))) :=
    congrArg (fun U : (schemeIdealDef_5 I).Opens => (U : Set ↥(schemeIdealDef_5 I)))
      (of_ideal_lem_87 I a)
  rw [hs]
  exact ha

noncomputable def idealDef_25 (I : Ideal R) : (schemeIdealDef_5 I).AffineOpenCover where
  I₀ := ↥I
  X a := CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a))
  f a := schemeIdealDef I a
  idx x := (mem_of_ideal_lem_25 I x).choose
  covers x := (mem_of_ideal_lem_25 I x).choose_spec
  map_prop a := h_step_10846 I a

noncomputable def ringHomDef_81 (I : Ideal R) (a : ↥I) :
    R →+* HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a) :=
  (HomogeneousLocalization.fromZeroRingHom (polySubmoduleLinearMapDef I)
      (Submonoid.powers (idealDef_40 I a))).comp
    ((idealRingHomDef_13 I : R ≃+* ↥(polySubmoduleLinearMapDef I 0)) : R →+* ↥(polySubmoduleLinearMapDef I 0))

theorem submonoid_of_ideal_lem (I : Ideal R) (a : ↥I) (r : R) :
    ringHomDef_81 I a r =
      HomogeneousLocalization.fromZeroRingHom (polySubmoduleLinearMapDef I) (Submonoid.powers (idealDef_40 I a))
        (idealRingHomDef_13 I r) := rfl

private theorem localization_submonoid_of_ideal_lem (I : Ideal R) (a : ↥I) (r : R) :
    HomogeneousLocalization.val (ringHomDef_81 I a r) =
      Localization.mk ((idealRingHomDef_13 I r : ↥(reesAlgebra I)))
        (1 : ↥(Submonoid.powers (idealDef_40 I a))) := rfl

noncomputable instance SchemePolyNs.h_step_56027 (I : Ideal R) (a : ↥I) :
    Algebra R (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) :=
  RingHom.toAlgebra (ringHomDef_81 I a)

theorem alg_hom_of_ideal_lem_3 (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _ _
        (SchemePolyNs.h_step_56027 I a) =
      ringHomDef_81 I a := rfl

theorem alg_hom_of_ideal_lem_5 (I : Ideal R) (a : ↥I) (r : R) :
    @algebraMap R (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _ _
        (SchemePolyNs.h_step_56027 I a) r =
      ringHomDef_81 I a r := rfl

theorem scheme_alg_hom_of_ideal_lem (I : Ideal R) (a : ↥I) :
    schemeIdealDef I a ≫ SchemePolyNs.schemeIdealRingHomDef I =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _ _
            (SchemePolyNs.h_step_56027 I a))) := by
  show AlgebraicGeometry.Proj.awayι (polySubmoduleLinearMapDef I) (idealDef_40 I a) (mem_of_ideal_lem_8 I a)
        Nat.one_pos ≫
      (AlgebraicGeometry.Proj.toSpecZero (polySubmoduleLinearMapDef I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((idealRingHomDef_13 I : R ≃+* ↥(polySubmoduleLinearMapDef I 0)) : R →+* ↥(polySubmoduleLinearMapDef I 0)))) =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _ _
            (SchemePolyNs.h_step_56027 I a)))
  rw [← Category.assoc, AlgebraicGeometry.Proj.awayι_toSpecZero,
    ← AlgebraicGeometry.Spec.map_comp]
  rfl

private theorem mem_of_ideal_lem_15 (I : Ideal R) (a : ↥I) :
    idealDef_40 I a ^ 1 ∈ polySubmoduleLinearMapDef I 1 := by
  rw [pow_one]
  exact mem_of_ideal_lem_8 I a

private theorem submonoid_mem_of_ideal_lem (I : Ideal R) (a : ↥I) :
    idealDef_40 I a ^ 1 ∈ Submonoid.powers (idealDef_40 I a) :=
  Submonoid.pow_mem _ (Submonoid.mem_powers _) 1

noncomputable def idealDef_32 (I : Ideal R) (a b : ↥I) :
    HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨idealDef_40 I b, mem_of_ideal_lem_8 I b⟩
      den := ⟨idealDef_40 I a ^ 1, mem_of_ideal_lem_15 I a⟩
      den_mem := submonoid_mem_of_ideal_lem I a }

theorem of_ideal_lem_36 (I : Ideal R) (a b : ↥I) :
    idealDef_32 I a b =
      HomogeneousLocalization.mk
        { deg := 1
          num := ⟨idealDef_40 I b, mem_of_ideal_lem_8 I b⟩
          den := ⟨idealDef_40 I a ^ 1, mem_of_ideal_lem_15 I a⟩
          den_mem := submonoid_mem_of_ideal_lem I a } := rfl

theorem eq_of_ideal_lem_59 (I : Ideal R) (a b : ↥I) :
    ringHomDef_81 I a (b : R) = idealDef_32 I a b * ringHomDef_81 I a (a : R) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    localization_submonoid_of_ideal_lem, localization_submonoid_of_ideal_lem, of_ideal_lem_36, HomogeneousLocalization.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  push_cast [poly_of_ideal_lem, poly_eq_of_ideal_lem_5]
  ring

theorem alg_hom_of_ideal_lem_4 (I : Ideal R) (a b : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _ _
        (SchemePolyNs.h_step_56027 I a) (b : R) =
      idealDef_32 I a b *
        @algebraMap R (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _ _
          (SchemePolyNs.h_step_56027 I a) (a : R) :=
  eq_of_ideal_lem_59 I a b

theorem ideal_eq_lem_19 (I : Ideal R) (a : ↥I) :
    Ideal.map (ringHomDef_81 I a) I = Ideal.span {ringHomDef_81 I a (a : R)} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨idealDef_32 I a ⟨x, hx⟩, (eq_of_ideal_lem_59 I a ⟨x, hx⟩).symm⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ a.2

theorem ideal_alg_hom_lem_4 (I : Ideal R) (a : ↥I) :
    Ideal.map
        (@algebraMap R (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _ _
          (SchemePolyNs.h_step_56027 I a)) I =
      Ideal.span
        {@algebraMap R (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _ _
          (SchemePolyNs.h_step_56027 I a) (a : R)} :=
  ideal_eq_lem_19 I a

theorem mem_of_ideal_lem_39 (I : Ideal R) (a : ↥I) :
    ringHomDef_81 I a (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) := by
  have key : ∀ z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a),
      ringHomDef_81 I a (a : R) * z = 0 → z = 0 := by
    intro z hz
    have hz' : HomogeneousLocalization.val (ringHomDef_81 I a (a : R) * z) = 0 := by
      rw [hz, HomogeneousLocalization.val_zero]
    rw [HomogeneousLocalization.val_mul, localization_submonoid_of_ideal_lem,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul,
      localization_iff_of_submonoid_lem] at hz'
    obtain ⟨c, hc⟩ := hz'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, idealDef_40 I a ^ m = (c : ↥(reesAlgebra I)) := c.2
    rw [← hm] at hc
    have hP : idealDef_40 I a ^ (m + 1) * HomogeneousLocalization.num z = 0 := by
      apply Subtype.ext
      have h1 := congrArg (fun p : ↥(reesAlgebra I) => (p : Polynomial R)) hc
      push_cast [poly_of_ideal_lem, poly_eq_of_ideal_lem_5] at h1
      push_cast [poly_of_ideal_lem]
      linear_combination (Polynomial.X : Polynomial R) * h1
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
      HomogeneousLocalization.eq_num_div_den z, localization_iff_of_submonoid_lem]
    exact ⟨⟨idealDef_40 I a ^ (m + 1), Submonoid.pow_mem _ (Submonoid.mem_powers _) (m + 1)⟩, hP⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm (ringHomDef_81 I a (a : R)) z).trans hz)⟩

theorem alg_hom_mem_of_ideal_lem_6 (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _ _
        (SchemePolyNs.h_step_56027 I a) (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) :=
  mem_of_ideal_lem_39 I a

end AuxNs6572

import Mathlib
import Reductions.MatrixLinear.SchemesCurvesNs936IdealMem226

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

universe u

variable {R : Type u} [CommRing R]

private theorem poly_eq_of_ideal_lem_16 (I : Ideal R) (a : ↥I) :
    ((polyIdealIdealDef I a : ↥(reesAlgebra I)) : Polynomial R) =
      Polynomial.C (a : R) * Polynomial.X := by
  rw [poly_eq_of_ideal_lem_4, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]

private theorem schemes_curves_eq_zero_lem_72 {A : Type u} [CommRing A] {M : Submonoid A} (x : A)
    (s : ↥M) : Localization.mk x s = (0 : Localization M) ↔ ∃ c : ↥M, (c : A) * x = 0 := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_eq_zero_iff x s

noncomputable def idealSchemeIdealDef_6 (I : Ideal R) : Scheme.{u} :=
  AlgebraicGeometry.Proj (polySubmoduleIdealDef I)

theorem schemes_curves_eq_of_ideal_lem_132 (I : Ideal R) :
    idealSchemeIdealDef_6 I = AlgebraicGeometry.Proj (polySubmoduleIdealDef I) := rfl

namespace SchemesCurvesNs310

noncomputable def idealDef_60 (I : Ideal R) :
    idealSchemeIdealDef_6 I ⟶ AlgebraicGeometry.Spec (CommRingCat.of R) :=
  AlgebraicGeometry.Proj.toSpecZero (polySubmoduleIdealDef I) ≫
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom
        ((idealBijIdealDef I : R ≃+* ↥(polySubmoduleIdealDef I 0)) : R →+* ↥(polySubmoduleIdealDef I 0)))

theorem schemes_curves_eq_of_ideal_lem_196 (I : Ideal R) :
    idealDef_60 I =
      AlgebraicGeometry.Proj.toSpecZero (polySubmoduleIdealDef I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((idealBijIdealDef I : R ≃+* ↥(polySubmoduleIdealDef I 0)) : R →+* ↥(polySubmoduleIdealDef I 0))) := rfl

end SchemesCurvesNs310

noncomputable def idealDef_34 (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.Spec
        (CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a))) ⟶
      idealSchemeIdealDef_6 I :=
  AlgebraicGeometry.Proj.awayι (polySubmoduleIdealDef I) (polyIdealIdealDef I a) (ideal_mem_lem_16 I a)
    Nat.one_pos

theorem schemes_curves_eq_of_ideal_lem_322 (I : Ideal R) (a : ↥I) :
    idealDef_34 I a =
      AlgebraicGeometry.Proj.awayι (polySubmoduleIdealDef I) (polyIdealIdealDef I a) (ideal_mem_lem_16 I a)
        Nat.one_pos := rfl

instance h_step_hyp_12306 (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.IsOpenImmersion (idealDef_34 I a) :=
  inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
    (AlgebraicGeometry.Proj.awayι (polySubmoduleIdealDef I) (polyIdealIdealDef I a) (ideal_mem_lem_16 I a)
      Nat.one_pos))

theorem schemes_curves_eq_of_ideal_lem_378 (I : Ideal R) (a : ↥I) :
    (idealDef_34 I a).opensRange =
      AlgebraicGeometry.Proj.basicOpen (polySubmoduleIdealDef I) (polyIdealIdealDef I a) :=
  AlgebraicGeometry.Proj.opensRange_awayι ..

theorem schemes_curves_eq_of_ideal_lem_116 (I : Ideal R) :
    (⨆ a : ↥I, AlgebraicGeometry.Proj.basicOpen (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) = ⊤ := by
  apply AlgebraicGeometry.Proj.iSup_basicOpen_eq_top
  exact ideal_le_lem_106 I

private theorem schemes_curves_mem_of_ideal_lem_36 (I : Ideal R) (x : ↥(idealSchemeIdealDef_6 I)) :
    ∃ a : ↥I, x ∈ Set.range (idealDef_34 I a).base := by
  have h2 : (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (polySubmoduleIdealDef I) (polyIdealIdealDef I a) :
          (AlgebraicGeometry.Proj (polySubmoduleIdealDef I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (polySubmoduleIdealDef I)))) = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_iSup, schemes_curves_eq_of_ideal_lem_116]
    simp
  have hx : x ∈ (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (polySubmoduleIdealDef I) (polyIdealIdealDef I a) :
          (AlgebraicGeometry.Proj (polySubmoduleIdealDef I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (polySubmoduleIdealDef I)))) := by
    rw [h2]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  refine ⟨a, ?_⟩
  have hs : Set.range (idealDef_34 I a).base =
      ((AlgebraicGeometry.Proj.basicOpen (polySubmoduleIdealDef I) (polyIdealIdealDef I a) :
          (AlgebraicGeometry.Proj (polySubmoduleIdealDef I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (polySubmoduleIdealDef I))) :=
    congrArg (fun U : (idealSchemeIdealDef_6 I).Opens => (U : Set ↥(idealSchemeIdealDef_6 I)))
      (schemes_curves_eq_of_ideal_lem_378 I a)
  rw [hs]
  exact ha

noncomputable def idealDef_62 (I : Ideal R) : (idealSchemeIdealDef_6 I).AffineOpenCover where
  I₀ := ↥I
  X a := CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a))
  f a := idealDef_34 I a
  idx x := (schemes_curves_mem_of_ideal_lem_36 I x).choose
  covers x := (schemes_curves_mem_of_ideal_lem_36 I x).choose_spec
  map_prop a := h_step_hyp_12306 I a

noncomputable def idealDef_158 (I : Ideal R) (a : ↥I) :
    R →+* HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a) :=
  (HomogeneousLocalization.fromZeroRingHom (polySubmoduleIdealDef I)
      (Submonoid.powers (polyIdealIdealDef I a))).comp
    ((idealBijIdealDef I : R ≃+* ↥(polySubmoduleIdealDef I 0)) : R →+* ↥(polySubmoduleIdealDef I 0))

theorem schemes_curves_eq_of_ideal_lem_404 (I : Ideal R) (a : ↥I) (r : R) :
    idealDef_158 I a r =
      HomogeneousLocalization.fromZeroRingHom (polySubmoduleIdealDef I) (Submonoid.powers (polyIdealIdealDef I a))
        (idealBijIdealDef I r) := rfl

private theorem schemes_curves_eq_of_ideal_lem_498 (I : Ideal R) (a : ↥I) (r : R) :
    HomogeneousLocalization.val (idealDef_158 I a r) =
      Localization.mk ((idealBijIdealDef I r : ↥(reesAlgebra I)))
        (1 : ↥(Submonoid.powers (polyIdealIdealDef I a))) := rfl

noncomputable instance SchemesCurvesNs310.val_fld_6740 (I : Ideal R) (a : ↥I) :
    Algebra R (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) :=
  RingHom.toAlgebra (idealDef_158 I a)

theorem schemes_curves_eq_of_ideal_lem_300 (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _ _
        (SchemesCurvesNs310.val_fld_6740 I a) =
      idealDef_158 I a := rfl

theorem schemes_curves_eq_of_ideal_lem_338 (I : Ideal R) (a : ↥I) (r : R) :
    @algebraMap R (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _ _
        (SchemesCurvesNs310.val_fld_6740 I a) r =
      idealDef_158 I a r := rfl

theorem schemes_curves_eq_of_ideal_lem_82 (I : Ideal R) (a : ↥I) :
    idealDef_34 I a ≫ SchemesCurvesNs310.idealDef_60 I =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _ _
            (SchemesCurvesNs310.val_fld_6740 I a))) := by
  show AlgebraicGeometry.Proj.awayι (polySubmoduleIdealDef I) (polyIdealIdealDef I a) (ideal_mem_lem_16 I a)
        Nat.one_pos ≫
      (AlgebraicGeometry.Proj.toSpecZero (polySubmoduleIdealDef I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((idealBijIdealDef I : R ≃+* ↥(polySubmoduleIdealDef I 0)) : R →+* ↥(polySubmoduleIdealDef I 0)))) =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _ _
            (SchemesCurvesNs310.val_fld_6740 I a)))
  rw [← Category.assoc, AlgebraicGeometry.Proj.awayι_toSpecZero,
    ← AlgebraicGeometry.Spec.map_comp]
  rfl

private theorem schemes_curves_mem_of_ideal_lem_14 (I : Ideal R) (a : ↥I) :
    polyIdealIdealDef I a ^ 1 ∈ polySubmoduleIdealDef I 1 := by
  rw [pow_one]
  exact ideal_mem_lem_16 I a

private theorem schemes_curves_mem_of_ideal_lem_84 (I : Ideal R) (a : ↥I) :
    polyIdealIdealDef I a ^ 1 ∈ Submonoid.powers (polyIdealIdealDef I a) :=
  Submonoid.pow_mem _ (Submonoid.mem_powers _) 1

noncomputable def idealDef_84 (I : Ideal R) (a b : ↥I) :
    HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨polyIdealIdealDef I b, ideal_mem_lem_16 I b⟩
      den := ⟨polyIdealIdealDef I a ^ 1, schemes_curves_mem_of_ideal_lem_14 I a⟩
      den_mem := schemes_curves_mem_of_ideal_lem_84 I a }

theorem schemes_curves_eq_of_ideal_lem_168 (I : Ideal R) (a b : ↥I) :
    idealDef_84 I a b =
      HomogeneousLocalization.mk
        { deg := 1
          num := ⟨polyIdealIdealDef I b, ideal_mem_lem_16 I b⟩
          den := ⟨polyIdealIdealDef I a ^ 1, schemes_curves_mem_of_ideal_lem_14 I a⟩
          den_mem := schemes_curves_mem_of_ideal_lem_84 I a } := rfl

theorem schemes_curves_eq_of_ideal_lem_294 (I : Ideal R) (a b : ↥I) :
    idealDef_158 I a (b : R) = idealDef_84 I a b * idealDef_158 I a (a : R) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    schemes_curves_eq_of_ideal_lem_498, schemes_curves_eq_of_ideal_lem_498, schemes_curves_eq_of_ideal_lem_168, HomogeneousLocalization.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  push_cast [poly_eq_of_ideal_lem_16, poly_eq_of_ideal_lem_10]
  ring

theorem schemes_curves_eq_of_ideal_lem_306 (I : Ideal R) (a b : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _ _
        (SchemesCurvesNs310.val_fld_6740 I a) (b : R) =
      idealDef_84 I a b *
        @algebraMap R (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _ _
          (SchemesCurvesNs310.val_fld_6740 I a) (a : R) :=
  schemes_curves_eq_of_ideal_lem_294 I a b

theorem ideal_eq_lem_132 (I : Ideal R) (a : ↥I) :
    Ideal.map (idealDef_158 I a) I = Ideal.span {idealDef_158 I a (a : R)} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨idealDef_84 I a ⟨x, hx⟩, (schemes_curves_eq_of_ideal_lem_294 I a ⟨x, hx⟩).symm⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ a.2

theorem ideal_eq_lem_290 (I : Ideal R) (a : ↥I) :
    Ideal.map
        (@algebraMap R (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _ _
          (SchemesCurvesNs310.val_fld_6740 I a)) I =
      Ideal.span
        {@algebraMap R (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _ _
          (SchemesCurvesNs310.val_fld_6740 I a) (a : R)} :=
  ideal_eq_lem_132 I a

theorem schemes_curves_mem_of_ideal_lem_76 (I : Ideal R) (a : ↥I) :
    idealDef_158 I a (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) := by
  have key : ∀ z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a),
      idealDef_158 I a (a : R) * z = 0 → z = 0 := by
    intro z hz
    have hz' : HomogeneousLocalization.val (idealDef_158 I a (a : R) * z) = 0 := by
      rw [hz, HomogeneousLocalization.val_zero]
    rw [HomogeneousLocalization.val_mul, schemes_curves_eq_of_ideal_lem_498,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul,
      schemes_curves_eq_zero_lem_72] at hz'
    obtain ⟨c, hc⟩ := hz'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, polyIdealIdealDef I a ^ m = (c : ↥(reesAlgebra I)) := c.2
    rw [← hm] at hc
    have hP : polyIdealIdealDef I a ^ (m + 1) * HomogeneousLocalization.num z = 0 := by
      apply Subtype.ext
      have h1 := congrArg (fun p : ↥(reesAlgebra I) => (p : Polynomial R)) hc
      push_cast [poly_eq_of_ideal_lem_16, poly_eq_of_ideal_lem_10] at h1
      push_cast [poly_eq_of_ideal_lem_16]
      linear_combination (Polynomial.X : Polynomial R) * h1
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
      HomogeneousLocalization.eq_num_div_den z, schemes_curves_eq_zero_lem_72]
    exact ⟨⟨polyIdealIdealDef I a ^ (m + 1), Submonoid.pow_mem _ (Submonoid.mem_powers _) (m + 1)⟩, hP⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm (idealDef_158 I a (a : R)) z).trans hz)⟩

theorem schemes_curves_mem_of_ideal_lem_70 (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _ _
        (SchemesCurvesNs310.val_fld_6740 I a) (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) :=
  schemes_curves_mem_of_ideal_lem_76 I a

end SchemesCurvesNs936

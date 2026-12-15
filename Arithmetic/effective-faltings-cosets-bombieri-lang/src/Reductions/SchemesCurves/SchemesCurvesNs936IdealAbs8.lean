import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936ProdMemIdeal
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

noncomputable def SchemesCurvesNs430.idealAbsDef_8 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (I : X.IdealSheafData) (m : ℕ) : ∀ i : ℕ, (d.obj i).IdealSheafData
  | 0 => I.comap d.isoZero.hom
  | (i + 1) =>
      mvpolyPolyDef_18 ((d.idealAbsDef_8 I m i).comap (d.map i))
        (idealIdealSchemeDef_24 (d.map i) (d.center i)) m

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (I : X.IdealSheafData) (m : ℕ) :
    d.idealAbsDef_8 I m 0 = I.comap d.isoZero.hom := rfl

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1014 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ) :
    d.idealAbsDef_8 I m (i + 1) =
      mvpolyPolyDef_18 ((d.idealAbsDef_8 I m i).comap (d.map i))
        (idealIdealSchemeDef_24 (d.map i) (d.center i)) m := rfl

theorem SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_278 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ)
    (h : ∃ B : (d.obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 (d.map i) (d.center i) ^ m * B =
        (d.idealAbsDef_8 I m i).comap (d.map i)) :
    idealIdealSchemeDef_24 (d.map i) (d.center i) ^ m * d.idealAbsDef_8 I m (i + 1) =
      (d.idealAbsDef_8 I m i).comap (d.map i) := by
  rw [d.schemes_curves_eq_of_ideal_scheme_lem_1014 I m i]
  exact schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ m h

noncomputable def SchemesCurvesNs430.idealAbsDef_24 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (E : List X.IdealSheafData) : ∀ i : ℕ, List (d.obj i).IdealSheafData
  | 0 => E.map (fun D => D.comap d.isoZero.hom)
  | (i + 1) =>
      (d.idealAbsDef_24 E i).map (idealIdealSchemeDef_4 (d.map i) (d.center i)) ++
        [idealIdealSchemeDef_24 (d.map i) (d.center i)]

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (E : List X.IdealSheafData) :
    d.idealAbsDef_24 E 0 = E.map (fun D => D.comap d.isoZero.hom) := rfl

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (E : List X.IdealSheafData) (i : ℕ) :
    d.idealAbsDef_24 E (i + 1) =
      (d.idealAbsDef_24 E i).map (idealIdealSchemeDef_4 (d.map i) (d.center i)) ++
        [idealIdealSchemeDef_24 (d.map i) (d.center i)] := rfl

theorem SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_240 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (E : List X.IdealSheafData) (i : ℕ) :
    (d.idealAbsDef_24 E i).length = E.length + i := by
  induction i with
  | zero =>
      rw [d.schemes_curves_eq_of_ideal_scheme_lem_462 E, List.length_map]
      omega
  | succ j ih =>
      rw [d.schemes_curves_eq_of_ideal_scheme_lem_144 E j, List.length_append, List.length_map, ih,
        List.length_cons, List.length_nil]
      omega

structure SchemesCurvesNs430.SchemesCurvesNs808 {k : Type u} [Field k] {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : Prop where
  schemes_curves_exists_lem_46 : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
    idealIdealSchemeDef_24 (d.map i) (d.center i) ^ m * B =
      (d.idealAbsDef_8 I m i).comap (d.map i)
  prop_fld_1038 : ∀ i < d.length,
    ((d.center i).support : Set ↥(d.obj i)) ⊆ IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m
  schemes_curves_subset_lem_8 : ∀ i < d.length,
    AlgebraicGeometry.Smooth ((d.center i).subschemeι ≫ d.proj i ≫ p)
  schemes_curves_subset_lem : ∀ i < d.length,
    SchemesCurvesBaseNs2 (d.proj i ≫ p) (d.center i) (d.idealAbsDef_24 E i)

noncomputable def SchemesCurvesNs430.idealSchemeDef_92 {k : Type u} [Field k] {X : Scheme.{u}}
    (d : SchemesCurvesNs430 X) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (h : d.SchemesCurvesNs808 p I m E) : SchemesCurvesDataNs p I m E where
  toSchemesCurvesNs430 := d
  proj := d.proj
  proj_zero := d.schemes_curves_eq_lem_10
  schemes_curves_eq_lem_1588 := d.schemes_curves_eq_lem_1588
  ideal := d.idealAbsDef_8 I m
  boundary := d.idealAbsDef_24 E
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 := rfl
  boundary_zero := rfl
  prop_fld_1038 := h.prop_fld_1038
  schemes_curves_subset_lem_8 := h.schemes_curves_subset_lem_8
  schemes_curves_subset_lem := h.schemes_curves_subset_lem
  prop_fld_1732 := fun i hi => d.schemes_curves_eq_of_ideal_scheme_lem_278 I m i (h.schemes_curves_exists_lem_46 i hi)
  prop_fld_34 := fun i _ => d.schemes_curves_eq_of_ideal_scheme_lem_144 E i

section h_step_hyp_12840

variable {k : Type u} [Field k] {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
  (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
  (E : List X.IdealSheafData) (h : d.SchemesCurvesNs808 p I m E)

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_lem_3180 :
    (d.idealSchemeDef_92 p I m E h).toSchemesCurvesNs430 = d := rfl

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_lem_3320 :
    (d.idealSchemeDef_92 p I m E h).length = d.length := rfl

theorem SchemesCurvesNs430.schemes_curves_eq_lem_828 (i : ℕ) :
    (d.idealSchemeDef_92 p I m E h).obj i = d.obj i := rfl

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_lem_3296 (i : ℕ) :
    (d.idealSchemeDef_92 p I m E h).center i = d.center i := rfl

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_lem_2310 (i : ℕ) :
    (d.idealSchemeDef_92 p I m E h).map i = d.map i := rfl

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_lem_1316 (i : ℕ) :
    (d.idealSchemeDef_92 p I m E h).proj i = d.proj i := rfl

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_lem_3498 (i : ℕ) :
    (d.idealSchemeDef_92 p I m E h).ideal i = d.idealAbsDef_8 I m i := rfl

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_lem_2720 (i : ℕ) :
    (d.idealSchemeDef_92 p I m E h).boundary i = d.idealAbsDef_24 E i := rfl

@[simp]
theorem SchemesCurvesNs430.schemes_curves_eq_lem_274 :
    (d.idealSchemeDef_92 p I m E h).schemesCurvesDef_138.toSchemesCurvesNs174 = d.schemesCurvesDef_28 :=
  SchemesCurvesDataNs.schemes_curves_eq_lem_406 _

end h_step_hyp_12840

private theorem schemes_curves_le_of_ideal_lem_38 {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I ≤ J := by
  intro a ha
  have h1 : f * a ∈ Ideal.span ({f} : Set R) * J := by
    rw [← h]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) ha
  obtain ⟨z, hz, hfz⟩ := Ideal.mem_span_singleton_mul.mp h1
  have hza : a = z := ((mul_cancel_left_mem_nonZeroDivisors hf).mp hfz).symm
  rw [hza]
  exact hz

private theorem schemes_curves_eq_of_ideal_lem_108 {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I = J :=
  le_antisymm (schemes_curves_le_of_ideal_lem_38 hf h) (schemes_curves_le_of_ideal_lem_38 hf h.symm)

private theorem schemes_curves_eq_of_ideal_scheme_lem_1124 {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : SchemesCurvesNs714 F) (h : F * A = F * B) (x : ↥Y) :
    IsIdealPrimeAbsExistsPred4 A x = IsIdealPrimeAbsExistsPred4 B x := by
  obtain ⟨U, f, hxU, hf, h_step_hyp_61286⟩ := hF x
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens))) ↑(Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have : IsLocalization
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) :=
    IsAffineOpen.isLocalization_stalk U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have hnzd : (CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f ∈
      nonZeroDivisors ↑(Y.presheaf.stalk x) :=
    IsLocalization.map_nonZeroDivisors_le
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) ⟨f, hf, rfl⟩
  have h_ne_zero_hyp_1302 : IsIdealPrimeAbsExistsPred4 F x =
      Ideal.span ({(CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f} :
        Set ↑(Y.presheaf.stalk x)) := by
    rw [ideal_eq_lem_140 F x U hxU, h_step_hyp_61286, Ideal.map_span, Set.image_singleton]
  have hmul : IsIdealPrimeAbsExistsPred4 F x * IsIdealPrimeAbsExistsPred4 A x = IsIdealPrimeAbsExistsPred4 F x * IsIdealPrimeAbsExistsPred4 B x := by
    rw [← schemes_curves_eq_of_ideal_lem_438, ← schemes_curves_eq_of_ideal_lem_438, h]
  rw [h_ne_zero_hyp_1302] at hmul
  exact schemes_curves_eq_of_ideal_lem_108 hnzd hmul

private theorem schemes_curves_eq_of_ideal_scheme_lem_698 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ x : ↥Y, IsIdealPrimeAbsExistsPred4 A x = IsIdealPrimeAbsExistsPred4 B x) : A = B := by
  apply Scheme.IdealSheafData.ext
  funext V
  apply Ideal.eq_of_localization_maximal
  intro P hP
  have : P.IsPrime := hP.isPrime
  have hx : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈ (V : Y.Opens) := by
    have hr : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈
        Set.range (IsAffineOpen.fromSpec V.2) := Set.mem_range_self _
    rw [IsAffineOpen.range_fromSpec V.2] at hr
    exact hr
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf
      (⟨IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _), hx⟩ : ↥(V : Y.Opens))
  have : IsLocalization P.primeCompl
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    IsAffineOpen.isLocalization_stalk' V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) hx
  have key := h (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))
  rw [ideal_eq_lem_140 A _ V hx, ideal_eq_lem_140 B _ V hx] at key
  exact IsLocalization.ideal_eq_lem_86 P.primeCompl key

theorem schemes_curves_prop_of_ideal_scheme_lem_522 {X' X : Scheme.{u}} {f : X' ⟶ X}
    {Z : X.IdealSheafData} (h : SchemesCurvesNs742 f Z) :
    SchemesCurvesNs714 (idealIdealSchemeDef_24 f Z) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_404]
  exact SchemesCurvesNs742.schemes_curves_prop_of_ideal_scheme_lem_554 h

theorem schemes_curves_prop_of_ideal_scheme_lem_140 {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : SchemesCurvesNs714 F) (m : ℕ) : SchemesCurvesNs714 (F ^ m) := by
  intro x
  obtain ⟨U, f, hxU, hf, h_step_hyp_61286⟩ := hF x
  refine ⟨U, f ^ m, hxU, pow_mem hf m, ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow]
  show F.ideal U ^ m = _
  rw [h_step_hyp_61286, Ideal.span_singleton_pow]

theorem schemes_curves_eq_of_ideal_scheme_lem_224 {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : SchemesCurvesNs714 F) (h : F * A = F * B) : A = B :=
  schemes_curves_eq_of_ideal_scheme_lem_698 (schemes_curves_eq_of_ideal_scheme_lem_1124 hF h)

theorem schemes_curves_eq_of_ideal_scheme_lem_1070 {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : SchemesCurvesNs714 F) (m : ℕ) (h : F ^ m * A = F ^ m * B) : A = B :=
  schemes_curves_eq_of_ideal_scheme_lem_224 (schemes_curves_prop_of_ideal_scheme_lem_140 hF m) h

theorem SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_270 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    {i : ℕ} (hi : i < d.length) (m : ℕ) (A B : (d.obj (i + 1)).IdealSheafData)
    (h : idealIdealSchemeDef_24 (d.map i) (d.center i) ^ m * A =
      idealIdealSchemeDef_24 (d.map i) (d.center i) ^ m * B) : A = B :=
  schemes_curves_eq_of_ideal_scheme_lem_1070
    (schemes_curves_prop_of_ideal_scheme_lem_522 (d.prop_fld_1030 i hi)) m h

theorem ideal_eq_of_scheme_lem_40 {Y : Scheme.{u}} (F M N : Y.IdealSheafData) (m s e : ℕ)
    (h_step_hyp_3144 : m ≤ e + s) (h : F ^ e * M = N) :
    ∃ C : Y.IdealSheafData, F ^ m * C = N * F ^ s := by
  refine ⟨M * F ^ (e + s - m), ?_⟩
  have matrix_linear_eq_lem_5150 : m + (e + s - m) = e + s := by omega
  rw [← mul_assoc, mul_comm (F ^ m) M, mul_assoc, ← pow_add, matrix_linear_eq_lem_5150, pow_add, ← mul_assoc,
    mul_comm M (F ^ e), h]

theorem ideal_eq_of_scheme_lem_24 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon : X.IdealSheafData) (M : X'.IdealSheafData) (m s e : ℕ) (h_step_hyp_3144 : m ≤ e + s)
    (h : idealIdealSchemeDef_24 π Z ^ e * M = Mon.comap π) :
    ∃ C : X'.IdealSheafData,
      idealIdealSchemeDef_24 π Z ^ m * C = Mon.comap π * idealIdealSchemeDef_24 π Z ^ s :=
  ideal_eq_of_scheme_lem_40 (idealIdealSchemeDef_24 π Z) M (Mon.comap π) m s e h_step_hyp_3144 h

theorem schemes_curves_eq_of_ideal_scheme_lem_250 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon A B : X.IdealSheafData) (m s : ℕ) (A' B' C : X'.IdealSheafData)
    (hF : SchemesCurvesNs714 (idealIdealSchemeDef_24 π Z))
    (hB : B = Mon * A)
    (hB' : idealIdealSchemeDef_24 π Z ^ m * B' = B.comap π)
    (hA' : idealIdealSchemeDef_24 π Z ^ s * A' = A.comap π)
    (hC : idealIdealSchemeDef_24 π Z ^ m * C = Mon.comap π * idealIdealSchemeDef_24 π Z ^ s) :
    B' = C * A' := by
  refine schemes_curves_eq_of_ideal_scheme_lem_1070 hF m ?_
  rw [hB', hB, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, ← mul_assoc, hC, mul_assoc, hA']

namespace SchemesCurvesDataNs

theorem schemes_curves_eq_of_ideal_scheme_lem_78 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesDataNs p I m E) (i : ℕ) :
    s.proj i = s.toSchemesCurvesNs430.proj i := by
  induction i with
  | zero => rw [s.proj_zero, s.toSchemesCurvesNs430.schemes_curves_eq_lem_10]
  | succ j ih => rw [s.schemes_curves_eq_lem_1588 j, s.toSchemesCurvesNs430.schemes_curves_eq_lem_1588 j, ih]

theorem schemes_curves_prop_of_ideal_scheme_lem_308 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesDataNs p I m E)
    (huniq : ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      idealIdealSchemeDef_24 (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) →
      A = B)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toSchemesCurvesNs430.idealAbsDef_8 I m i = s.ideal i ∧
      s.toSchemesCurvesNs430.idealAbsDef_24 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130]
        exact s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48.symm
      · rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462]
        exact s.boundary_zero.symm
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hj)
      refine ⟨?_, ?_⟩
      · rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1014, ih1]
        have hex : ∃ B : (s.obj (j + 1)).IdealSheafData,
            idealIdealSchemeDef_24 (s.map j) (s.center j) ^ m * B =
              (s.ideal j).comap (s.map j) :=
          ⟨s.ideal (j + 1), s.prop_fld_1732 j hj⟩
        exact huniq j hj _ _ (schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ m hex) (s.prop_fld_1732 j hj)
      · rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144, ih2]
        exact (s.prop_fld_34 j hj).symm

theorem schemes_curves_eq_of_ideal_scheme_lem_850 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesDataNs p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toSchemesCurvesNs430.idealAbsDef_8 I m i = s.ideal i ∧
      s.toSchemesCurvesNs430.idealAbsDef_24 E i = s.boundary i :=
  s.schemes_curves_prop_of_ideal_scheme_lem_308
    (fun _j hj A B hA hB =>
      s.toSchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_270 hj m A B (hA.trans hB.symm))
    i hi

theorem schemes_curves_eq_of_ideal_scheme_lem_564 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesDataNs p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toSchemesCurvesNs430.idealAbsDef_8 I m i = s.ideal i :=
  (s.schemes_curves_eq_of_ideal_scheme_lem_850 i hi).1

theorem schemes_curves_eq_of_ideal_scheme_lem_738 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesDataNs p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toSchemesCurvesNs430.idealAbsDef_24 E i = s.boundary i :=
  (s.schemes_curves_eq_of_ideal_scheme_lem_850 i hi).2

theorem schemes_curves_prop_of_ideal_scheme_lem_512 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesDataNs p I m E) :
    s.toSchemesCurvesNs430.SchemesCurvesNs808 p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨s.ideal (i + 1), ?_⟩
    rw [s.schemes_curves_eq_of_ideal_scheme_lem_564 i (le_of_lt hi)]
    exact s.prop_fld_1732 i hi
  · intro i hi
    rw [s.schemes_curves_eq_of_ideal_scheme_lem_564 i (le_of_lt hi)]
    exact s.prop_fld_1038 i hi
  · intro i hi
    have h := s.schemes_curves_subset_lem_8 i hi
    rw [s.schemes_curves_eq_of_ideal_scheme_lem_78 i] at h
    exact h
  · intro i hi
    have h := s.schemes_curves_subset_lem i hi
    rw [s.schemes_curves_eq_of_ideal_scheme_lem_78 i] at h
    rw [s.schemes_curves_eq_of_ideal_scheme_lem_738 i (le_of_lt hi)]
    exact h

theorem schemes_curves_eq_of_ideal_scheme_lem_86 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesNs590 p I m E)
    (i : ℕ) (hi : i ≤ s.toSchemesCurvesNs174.length) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.idealAbsDef_8 I m i = s.ideal i :=
  (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).schemes_curves_eq_of_ideal_scheme_lem_564 i hi

theorem schemes_curves_eq_of_ideal_scheme_lem_818 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesNs590 p I m E)
    (i : ℕ) (hi : i ≤ s.toSchemesCurvesNs174.length) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.idealAbsDef_24 E i = s.boundary i :=
  (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).schemes_curves_eq_of_ideal_scheme_lem_738 i hi

theorem schemes_curves_prop_of_ideal_scheme_lem_488 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesNs590 p I m E) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.SchemesCurvesNs808 p I m E :=
  (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).schemes_curves_prop_of_ideal_scheme_lem_512

end SchemesCurvesDataNs

end SchemesCurvesNs936

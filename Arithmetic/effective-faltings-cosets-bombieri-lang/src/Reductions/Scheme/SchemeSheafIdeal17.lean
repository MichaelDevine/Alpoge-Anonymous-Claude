import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Derivation.DerivationKaehlerSubmoduleMem
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

noncomputable def AuxStruct155.schemeSheafComapDef_4 {X : Scheme.{u}} (d : AuxStruct155 X)
    (I : X.IdealSheafData) (m : ℕ) : ∀ i : ℕ, (d.obj i).IdealSheafData
  | 0 => I.comap d.isoZero.hom
  | (i + 1) =>
      aux_decl_96 ((d.schemeSheafComapDef_4 I m i).comap (d.map i))
        (schemeSheafComapDef_21 (d.map i) (d.center i)) m

@[simp]
theorem AuxStruct155.comap_eq_of_scheme_sheaf_lem_220 {X : Scheme.{u}} (d : AuxStruct155 X)
    (I : X.IdealSheafData) (m : ℕ) :
    d.schemeSheafComapDef_4 I m 0 = I.comap d.isoZero.hom := rfl

@[simp]
theorem AuxStruct155.comap_of_scheme_sheaf_lem_99 {X : Scheme.{u}} (d : AuxStruct155 X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ) :
    d.schemeSheafComapDef_4 I m (i + 1) =
      aux_decl_96 ((d.schemeSheafComapDef_4 I m i).comap (d.map i))
        (schemeSheafComapDef_21 (d.map i) (d.center i)) m := rfl

theorem AuxStruct155.comap_of_scheme_sheaf_lem_29 {X : Scheme.{u}} (d : AuxStruct155 X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ)
    (h : ∃ B : (d.obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 (d.map i) (d.center i) ^ m * B =
        (d.schemeSheafComapDef_4 I m i).comap (d.map i)) :
    schemeSheafComapDef_21 (d.map i) (d.center i) ^ m * d.schemeSheafComapDef_4 I m (i + 1) =
      (d.schemeSheafComapDef_4 I m i).comap (d.map i) := by
  rw [d.comap_of_scheme_sheaf_lem_99 I m i]
  exact eq_of_scheme_sheaf_lem_369 _ _ m h

noncomputable def AuxStruct155.aux_sym_5934 {X : Scheme.{u}} (d : AuxStruct155 X)
    (E : List X.IdealSheafData) : ∀ i : ℕ, List (d.obj i).IdealSheafData
  | 0 => E.map (fun D => D.comap d.isoZero.hom)
  | (i + 1) =>
      (d.aux_sym_5934 E i).map (schemeSheafDef_9 (d.map i) (d.center i)) ++
        [schemeSheafComapDef_21 (d.map i) (d.center i)]

@[simp]
theorem AuxStruct155.comap_eq_of_scheme_sheaf_lem_88 {X : Scheme.{u}} (d : AuxStruct155 X)
    (E : List X.IdealSheafData) :
    d.aux_sym_5934 E 0 = E.map (fun D => D.comap d.isoZero.hom) := rfl

@[simp]
theorem AuxStruct155.of_scheme_sheaf_lem_39 {X : Scheme.{u}} (d : AuxStruct155 X)
    (E : List X.IdealSheafData) (i : ℕ) :
    d.aux_sym_5934 E (i + 1) =
      (d.aux_sym_5934 E i).map (schemeSheafDef_9 (d.map i) (d.center i)) ++
        [schemeSheafComapDef_21 (d.map i) (d.center i)] := rfl

theorem AuxStruct155.eq_of_scheme_sheaf_lem_80 {X : Scheme.{u}} (d : AuxStruct155 X)
    (E : List X.IdealSheafData) (i : ℕ) :
    (d.aux_sym_5934 E i).length = E.length + i := by
  induction i with
  | zero =>
      rw [d.comap_eq_of_scheme_sheaf_lem_88 E, List.length_map]
      omega
  | succ j ih =>
      rw [d.of_scheme_sheaf_lem_39 E j, List.length_append, List.length_map, ih,
        List.length_cons, List.length_nil]
      omega

structure AuxStruct155.AuxNs5738 {k : Type u} [Field k] {X : Scheme.{u}} (d : AuxStruct155 X)
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : Prop where
  aux_sym_1817 : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
    schemeSheafComapDef_21 (d.map i) (d.center i) ^ m * B =
      (d.schemeSheafComapDef_4 I m i).comap (d.map i)
  fld_1330 : ∀ i < d.length,
    ((d.center i).support : Set ↥(d.obj i)) ⊆ aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m
  aux_sym_4760 : ∀ i < d.length,
    AlgebraicGeometry.Smooth ((d.center i).subschemeι ≫ d.proj i ≫ p)
  aux_sym_2162 : ∀ i < d.length,
    AuxNs3933 (d.proj i ≫ p) (d.center i) (d.aux_sym_5934 E i)

noncomputable def AuxStruct155.schemeSheafListDef_44 {k : Type u} [Field k] {X : Scheme.{u}}
    (d : AuxStruct155 X) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (h : d.AuxNs5738 p I m E) : AuxNs3839 p I m E where
  toAuxStruct155 := d
  proj := d.proj
  proj_zero := d.aux_eq_lem_45
  aux_sym_4439 := d.aux_sym_4439
  ideal := d.schemeSheafComapDef_4 I m
  boundary := d.aux_sym_5934 E
  aux_sym_3230 := rfl
  boundary_zero := rfl
  fld_1330 := h.fld_1330
  aux_sym_4760 := h.aux_sym_4760
  aux_sym_2162 := h.aux_sym_2162
  fld_2193 := fun i hi => d.comap_of_scheme_sheaf_lem_29 I m i (h.aux_sym_1817 i hi)
  fld_44 := fun i _ => d.of_scheme_sheaf_lem_39 E i

section h_step_11346

variable {k : Type u} [Field k] {X : Scheme.{u}} (d : AuxStruct155 X)
  (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
  (E : List X.IdealSheafData) (h : d.AuxNs5738 p I m E)

@[simp]
theorem AuxStruct155.aux_eq_lem_12917 :
    (d.schemeSheafListDef_44 p I m E h).toAuxStruct155 = d := rfl

@[simp]
theorem AuxStruct155.aux_eq_lem_13671 :
    (d.schemeSheafListDef_44 p I m E h).length = d.length := rfl

theorem AuxStruct155.aux_eq_lem_3518 (i : ℕ) :
    (d.schemeSheafListDef_44 p I m E h).obj i = d.obj i := rfl

@[simp]
theorem AuxStruct155.aux_eq_lem_13487 (i : ℕ) :
    (d.schemeSheafListDef_44 p I m E h).center i = d.center i := rfl

@[simp]
theorem AuxStruct155.aux_eq_lem_9301 (i : ℕ) :
    (d.schemeSheafListDef_44 p I m E h).map i = d.map i := rfl

@[simp]
theorem AuxStruct155.aux_eq_lem_5325 (i : ℕ) :
    (d.schemeSheafListDef_44 p I m E h).proj i = d.proj i := rfl

@[simp]
theorem AuxStruct155.aux_eq_lem_14326 (i : ℕ) :
    (d.schemeSheafListDef_44 p I m E h).ideal i = d.schemeSheafComapDef_4 I m i := rfl

@[simp]
theorem AuxStruct155.aux_eq_lem_11184 (i : ℕ) :
    (d.schemeSheafListDef_44 p I m E h).boundary i = d.aux_sym_5934 E i := rfl

@[simp]
theorem AuxStruct155.aux_eq_lem_1208 :
    (d.schemeSheafListDef_44 p I m E h).auxDef_2183.toAuxStruct71 = d.auxDef_203 :=
  AuxNs3839.aux_eq_lem_1731 _

end h_step_11346

private theorem le_of_ideal_lem_35 {R : Type u} [CommRing R] {f : R}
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

private theorem eq_of_ideal_lem_18 {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I = J :=
  le_antisymm (le_of_ideal_lem_35 hf h) (le_of_ideal_lem_35 hf h.symm)

private theorem eq_of_scheme_sheaf_lem_383 {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : AuxNs5008 F) (h : F * A = F * B) (x : ↥Y) :
    sheafIdealDef A x = sheafIdealDef B x := by
  obtain ⟨U, f, hxU, hf, h_step_54226⟩ := hF x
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
  have h_step_36299 : sheafIdealDef F x =
      Ideal.span ({(CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f} :
        Set ↑(Y.presheaf.stalk x)) := by
    rw [ideal_eq_of_sheaf_lem_2 F x U hxU, h_step_54226, Ideal.map_span, Set.image_singleton]
  have hmul : sheafIdealDef F x * sheafIdealDef A x = sheafIdealDef F x * sheafIdealDef B x := by
    rw [← eq_of_sheaf_lem_50, ← eq_of_sheaf_lem_50, h]
  rw [h_step_36299] at hmul
  exact eq_of_ideal_lem_18 hnzd hmul

private theorem eq_of_scheme_sheaf_lem_239 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ x : ↥Y, sheafIdealDef A x = sheafIdealDef B x) : A = B := by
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
  rw [ideal_eq_of_sheaf_lem_2 A _ V hx, ideal_eq_of_sheaf_lem_2 B _ V hx] at key
  exact IsLocalization.ideal_alg_hom_eq_of_localization_lem P.primeCompl key

theorem of_scheme_sheaf_lem_269 {X' X : Scheme.{u}} {f : X' ⟶ X}
    {Z : X.IdealSheafData} (h : AuxNs5124 f Z) :
    AuxNs5008 (schemeSheafComapDef_21 f Z) := by
  rw [comap_eq_of_scheme_sheaf_lem_77]
  exact AuxNs5124.comap_of_scheme_sheaf_lem_105 h

theorem of_scheme_sheaf_lem_67 {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : AuxNs5008 F) (m : ℕ) : AuxNs5008 (F ^ m) := by
  intro x
  obtain ⟨U, f, hxU, hf, h_step_54226⟩ := hF x
  refine ⟨U, f ^ m, hxU, pow_mem hf m, ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow]
  show F.ideal U ^ m = _
  rw [h_step_54226, Ideal.span_singleton_pow]

theorem eq_of_scheme_sheaf_lem_75 {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : AuxNs5008 F) (h : F * A = F * B) : A = B :=
  eq_of_scheme_sheaf_lem_239 (eq_of_scheme_sheaf_lem_383 hF h)

theorem eq_of_scheme_sheaf_lem_365 {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : AuxNs5008 F) (m : ℕ) (h : F ^ m * A = F ^ m * B) : A = B :=
  eq_of_scheme_sheaf_lem_75 (of_scheme_sheaf_lem_67 hF m) h

theorem AuxStruct155.eq_of_scheme_sheaf_lem_92 {X : Scheme.{u}} (d : AuxStruct155 X)
    {i : ℕ} (hi : i < d.length) (m : ℕ) (A B : (d.obj (i + 1)).IdealSheafData)
    (h : schemeSheafComapDef_21 (d.map i) (d.center i) ^ m * A =
      schemeSheafComapDef_21 (d.map i) (d.center i) ^ m * B) : A = B :=
  eq_of_scheme_sheaf_lem_365
    (of_scheme_sheaf_lem_269 (d.fld_1324 i hi)) m h

theorem sheaf_eq_of_scheme_lem_5 {Y : Scheme.{u}} (F M N : Y.IdealSheafData) (m s e : ℕ)
    (h_step_2717 : m ≤ e + s) (h : F ^ e * M = N) :
    ∃ C : Y.IdealSheafData, F ^ m * C = N * F ^ s := by
  refine ⟨M * F ^ (e + s - m), ?_⟩
  have aux_sym_4200 : m + (e + s - m) = e + s := by omega
  rw [← mul_assoc, mul_comm (F ^ m) M, mul_assoc, ← pow_add, aux_sym_4200, pow_add, ← mul_assoc,
    mul_comm M (F ^ e), h]

theorem sheaf_comap_eq_of_scheme_lem_2 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon : X.IdealSheafData) (M : X'.IdealSheafData) (m s e : ℕ) (h_step_2717 : m ≤ e + s)
    (h : schemeSheafComapDef_21 π Z ^ e * M = Mon.comap π) :
    ∃ C : X'.IdealSheafData,
      schemeSheafComapDef_21 π Z ^ m * C = Mon.comap π * schemeSheafComapDef_21 π Z ^ s :=
  sheaf_eq_of_scheme_lem_5 (schemeSheafComapDef_21 π Z) M (Mon.comap π) m s e h_step_2717 h

theorem eq_of_scheme_sheaf_lem_83 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon A B : X.IdealSheafData) (m s : ℕ) (A' B' C : X'.IdealSheafData)
    (hF : AuxNs5008 (schemeSheafComapDef_21 π Z))
    (hB : B = Mon * A)
    (hB' : schemeSheafComapDef_21 π Z ^ m * B' = B.comap π)
    (hA' : schemeSheafComapDef_21 π Z ^ s * A' = A.comap π)
    (hC : schemeSheafComapDef_21 π Z ^ m * C = Mon.comap π * schemeSheafComapDef_21 π Z ^ s) :
    B' = C * A' := by
  refine eq_of_scheme_sheaf_lem_365 hF m ?_
  rw [hB', hB, Scheme.IdealSheafData.aux_sym_10190, ← mul_assoc, hC, mul_assoc, hA']

namespace AuxNs3839

theorem eq_of_scheme_sheaf_lem_25 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs3839 p I m E) (i : ℕ) :
    s.proj i = s.toAuxStruct155.proj i := by
  induction i with
  | zero => rw [s.proj_zero, s.toAuxStruct155.aux_eq_lem_45]
  | succ j ih => rw [s.aux_sym_4439 j, s.toAuxStruct155.aux_sym_4439 j, ih]

theorem eq_of_scheme_sheaf_lem_188 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs3839 p I m E)
    (huniq : ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      schemeSheafComapDef_21 (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) →
      A = B)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toAuxStruct155.schemeSheafComapDef_4 I m i = s.ideal i ∧
      s.toAuxStruct155.aux_sym_5934 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220]
        exact s.aux_sym_3230.symm
      · rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88]
        exact s.boundary_zero.symm
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hj)
      refine ⟨?_, ?_⟩
      · rw [AuxStruct155.comap_of_scheme_sheaf_lem_99, ih1]
        have hex : ∃ B : (s.obj (j + 1)).IdealSheafData,
            schemeSheafComapDef_21 (s.map j) (s.center j) ^ m * B =
              (s.ideal j).comap (s.map j) :=
          ⟨s.ideal (j + 1), s.fld_2193 j hj⟩
        exact huniq j hj _ _ (eq_of_scheme_sheaf_lem_369 _ _ m hex) (s.fld_2193 j hj)
      · rw [AuxStruct155.of_scheme_sheaf_lem_39, ih2]
        exact (s.fld_44 j hj).symm

theorem eq_of_scheme_sheaf_lem_292 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs3839 p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toAuxStruct155.schemeSheafComapDef_4 I m i = s.ideal i ∧
      s.toAuxStruct155.aux_sym_5934 E i = s.boundary i :=
  s.eq_of_scheme_sheaf_lem_188
    (fun _j hj A B hA hB =>
      s.toAuxStruct155.eq_of_scheme_sheaf_lem_92 hj m A B (hA.trans hB.symm))
    i hi

theorem eq_of_scheme_sheaf_lem_193 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs3839 p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toAuxStruct155.schemeSheafComapDef_4 I m i = s.ideal i :=
  (s.eq_of_scheme_sheaf_lem_292 i hi).1

theorem eq_of_scheme_sheaf_lem_253 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs3839 p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toAuxStruct155.aux_sym_5934 E i = s.boundary i :=
  (s.eq_of_scheme_sheaf_lem_292 i hi).2

theorem of_scheme_sheaf_lem_259 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs3839 p I m E) :
    s.toAuxStruct155.AuxNs5738 p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨s.ideal (i + 1), ?_⟩
    rw [s.eq_of_scheme_sheaf_lem_193 i (le_of_lt hi)]
    exact s.fld_2193 i hi
  · intro i hi
    rw [s.eq_of_scheme_sheaf_lem_193 i (le_of_lt hi)]
    exact s.fld_1330 i hi
  · intro i hi
    have h := s.aux_sym_4760 i hi
    rw [s.eq_of_scheme_sheaf_lem_25 i] at h
    exact h
  · intro i hi
    have h := s.aux_sym_2162 i hi
    rw [s.eq_of_scheme_sheaf_lem_25 i] at h
    rw [s.eq_of_scheme_sheaf_lem_253 i (le_of_lt hi)]
    exact h

theorem eq_of_scheme_sheaf_lem_26 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs4161 p I m E)
    (i : ℕ) (hi : i ≤ s.toAuxStruct71.length) :
    (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeSheafComapDef_4 I m i = s.ideal i :=
  (AuxNs3839.aux_decl_829 s).eq_of_scheme_sheaf_lem_193 i hi

theorem eq_of_scheme_sheaf_lem_284 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs4161 p I m E)
    (i : ℕ) (hi : i ≤ s.toAuxStruct71.length) :
    (AuxNs3839.aux_decl_829 s).toAuxStruct155.aux_sym_5934 E i = s.boundary i :=
  (AuxNs3839.aux_decl_829 s).eq_of_scheme_sheaf_lem_253 i hi

theorem of_scheme_sheaf_lem_242 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs4161 p I m E) :
    (AuxNs3839.aux_decl_829 s).toAuxStruct155.AuxNs5738 p I m E :=
  (AuxNs3839.aux_decl_829 s).of_scheme_sheaf_lem_259

end AuxNs3839

end AuxNs6572

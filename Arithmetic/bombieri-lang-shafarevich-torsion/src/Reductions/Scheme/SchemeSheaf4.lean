import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList54
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeMod9
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafComapLe2
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem of_scheme_sheaf_lem_143 {X : Scheme.{u}} [IrreducibleSpace ↥X]
    (I : X.IdealSheafData) (h : (↑I.support : Set ↥X) ≠ Set.univ) :
    AuxNs2963 I := by
  intro T hT hsub
  have huniv : IsIrreducible (Set.univ : Set ↥X) := IrreducibleSpace.isIrreducible_univ ↥X
  have hle : (Set.univ : Set ↥X) ⊆ T := hT.2 huniv (Set.subset_univ T)
  exact h (Set.univ_subset_iff.mp (hle.trans hsub))

private theorem injective_of_scheme_lem_4 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : Function.Injective ⇑f.base :=
  (Scheme.Hom.isClosedEmbedding f).injective

private theorem of_scheme_lem_370 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : IsClosed (Set.range ⇑f.base) :=
  (Scheme.Hom.isClosedEmbedding f).isClosed_range

private theorem eq_of_scheme_lem_403 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] :
    ((Scheme.Hom.ker f).support : Set ↥Y) = Set.range ⇑f.base := by
  have aux_sym_446 := (of_scheme_lem_370 f).closure_eq
  simp [Scheme.Hom.support_ker, aux_sym_446]

theorem scheme_lem_40 {Y A A' : Scheme.{u}} (j : Y ⟶ A) (i : A ⟶ A')
    [IsClosedImmersion j] [IsClosedImmersion i] [IrreducibleSpace ↥A']
    (h : AuxNs2963 (Scheme.Hom.ker j)) :
    AuxNs2963 (Scheme.Hom.ker (j ≫ i)) := by
  refine of_scheme_sheaf_lem_143 _ ?_
  rw [eq_of_scheme_lem_403 (j ≫ i)]
  intro hrange
  have hsurj : ∀ z : ↥A', ∃ y : ↥Y, (j ≫ i).base y = z := by
    intro z
    have hz : z ∈ Set.range ⇑(j ≫ i).base := by
      rw [hrange]
      exact Set.mem_univ z
    exact Set.mem_range.mp hz
  obtain ⟨a'⟩ : Nonempty ↥A' := inferInstance
  obtain ⟨y, -⟩ := hsurj a'
  have h_step_10995 : ∀ b : ↥A, ∃ y' : ↥Y, j.base y' = b := by
    intro b
    obtain ⟨y', hy'⟩ := hsurj (i.base b)
    refine ⟨y', injective_of_scheme_lem_4 i ?_⟩
    simpa using hy'
  refine h (irreducibleComponent (j.base y))
    (irreducibleComponent_mem_irreducibleComponents _) ?_
  rw [eq_of_scheme_lem_403 j]
  intro b _
  exact Set.mem_range.mpr (h_step_10995 b)

private theorem eq_of_scheme_lem_103 {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (a ≫ b))) x
      = (ConcreteCategory.hom (Scheme.Hom.appTop a))
          ((ConcreteCategory.hom (Scheme.Hom.appTop b)) x) := by
  have h : Scheme.Hom.appTop (a ≫ b) = Scheme.Hom.appTop b ≫ Scheme.Hom.appTop a := by
    simp
  rw [h]
  rfl

theorem of_scheme_lem_260 {R : CommRingCat.{u}} {N M : Type u}
    (f : AffineSpace N (Spec R) ⟶ AffineSpace M (Spec R))
    (aux_sym_3171 : f ≫ (AffineSpace M (Spec R) ↘ Spec R) = (AffineSpace N (Spec R) ↘ Spec R))
    (h_step_40667 : ∀ i : N, ∃ s : ↑((AffineSpace M (Spec R)).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) s = AffineSpace.coord (Spec R) i) :
    IsClosedImmersion f := by
  choose s hs using h_step_40667
  have h_step_20394 : ∀ i : N,
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s)))
        (AffineSpace.coord (Spec R) i) = s i := by
    intro i
    simp [AffineSpace.homOfVector_appTop_coord]
  have key : f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s
      = 𝟙 (AffineSpace N (Spec R)) := by
    apply AffineSpace.hom_ext
    · simp [aux_sym_3171]
    · intro i
      rw [eq_of_scheme_lem_103, h_step_20394 i, hs i]
      simp
  have hsurj : Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) := by
    intro x
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop
      (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x, ?_⟩
    have h : (ConcreteCategory.hom (Scheme.Hom.appTop
          (f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x
        = (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (AffineSpace N (Spec R))))) x := by
      rw [key]
    rw [eq_of_scheme_lem_103] at h
    simpa using h
  exact IsClosedImmersion.of_surjective_of_isAffine f hsurj

def auxDef_13159 (k : Type u) [Field k] (n m : ℕ) :
    schemeDef_223 k (ULift.{u, 0} (Fin n)) ⟶ schemeDef_223 k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (schemeDef_189 k (ULift.{u, 0} (Fin n)))
    (schemeDef_96 n m (𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin n)))))

def auxDef_4390 (k : Type u) [Field k] (n m : ℕ) :
    schemeDef_223 k (ULift.{u, 0} (Fin m)) ⟶ schemeDef_223 k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (schemeDef_189 k (ULift.{u, 0} (Fin m)))
    (schemeDef_7 n m (𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin m)))))

@[simp]
theorem aux_lem_6014 (k : Type u) [Field k] (n m : ℕ) :
    auxDef_13159 k n m ≫ schemeDef_189 k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      schemeDef_189 k (ULift.{u, 0} (Fin n)) := by
  simp [auxDef_13159]

@[simp]
theorem aux_lem_19340 (k : Type u) [Field k] (n m : ℕ) :
    auxDef_4390 k n m ≫ schemeDef_189 k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      schemeDef_189 k (ULift.{u, 0} (Fin m)) := by
  simp [auxDef_4390]

private theorem scheme_eq_lem_4 {k : Type u} [Field k] {N : Type u} (j : N) :
    schemeDef_93 (𝟙 (schemeDef_223 k N)) j
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  simp

theorem scheme_lem_45 (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    schemeDef_93 (auxDef_13159 k n m) i =
      Sum.elim (fun a : Fin n =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        (fun _ : Fin m => 0) i.down := by
  have h : schemeDef_93 (auxDef_13159 k n m) i
      = schemeDef_96 n m (𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin n)))) i := by
    simp only [scheme_eq_lem_77, auxDef_13159, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl a =>
      show schemeDef_93 (𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin n)))) (ULift.up.{u, 0} a)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)
      exact scheme_eq_lem_4 _
  | inr _ => rfl

theorem scheme_lem_91 (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    schemeDef_93 (auxDef_13159 k n m) (ULift.up.{u, 0} (Sum.inl a)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
  scheme_lem_45 k n m (ULift.up.{u, 0} (Sum.inl a))

theorem aux_eq_zero_lem_2026 (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    schemeDef_93 (auxDef_13159 k n m) (ULift.up.{u, 0} (Sum.inr b)) = 0 :=
  scheme_lem_45 k n m (ULift.up.{u, 0} (Sum.inr b))

theorem scheme_lem_51 (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    schemeDef_93 (auxDef_4390 k n m) i =
      Sum.elim (fun _ : Fin n => 0)
        (fun b : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)) i.down := by
  have h : schemeDef_93 (auxDef_4390 k n m) i
      = schemeDef_7 n m (𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin m)))) i := by
    simp only [scheme_eq_lem_77, auxDef_4390, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl _ => rfl
  | inr b =>
      show schemeDef_93 (𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin m)))) (ULift.up.{u, 0} b)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)
      exact scheme_eq_lem_4 _

theorem aux_eq_zero_lem_754 (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    schemeDef_93 (auxDef_4390 k n m) (ULift.up.{u, 0} (Sum.inl a)) = 0 :=
  scheme_lem_51 k n m (ULift.up.{u, 0} (Sum.inl a))

theorem scheme_lem_106 (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    schemeDef_93 (auxDef_4390 k n m) (ULift.up.{u, 0} (Sum.inr b)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) :=
  scheme_lem_51 k n m (ULift.up.{u, 0} (Sum.inr b))

theorem aux_lem_11748 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (auxDef_13159 k n m) := by
  refine of_scheme_lem_260 (auxDef_13159 k n m)
    (aux_lem_6014 k n m) ?_
  rintro ⟨a⟩
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inl a)), ?_⟩
  have h : schemeDef_93 (auxDef_13159 k n m) (ULift.up.{u, 0} (Sum.inl a))
      = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
    scheme_lem_91 k n m a
  exact h

theorem aux_lem_22286 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (auxDef_4390 k n m) := by
  refine of_scheme_lem_260 (R := CommRingCat.of k)
    (N := ULift.{u, 0} (Fin m)) (M := ULift.{u, 0} (Fin n ⊕ Fin m))
    (auxDef_4390 k n m) (aux_lem_19340 k n m) ?_
  intro i
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inr i.down)), ?_⟩
  exact scheme_lem_51 k n m (ULift.up.{u, 0} (Sum.inr i.down))

instance h_step_33440 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (auxDef_13159 k n m) :=
  aux_lem_11748 k n m

instance h_step_15924 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (auxDef_4390 k n m) :=
  aux_lem_22286 k n m

theorem eq_of_scheme_lem_378 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ schemeDef_223 k (ULift.{u, 0} (Fin n)))
    (hf : f ≫ schemeDef_189 k (ULift.{u, 0} (Fin n)) = q) :
    f ≫ auxDef_13159 k n m = AffineSpace.homOfVector q (schemeDef_96 n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · intro i
    obtain ⟨j⟩ := i
    rw [eq_of_scheme_lem_103, AffineSpace.homOfVector_appTop_coord, ← scheme_eq_lem_77,
      scheme_lem_45]
    cases j with
    | inl _ => rfl
    | inr _ => exact map_zero _

theorem eq_of_scheme_lem_334 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ schemeDef_223 k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ schemeDef_189 k (ULift.{u, 0} (Fin m)) = q) :
    f ≫ auxDef_4390 k n m = AffineSpace.homOfVector q (schemeDef_7 n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · rintro ⟨j⟩
    rw [eq_of_scheme_lem_103, AffineSpace.homOfVector_appTop_coord]
    cases j with
    | inl a =>
        have h := aux_eq_zero_lem_754 k n m a
        rw [scheme_eq_lem_77] at h
        rw [h, map_zero, eq_zero_of_scheme_lem_17]
    | inr b =>
        have h := scheme_lem_106 k n m b
        rw [scheme_eq_lem_77] at h
        rw [h, eq_of_scheme_lem_515, scheme_eq_lem_77]

theorem AuxNs1146.aux_decl_6 {X : Scheme.{u}} (s : AuxStruct71 X) :
    AuxNs1146 (𝟙 X) s s := by
  refine ⟨rfl, fun i _ => 𝟙 (s.auxDef_136 i), by simp, fun i _ => ?_, fun i _ => ?_⟩
  · exact IsPullback.of_id_fst
  · simp

theorem of_scheme_lem_374 {X : Scheme.{u}} (s t : AuxStruct71 X)
    (h : AuxNs3978 (𝟙 X) s t) (hc : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    s.AuxNs202 t := by
  have : AlgebraicGeometry.Surjective (𝟙 X) := inferInstance
  exact AuxNs1146.aux_lem_392 (h.of_scheme_lem_375 hc)
    (AuxNs1146.aux_decl_6 t)

private theorem aux_lem_15238 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u, 0} (Fin n))) :=
  aux_sym_4595 k n

private theorem aux_lem_30284 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    AuxNs918 (schemeDef_189 k (ULift.{u, 0} (Fin n))) [] := by
  have : AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u, 0} (Fin n))) := aux_sym_4595 k n
  exact sheaf_list_of_scheme_lem (schemeDef_189 k (ULift.{u, 0} (Fin n)))

def AuxNs5119.schemeDef_102 (aux_sym_4595 : auxDef_9415.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ schemeDef_223 k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (aux_sym_5181 : AuxNs2963 (Scheme.Hom.ker e))
    (hcomp : e ≫ schemeDef_189 k (ULift.{u, 0} (Fin n)) = p) :
    AuxNs5119 k Y p where
  aux_sym_2645 := schemeDef_223 k (ULift.{u, 0} (Fin n))
  aux_sym_4708 := schemeDef_189 k (ULift.{u, 0} (Fin n))
  emb := e
  fld_1579 := by unfold schemeDef_223; infer_instance
  fld_1095 := aux_lem_15238 aux_sym_4595 k n
  fld_1483 := by unfold schemeDef_189; infer_instance
  fld_2624 := by unfold schemeDef_189; infer_instance
  fld_441 := inferInstance
  fld_1829 := aux_sym_5181
  comp_eq := hcomp
  sheaf_list_fld := aux_lem_30284 aux_sym_4595 k n

@[simp]
theorem AuxNs5119.of_scheme_lem_391 (aux_sym_4595 : auxDef_9415.{u}) {k : Type u} [Field k]
    [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ schemeDef_223 k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (aux_sym_5181 : AuxNs2963 (Scheme.Hom.ker e))
    (hcomp : e ≫ schemeDef_189 k (ULift.{u, 0} (Fin n)) = p) :
    (AuxNs5119.schemeDef_102 aux_sym_4595 n e aux_sym_5181 hcomp).aux_sym_2645 =
      schemeDef_223 k (ULift.{u, 0} (Fin n)) :=
  rfl

end AuxNs6572

end

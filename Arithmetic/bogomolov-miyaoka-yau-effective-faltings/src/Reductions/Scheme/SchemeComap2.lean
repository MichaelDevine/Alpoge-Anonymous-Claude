import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace AuxNs6572

private theorem of_scheme_lem_175 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Opens)
    (h1 : IsIso (f ∣_ (g ⁻¹ᵁ V))) (h2 : IsIso (g ∣_ V)) : IsIso ((f ≫ g) ∣_ V) := by
  have := h1
  have := h2
  have h : IsIso (f ∣_ (g ⁻¹ᵁ V) ≫ g ∣_ V) := inferInstance
  rw [morphismRestrict_comp]
  exact h

private theorem of_scheme_lem_451 {X : Scheme.{u}} (s : AuxStruct71 X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.auxDef_8758 S)
    (i : ℕ) (hi : i ≤ s.length) :
    IsIso (s.aux_sym_535 i ∣_ U) := by
  revert hi
  induction i with
  | zero =>
    intro _
    show IsIso (s.aux_sym_535 0 ∣_ U)
    have h0 : (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0).op = 𝟙 (op (0 : ℕ)) := rfl
    have : IsIso (s.aux_sym_535 0) := by
      rw [AuxStruct71.aux_eq_lem_8889, AuxStruct71.aux_eq_lem_11837, h0, CategoryTheory.Functor.map_id,
        Category.id_comp]
      infer_instance
    infer_instance
  | succ i ih =>
    intro hi
    have hi' : i < s.length := hi
    have h2 : IsIso (s.aux_sym_535 i ∣_ U) := ih (Nat.le_of_succ_le hi)
    have hcomp : s.aux_sym_1013 i ≫ s.aux_sym_535 i = s.aux_sym_535 (i + 1) :=
      s.aux_eq_lem_4611 (Nat.le_succ i)
    have hb : AuxNs5124 (s.aux_sym_1013 i) (s.center i) := s.aux_lem_28122 i hi'
    have hres := hb.aux_decl_105 (s.aux_sym_535 i ⁻¹ᵁ U)
    have htop : (s.center i).comap (s.aux_sym_535 i ⁻¹ᵁ U).ι = ⊤ := by
      apply comap_eq_of_scheme_sheaf_lem_177
      intro x hx
      have h1 := hs i hi' ((s.aux_sym_535 i ⁻¹ᵁ U).ι.base x) hx
      have hxV : (s.aux_sym_535 i ⁻¹ᵁ U).ι.base x
          ∈ ((s.aux_sym_535 i ⁻¹ᵁ U : (s.auxDef_136 i).Opens) : Set (s.auxDef_136 i)) := by
        rw [← Scheme.Opens.range_ι]
        exact Set.mem_range_self x
      have h2' : (s.aux_sym_535 i).base ((s.aux_sym_535 i ⁻¹ᵁ U).ι.base x) ∈ (U : Set X) := hxV
      exact Set.disjoint_left.mp hU h2' h1
    rw [htop] at hres
    have h1 : IsIso (s.aux_sym_1013 i ∣_ (s.aux_sym_535 i ⁻¹ᵁ U)) := hres.of_scheme_sheaf_lem_145
    have key : IsIso ((s.aux_sym_1013 i ≫ s.aux_sym_535 i) ∣_ U) :=
      of_scheme_lem_175 (s.aux_sym_1013 i) (s.aux_sym_535 i) U h1 h2
    rw [hcomp] at key
    exact key

theorem of_scheme_lem_278 {X : Scheme.{u}} (s : AuxStruct71 X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.auxDef_8758 S) :
    IsIso (s.auxDef_109 ∣_ U) := by
  rw [AuxStruct71.aux_eq_lem_7528]
  exact of_scheme_lem_451 s S U hU hs s.length le_rfl

theorem of_scheme_lem_336 {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFinitePresentation f] (s : AuxStruct71 X)
    (hs : s.auxDef_8758 ((aux_sym_6247 f : TopologicalSpace.Closeds X) : Set X)) :
    IsIso (s.auxDef_109 ∣_ f.smoothLocus) := by
  refine of_scheme_lem_278 s _ f.smoothLocus ?_ hs
  show Disjoint (f.smoothLocus : Set X) ((f.smoothLocus : Set X)ᶜ)
  exact disjoint_compl_right

end AuxNs6572

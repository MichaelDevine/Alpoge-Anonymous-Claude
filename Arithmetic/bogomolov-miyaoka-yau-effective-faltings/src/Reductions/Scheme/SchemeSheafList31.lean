import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem comap_of_scheme_sheaf_lem_75 {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData) (x₀ : X₀)
    (h : AuxNs6368 p E (e.hom.base x₀)) :
    AuxNs6368 (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) x₀ := by
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h.aux_lem_7012
  have hiso : IsIso (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
  have h_step_28304 : AlgebraicGeometry.Etale c.map := c.fld_2378
  have h_step_34032 : AlgebraicGeometry.Etale (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := inferInstance
  have hmem : x₀ ∈ e.hom ⁻¹ᵁ U := hxU
  refine of_scheme_sheaf_lem_128
    ⟨e.hom ⁻¹ᵁ U, hmem, m,
      ⟨e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map, ?_, inferInstance⟩, a, ?_, ?_, ?_⟩
  · rw [Category.assoc, c.fld_2632, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  · intro i hi j hj t aux_sym_6565 h_step_15035
    exact h1 i (by simpa using hi) j (by simpa using hj) t aux_sym_6565 h_step_15035
  · intro i hi hnone
    have hi' : i < E.length := by simpa using hi
    have h_step_29053 : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [h_step_29053,
      comap_eq_of_scheme_sheaf_lem_215 e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
      h2 i hi' hnone]
    simp
  · intro i hi t aux_sym_6565
    have hi' : i < E.length := by simpa using hi
    have key : schemeSheafComapDef_13 ((E[i]'hi').comap e.hom) (e.hom ⁻¹ᵁ U)
        = (schemeSheafIdealDef k m {t}).comap
            (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map) := by
      rw [comap_eq_of_scheme_sheaf_lem_215 e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
        h3 i hi' t aux_sym_6565, AuxNs4495.comap_eq_of_scheme_finset_lem_2, ← Scheme.IdealSheafData.comap_comp]
    have h_step_29053 : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [h_step_29053]
    exact key

theorem comap_of_scheme_sheaf_lem_96 {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData)
    (h : AuxNs918 p E) :
    AuxNs918 (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) := by
  obtain ⟨-, aux_sym_2202⟩ := (iff_of_scheme_sheaf_lem_39 p E).mp h
  refine (iff_of_scheme_sheaf_lem_39 _ _).mpr
    ⟨?_, fun x₀ => comap_of_scheme_sheaf_lem_75 p e E x₀ (aux_sym_2202 (e.hom.base x₀))⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine of_sheaf_lem_19 _ ?_
  intro x
  obtain ⟨U₀, h_step_34338, n, c₀, a, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ :=
    (comap_of_scheme_sheaf_lem_75 p e E x (aux_sym_2202 (e.hom.base x))).aux_lem_7012
  refine ⟨U₀, h_step_34338, n, c₀, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (aux_sym_5555 i hi hai)
  · exact Or.inr ⟨t, aux_sym_3657 i hi t hai⟩

namespace AuxNs1599

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

theorem aux_eq_lem_7048 (s : AuxNs1599 p I E) :
    s.schemeDef_134 0 = s.toAuxStruct71.isoZero.hom ≫ p := by
  rw [aux_eq_lem_14771, AuxStruct71.aux_eq_lem_621]

theorem aux_eq_lem_10894 (s : AuxNs1599 p I E) (i : ℕ) :
    s.schemeDef_134 (i + 1) = s.toAuxStruct71.aux_sym_1013 i ≫ s.schemeDef_134 i := by
  rw [aux_eq_lem_14771, aux_eq_lem_14771, AuxStruct71.aux_eq_lem_9810, ← Category.assoc,
    AuxStruct71.aux_eq_lem_4611]

theorem aux_lem_22090 [AlgebraicGeometry.Smooth p] (s : AuxNs1599 p I E) (i : ℕ)
    (hi : i ≤ s.toAuxStruct71.length) :
    AlgebraicGeometry.Smooth (s.schemeDef_134 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [aux_eq_lem_7048]
    infer_instance
  | succ n ih =>
    intro hi
    have hn : n < s.toAuxStruct71.length := hi
    have := ih (le_of_lt hn)
    rw [aux_eq_lem_10894]
    exact aux_lem_11688 (s.aux_lem_28950 n hn)
      (s.toAuxStruct71.aux_lem_28122 n hn)

theorem aux_lem_32185 [AlgebraicGeometry.Smooth p] (s : AuxNs1599 p I E)
    (hE : AuxNs918 p E)
    (hN : ∀ i, i ≤ s.toAuxStruct71.length → NoetherianSpace ↥(s.toAuxStruct71.auxDef_136 i)) :
    ∀ i, i ≤ s.toAuxStruct71.length → AuxNs918 (s.schemeDef_134 i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hb : s.boundary 0 = E.map (fun D => D.comap s.toAuxStruct71.isoZero.hom) := by
      rw [s.boundary_zero, AuxStruct71.aux_eq_lem_621]
    rw [hb, aux_eq_lem_7048]
    exact comap_of_scheme_sheaf_lem_96 p s.toAuxStruct71.isoZero E hE
  | succ n ih =>
    intro hi
    have hn : n < s.toAuxStruct71.length := hi
    have : NoetherianSpace ↥(s.toAuxStruct71.auxDef_136 (n + 1)) := hN (n + 1) hi
    have key := of_scheme_sheaf_lem_56 (s.schemeDef_134 n)
      (s.toAuxStruct71.aux_sym_1013 n) (s.toAuxStruct71.center n) (s.boundary n)
      (s.toAuxStruct71.aux_lem_28122 n hn) (ih (le_of_lt hn))
      (s.aux_lem_28950 n hn)
    rw [aux_eq_lem_10894, s.aux_lem_24678 n hn]
    exact key

theorem aux_lem_2317 [AlgebraicGeometry.IsNoetherian X] (s : AuxNs1599 p I E) (i : ℕ)
    (hi : i ≤ s.toAuxStruct71.length) :
    AlgebraicGeometry.IsNoetherian (s.toAuxStruct71.auxDef_136 i) :=
  of_scheme_lem_512 s.toAuxStruct71 i hi

theorem aux_le_lem_7672 [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.IsNoetherian X] (s : AuxNs1599 p I E) (hE : AuxNs918 p E) :
    ∀ i, i ≤ s.toAuxStruct71.length → AuxNs918 (s.schemeDef_134 i) (s.boundary i) := by
  refine aux_lem_32185 s hE ?_
  intro i hi
  have := s.aux_lem_2317 i hi
  infer_instance

end AuxNs1599

end AuxNs6572

end

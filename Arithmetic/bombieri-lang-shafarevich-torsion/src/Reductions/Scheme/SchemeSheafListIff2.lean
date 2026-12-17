import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdealEq9
import Reductions.Scheme.SchemeSheafSubmoduleSurjective
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafFinset2
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList2
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

namespace SchemeSheafNs29

private theorem aux_iff_lem_1230 {α : Type u} [TopologicalSpace α]
    (S : TopologicalSpace.Closeds α) (x : α) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem sheaf_eq_of_scheme_lem_7 {Y : Scheme.{u}} (F : Y.IdealSheafData) :
    auxDef_72 F (⊤ : Y.IdealSheafData) = ⊤ := by
  have h := comap_le_of_scheme_sheaf_lem_15 (𝟙 Y) F (⊤ : Y.IdealSheafData)
  rw [comap_eq_of_scheme_sheaf_lem_8, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id] at h
  exact top_le_iff.mp h

private theorem eq_of_scheme_sheaf_lem_149 {X : Scheme.{u}} (A B : X.IdealSheafData) (U : X.Opens) :
    schemeSheafComapDef_13 (A * B) U = schemeSheafComapDef_13 A U * schemeSheafComapDef_13 B U :=
  Scheme.IdealSheafData.aux_sym_10190 A B U.ι

private theorem of_scheme_sheaf_lem_276 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Z D : X.IdealSheafData) (U : X.Opens) :
    schemeSheafComapDef_13 (schemeSheafDef_9 (𝟙 X) Z D) U =
      auxDef_72 (schemeSheafComapDef_13 Z U) (schemeSheafComapDef_13 D U) := by
  have h1 := eq_of_scheme_sheaf_lem_172 (𝟙 X) Z D U
  have h2 := eq_of_scheme_sheaf_lem_79 U (𝟙 U.toScheme) Z D
  rw [Category.id_comp] at h2
  rw [h1, Category.comp_id, h2, comap_eq_of_scheme_sheaf_lem_8, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id]

private theorem list_lt_lem_13 {α : Type u} (g : α → α) : ∀ l : List α,
    (∀ (i : ℕ) (h : i < l.length), g (l[i]'h) = l[i]'h) → l.map g = l
  | [], _ => rfl
  | a :: t, h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _)
      have ht : t.map g = t :=
        list_lt_lem_13 g t (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      rw [List.map_cons, h0, ht]

private theorem list_lt_lem_12 {α : Type u} (g : α → α) : ∀ (l : List α) (j : ℕ),
    (∀ (i : ℕ) (h : i < l.length), i ≠ j → g (l[i]'h) = l[i]'h) →
    (l.map g).eraseIdx j = l.eraseIdx j
  | [], _, _ => rfl
  | _ :: t, 0, h => by
      have ht : t.map g = t :=
        list_lt_lem_13 g t
          (fun i hi => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i))
      show t.map g = t
      exact ht
  | a :: t, (m + 1), h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _) (Nat.succ_ne_zero m).symm
      have ht := list_lt_lem_12 g t m
        (fun i hi hij => h (i + 1) (Nat.succ_lt_succ hi) (fun e => hij (by omega)))
      show g a :: (t.map g).eraseIdx m = a :: t.eraseIdx m
      rw [h0, ht]

theorem comap_eq_lem_39 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) (i : ℕ) (hi : i < T.boundary.length) (hij : i ≠ j) :
    schemeSheafDef_9 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)
        ((T.boundary.get ⟨i, hi⟩).comap (𝟙 T.scheme)) = T.boundary.get ⟨i, hi⟩ := by
  have := hV.aux_lem_606
  rw [Scheme.IdealSheafData.comap_id]
  refine eq_of_scheme_sheaf_lem_58 _ _ fun x => ?_
  by_cases hx : x ∈ (aux_sym_694.schemeSheafDef_33 T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      option_lt_lem T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    rw [of_scheme_sheaf_lem_276, hZU]
    cases hai : a i with
    | none =>
        rw [hnone i hi hai]
        exact sheaf_eq_of_scheme_lem_7 _
    | some t =>
        have aux_sym_8993 : t ≠ b := by
          intro e
          apply hij
          refine hinj i j hi hj b ?_ hab
          rw [hai, e]
        have ht := hsome i hi t hai
        have aux_sym_1386 : QuasiCompact
            (schemeSheafDef_15 (aux_sym_694.schemeSheafDef_33 T j hj) (T.boundary.get ⟨i, hi⟩)) :=
          of_scheme_sheaf_lem_5 _ _
        have aux_sym_5010 := of_scheme_sheaf_lem_35
          (aux_sym_694.schemeSheafDef_33 T j hj) (T.boundary.get ⟨i, hi⟩) U
        rw [hZU, ht] at aux_sym_5010
        have := aux_sym_5010
        rw [ht]
        exact c.eq_of_scheme_lem_484 t b aux_sym_8993
  · refine ⟨(aux_sym_694.schemeSheafDef_33 T j hj).support.compl,
      (aux_iff_lem_1230 _ _).mpr hx, ?_⟩
    have hst := comap_eq_of_scheme_sheaf_lem_9 (𝟙 T.scheme)
      (aux_sym_694.schemeSheafDef_33 T j hj) (T.boundary.get ⟨i, hi⟩)
      (aux_sym_694.schemeSheafDef_33 T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (aux_sym_694.schemeSheafDef_33 T j hj).support :=
          (aux_iff_lem_1230 _ y).mp hy
        simpa using h')
    rw [hst, Scheme.IdealSheafData.comap_id]

theorem aux_lem_17320 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    schemeSheafDef_14 T.aux_sym_535 (aux_sym_694.schemeSheafDef_33 T j hj) :=
  ⟨aux_lem_1663 T hV j hj, aux_lem_3088 T hV j hj⟩

theorem comap_lem_38 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    schemeSheafDef_9 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)) *
        aux_sym_694.schemeSheafDef_33 T j hj =
      T.boundary.get ⟨j, hj⟩ := by
  have := hV.aux_lem_606
  rw [Scheme.IdealSheafData.comap_id]
  refine eq_of_scheme_sheaf_lem_58 _ _ fun x => ?_
  by_cases hx : x ∈ (aux_sym_694.schemeSheafDef_33 T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      option_lt_lem T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    have h_step_17915 := hsome j hj b hab
    have aux_sym_1386 : QuasiCompact
        (schemeSheafDef_15 (aux_sym_694.schemeSheafDef_33 T j hj) (T.boundary.get ⟨j, hj⟩)) :=
      of_scheme_sheaf_lem_5 _ _
    have aux_sym_5010 := of_scheme_sheaf_lem_35
      (aux_sym_694.schemeSheafDef_33 T j hj) (T.boundary.get ⟨j, hj⟩) U
    rw [hZU, h_step_17915] at aux_sym_5010
    have := aux_sym_5010
    rw [eq_of_scheme_sheaf_lem_149, of_scheme_sheaf_lem_276, hZU, h_step_17915,
      c.eq_of_scheme_lem_461 b, Scheme.IdealSheafData.top_mul]
  · refine ⟨(aux_sym_694.schemeSheafDef_33 T j hj).support.compl,
      (aux_iff_lem_1230 _ _).mpr hx, ?_⟩
    have h_step_26268 : schemeSheafComapDef_13 (aux_sym_694.schemeSheafDef_33 T j hj)
        (aux_sym_694.schemeSheafDef_33 T j hj).support.compl = ⊤ := by
      have h := eq_of_scheme_sheaf_lem_165 (𝟙 T.scheme)
        (aux_sym_694.schemeSheafDef_33 T j hj) (aux_sym_694.schemeSheafDef_33 T j hj).support.compl
        (fun y hy => by
          have h' : y ∉ (aux_sym_694.schemeSheafDef_33 T j hj).support :=
            (aux_iff_lem_1230 _ y).mp hy
          simpa using h')
      rwa [eq_of_scheme_sheaf_lem_44] at h
    have hst := comap_eq_of_scheme_sheaf_lem_9 (𝟙 T.scheme)
      (aux_sym_694.schemeSheafDef_33 T j hj) (T.boundary.get ⟨j, hj⟩)
      (aux_sym_694.schemeSheafDef_33 T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (aux_sym_694.schemeSheafDef_33 T j hj).support :=
          (aux_iff_lem_1230 _ y).mp hy
        simpa using h')
    rw [eq_of_scheme_sheaf_lem_149, hst, Scheme.IdealSheafData.comap_id, h_step_26268,
      Scheme.IdealSheafData.mul_top]

theorem comap_lem_7 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    Disjoint
      ((schemeSheafDef_9 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))).support : Set ↥T.scheme)
      (((aux_sym_694.schemeSheafDef_33 T j hj).support : Set ↥T.scheme)) := by
  have := hV.aux_lem_606
  rw [Scheme.IdealSheafData.comap_id, Set.disjoint_right]
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
    option_lt_lem T hV j hj x hx
  have h_step_17915 := hsome j hj b hab
  have aux_sym_1386 : QuasiCompact
      (schemeSheafDef_15 (aux_sym_694.schemeSheafDef_33 T j hj) (T.boundary.get ⟨j, hj⟩)) :=
    of_scheme_sheaf_lem_5 _ _
  have aux_sym_5010 := of_scheme_sheaf_lem_35
    (aux_sym_694.schemeSheafDef_33 T j hj) (T.boundary.get ⟨j, hj⟩) U
  rw [hZU, h_step_17915] at aux_sym_5010
  have := aux_sym_5010
  have hres : schemeSheafComapDef_13 (schemeSheafDef_9 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)
      (T.boundary.get ⟨j, hj⟩)) U = ⊤ := by
    rw [of_scheme_sheaf_lem_276, hZU, h_step_17915]
    exact c.eq_of_scheme_lem_461 b
  exact of_scheme_sheaf_lem_19 _ U hres x hxU

theorem aux_lem_1601 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((aux_sym_694.sheafListComapDef_6 T j hj).eraseIdx j).take (T.boundary.length - 1) =
      T.boundary.eraseIdx j := by
  have hlist : (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (schemeSheafDef_9 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)) =
      T.boundary.map (fun D =>
        schemeSheafDef_9 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj) (D.comap (𝟙 T.scheme))) := by
    simp only [List.map_map, Function.comp_def]
  have key := list_lt_lem_12
    (fun D : T.scheme.IdealSheafData =>
      schemeSheafDef_9 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj) (D.comap (𝟙 T.scheme)))
    T.boundary j
    (fun i h hij => comap_eq_lem_39 T hV j hj i h hij)
  have hlen : j < (T.boundary.map (fun D =>
      schemeSheafDef_9 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)
        (D.comap (𝟙 T.scheme)))).length := by
    simpa using hj
  show ((((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (schemeSheafDef_9 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))) ++
      [schemeSheafComapDef_21 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)]).eraseIdx j).take
      (T.boundary.length - 1) = T.boundary.eraseIdx j
  rw [hlist, List.eraseIdx_append_of_lt_length hlen, key]
  exact List.take_left' (List.length_eraseIdx_of_lt hj)

theorem comap_lem_30 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (j : ℕ) (hj : j < T.boundary.length) :
    AuxNs918 ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535)
      ((((aux_sym_694.sheafListComapDef_6 T j hj).eraseIdx j).take (T.boundary.length - 1)).map
        fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  rw [aux_lem_1601 T hV j hj]
  exact comap_of_scheme_sheaf_lem_58 T.aux_sym_535 T.boundary hV.aux_sym_2968 j hj
    (T.boundary.get ⟨j, hj⟩) rfl

end SchemeSheafNs29

end AuxNs6572

end

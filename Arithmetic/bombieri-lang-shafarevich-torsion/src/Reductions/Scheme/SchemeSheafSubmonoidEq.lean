import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafIdealIff2
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs982

variable {X : Scheme.{u}}

private theorem list_prod_eq_of_scheme_lem_5 {Z : Scheme.{u}} {n : ℕ} (f : Fin n → Z.IdealSheafData) :
    (List.ofFn f).foldr (· * ·) ⊤ = ∏ i, f i := by
  rw [← Scheme.IdealSheafData.one_eq_top]
  exact List.prod_ofFn

private theorem submonoid_comap_mem_of_scheme_lem {Y Z : Scheme.{u}} (φ : Y ⟶ Z)
    (s : Set Z.IdealSheafData) (t : Set Y.IdealSheafData)
    (hst : ∀ A ∈ s, A.comap φ ∈ t) {w : Z.IdealSheafData}
    (hw : w ∈ Submonoid.closure s) : w.comap φ ∈ Submonoid.closure t := by
  induction hw using Submonoid.closure_induction with
  | mem A hA => exact Submonoid.subset_closure (hst A hA)
  | one =>
      have aux_sym_3753 : (1 : Z.IdealSheafData).comap φ = 1 := by
        simp [Scheme.IdealSheafData.one_eq_top]
      rw [aux_sym_3753]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.aux_sym_10190]
      exact mul_mem iha ihb

private theorem sheaf_comap_mem_of_list_lem (E : List X.IdealSheafData) (U : X.Opens) :
    (fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E} =
      Set.range (fun i : Fin E.length => (E.get i).comap U.ι) := by
  ext w
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨i, hi, h_step_53596⟩ := List.mem_iff_getElem.mp hD
    exact ⟨⟨i, hi⟩, by simp [h_step_53596]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨E.get i, by simp, rfl⟩

private theorem list_comap_iff_of_sheaf_lem (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    AuxNs3222 E M x ↔ ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
      M.comap U.ι =
        (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤ :=
  Iff.rfl

theorem sheaf_submonoid_iff_of_list_lem (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    AuxNs3222 E M x ↔ ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  rw [list_comap_iff_of_sheaf_lem]
  constructor
  · rintro ⟨U, hxU, a, ha⟩
    refine ⟨U, hxU, ?_⟩
    rw [sheaf_comap_mem_of_list_lem, ha, list_prod_eq_of_scheme_lem_5, Submonoid.mem_closure_range_iff_of_fintype]
    exact ⟨a, rfl⟩
  · rintro ⟨U, hxU, hmem⟩
    rw [sheaf_comap_mem_of_list_lem, Submonoid.mem_closure_range_iff_of_fintype] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨U, hxU, a, ?_⟩
    rw [list_prod_eq_of_scheme_lem_5, ha]

theorem AuxNs3222.mono {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} {x : ↥X}
    (hM : AuxNs3222 E M x) :
    AuxNs3222 E' M x := by
  obtain ⟨U, hxU, hmem⟩ := (sheaf_submonoid_iff_of_list_lem E M x).mp hM
  refine (sheaf_submonoid_iff_of_list_lem E' M x).mpr ⟨U, hxU, ?_⟩
  refine Submonoid.closure_le.mpr ?_ hmem
  rintro w hw
  obtain ⟨D, hD, h_step_10580⟩ := hw
  have h_step_44307 : D.comap U.ι = w := h_step_10580
  subst h_step_44307
  by_cases h_step_720 : D = ⊤
  · have aux_sym_3753 : D.comap U.ι = 1 := by
      simp [h_step_720, Scheme.IdealSheafData.one_eq_top]
    rw [aux_sym_3753]
    exact SetLike.mem_coe.mpr (one_mem _)
  · exact Submonoid.subset_closure ⟨D, h D hD h_step_720, rfl⟩

theorem AuxNs3222.of_sheaf_list_lem_21 {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} {x : ↥X} (hM : AuxNs3222 E M x) :
    AuxNs3222 E' M x :=
  hM.mono fun D hD aux_sym_8036 => (((Set.ext_iff.mp h) D).mp ⟨hD, aux_sym_8036⟩).1

theorem AuxNs3222.of_sheaf_list_lem_55 {E E' : List X.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 E E') {M : X.IdealSheafData} {x : ↥X}
    (hM : AuxNs3222 E M x) :
    AuxNs3222 E' M x :=
  hM.of_sheaf_list_lem_21 h.sheaf_ne_of_list_lem

theorem iff_of_sheaf_list_lem_4 {E E' : List X.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 E E') (M : X.IdealSheafData) (x : ↥X) :
    AuxNs3222 E M x ↔ AuxNs3222 E' M x :=
  ⟨fun hM => hM.of_sheaf_list_lem_55 h, fun hM => hM.of_sheaf_list_lem_55 h.symm⟩

theorem of_sheaf_list_lem (hG : AuxNs4130.{u})
    (T : AuxNs6492.{u}) (hT : AuxNs526 T)
    (E' : List T.scheme.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 T.boundary E') :
    AuxNs526 (T.aux_sym_5079 E') :=
  { valid := hG.fld_2172 T hT.valid E' hE
    fld_2710 := fun x hx => (hT.fld_2710 x hx).of_sheaf_list_lem_55 hE }

theorem AuxNs3222.aux_sym_254 {Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (I : X.IdealSheafData) (y : ↥Y)
    (h : AuxNs3222 E I (g y)) :
    AuxNs3222 (E.map fun D => D.comap g) (I.comap g) y := by
  obtain ⟨U, hxU, hmem⟩ := (sheaf_submonoid_iff_of_list_lem E I (g y)).mp h
  refine (sheaf_submonoid_iff_of_list_lem (E.map fun D => D.comap g) (I.comap g) y).mpr
    ⟨g ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : ∀ (Z W : Scheme.{u}) (a : Z ⟶ W) (b : W ⟶ X) (A : X.IdealSheafData),
      (A.comap b).comap a = A.comap (a ≫ b) := by
    intro Z W a b A
    simp [Scheme.IdealSheafData.comap_comp]
  have key : ∀ A : X.IdealSheafData,
      (A.comap g).comap (g ⁻¹ᵁ U).ι = (A.comap U.ι).comap (morphismRestrict g U) := by
    intro A
    simp only [hcomp]
    simp [morphismRestrict_ι]
  rw [key]
  refine submonoid_comap_mem_of_scheme_lem (morphismRestrict g U) _ _ ?_ hmem
  rintro A ⟨D, hD, rfl⟩
  exact ⟨D.comap g, List.mem_map.mpr ⟨D, hD, rfl⟩, key D⟩

end AuxNs982

end AuxNs6572

end

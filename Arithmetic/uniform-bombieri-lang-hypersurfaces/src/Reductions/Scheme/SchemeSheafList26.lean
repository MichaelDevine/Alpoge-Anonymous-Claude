import Mathlib
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption3
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafListDefs9
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs4521

variable {k : Type u} [Field k]

def auxDef_5353 (D : AuxNs4521.{u} k) : Set ↥D.aux_sym_7690 :=
  {x : ↥D.aux_sym_7690 | ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.aux_sym_7690)}

theorem aux_iff_lem_1844 (D : AuxNs4521.{u} k) (x : ↥D.aux_sym_7690) :
    x ∈ D.auxDef_5353 ↔ ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.aux_sym_7690) :=
  Iff.rfl

end AuxNs4521

theorem comap_iff_of_scheme_sheaf_lem_3 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (J : Y.IdealSheafData) (x : ↥X) :
    x ∈ (J.comap f).support ↔ f.base x ∈ J.support := by
  simp only [Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

namespace AuxNs4521

variable {k : Type u} [Field k]

theorem eq_of_scheme_lem_380 (D : AuxNs4521.{u} k) {A : Scheme.{u}} (e : A ≅ D.aux_sym_7690) :
    (D.aux_sym_166 e).auxDef_5353 = e.hom.base ⁻¹' D.auxDef_5353 := by
  ext x
  constructor
  · rintro ⟨J, aux_sym_5952, hx⟩
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 aux_sym_5952
    exact ⟨K, hK, (comap_iff_of_scheme_sheaf_lem_3 e.hom K x).1 hx⟩
  · rintro ⟨K, hK, hx⟩
    exact ⟨K.comap e.hom, List.mem_map.2 ⟨K, hK, rfl⟩,
      (comap_iff_of_scheme_sheaf_lem_3 e.hom K x).2 hx⟩

end AuxNs4521

namespace AuxNs3839

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem aux_eq_lem_13431 (s : AuxNs3839 p I m E) (i : ℕ) :
    (s.aux_sym_8607 i).auxDef_5353 = s.auxDef_2183.iUnionDef_4 i := by
  ext x
  refine Iff.trans (AuxNs4521.aux_iff_lem_1844 (s.aux_sym_8607 i) x) ?_
  exact (AuxNs4161.aux_iff_lem_1651 s.auxDef_2183 i x).symm

end AuxNs3839

structure AuxStruct176 {k : Type u} [Field k] (μ : ℕ) (D : AuxNs4521.{u} k) : Prop where
  center_nonempty : (↑D.center.support : Set ↥D.aux_sym_7690).Nonempty
  cert : AuxNs3813 D.aux_sym_7690 D.aux_sym_535 D.ideal μ D.auxDef_5353 D.center

theorem aux_lem_21385 {k : Type u} [Field k] (hT : schemeSheafOptionDef.{u}) (μ : ℕ) :
    schemeDef_99 (fun D : AuxNs4521.{u} k => AuxStruct176 μ D) := by
  intro D A e hD
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD.center_nonempty
    refine ⟨e.inv.base x, ?_⟩
    have key : e.hom.base (e.inv.base x) = x := by
      simp
    have hmem : e.hom.base (e.inv.base x) ∈ D.center.support := by
      rw [key]; exact hx
    exact (comap_iff_of_scheme_sheaf_lem_3 e.hom D.center (e.inv.base x)).2 hmem
  · have h_step_35614 := AuxNs3813.comap_of_scheme_sheaf_lem_73 hT e hD.cert
    rw [AuxNs4521.eq_of_scheme_lem_380]
    exact h_step_35614

namespace AuxNs3839

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem aux_lt_lem_1168 (s : AuxNs3839 p I m E) (μ : ℕ)
    (hs : ∀ i < s.toAuxStruct155.length, AuxStruct176 μ (s.aux_sym_8607 i)) :
    (∀ i < s.auxDef_2183.length,
        (↑(s.auxDef_2183.center i).support : Set ↥(s.auxDef_2183.auxDef_136 i)).Nonempty) ∧
      (∀ i < s.auxDef_2183.length,
        AuxNs3813 (s.auxDef_2183.auxDef_136 i) (s.auxDef_2183.schemeDef_142 i) (s.auxDef_2183.ideal i) μ
          (s.auxDef_2183.iUnionDef_4 i) (s.auxDef_2183.center i)) := by
  constructor
  · intro i hi
    have hi' : i < s.toAuxStruct155.length := by
      rw [← s.aux_eq_lem_10399]; exact hi
    exact (hs i hi').center_nonempty
  · intro i hi
    have hi' : i < s.toAuxStruct155.length := by
      rw [← s.aux_eq_lem_10399]; exact hi
    have h := (hs i hi').cert
    rw [s.aux_eq_lem_13431 i] at h
    rw [aux_eq_lem_1919]
    exact h

end AuxNs3839

end AuxNs6572

end

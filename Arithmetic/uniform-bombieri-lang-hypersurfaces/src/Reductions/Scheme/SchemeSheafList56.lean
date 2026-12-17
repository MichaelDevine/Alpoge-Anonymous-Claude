import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem comap_of_scheme_sheaf_lem_54 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (L : List Y.IdealSheafData)
    (h : AuxNs918 q L) :
    AuxNs918 (e.hom ≫ q) (L.map (fun D => D.comap e.hom)) := by
  rw [iff_of_scheme_sheaf_lem_39] at h ⊢
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D', hD', rfl⟩ := hD
    exact SchemeSheafNs16.comap_of_scheme_sheaf_lem_62 q e D' (h.1 D' hD')
  · intro x
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := h.2 (e.hom.base x)
    refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hxU, m,
      AuxNs4495.aux_sym_166 q e c, a, ?_, ?_, ?_⟩
    · intro i hi j hj t hti aux_sym_3332
      exact hinj i (by simpa using hi) j (by simpa using hj) t hti aux_sym_3332
    · intro i hi ha
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [comap_of_sheaf_lem_11, hnone i hi' ha, Scheme.IdealSheafData.comap_top]
    · intro i hi t ht
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [comap_of_sheaf_lem_11, hsome i hi' t ht, AuxNs4495.comap_of_scheme_finset_lem_5]

namespace AuxNs4161

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem aux_eq_lem_2704 (s : AuxNs4161 p I m E) :
    s.schemeDef_142 0 = s.toAuxStruct71.isoZero.hom ≫ p := by
  rw [AuxNs4161.aux_eq_lem_10800, AuxNs4161.aux_eq_lem_621]

theorem aux_eq_lem_1192 (s : AuxNs4161 p I m E) (i : ℕ) :
    s.schemeDef_142 (i + 1) = s.toAuxStruct71.aux_sym_1013 i ≫ s.schemeDef_142 i := by
  have h : s.toAuxStruct71.aux_sym_1013 i ≫ s.toAuxStruct71.aux_sym_535 i
      = s.toAuxStruct71.aux_sym_535 (i + 1) := by
    rw [s.toAuxStruct71.aux_eq_lem_9810 i]
    exact s.toAuxStruct71.aux_eq_lem_4611 (Nat.le_succ i)
  rw [AuxNs4161.aux_eq_lem_10800, AuxNs4161.aux_eq_lem_10800, ← h, Category.assoc]

theorem aux_lem_2317 (h_step_54361 : schemeSheafDef_80.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (s : T.AuxNs274) (i : ℕ) (hi : i ≤ s.toAuxStruct71.length) :
    AlgebraicGeometry.IsNoetherian (s.toAuxStruct71.auxDef_136 i) := by
  induction i with
  | zero =>
      have : AlgebraicGeometry.IsNoetherian T.scheme := hT.aux_lem_606
      exact of_scheme_lem_251 s.toAuxStruct71.isoZero.symm
  | succ n ih =>
      have hn : n < s.toAuxStruct71.length := hi
      have : AlgebraicGeometry.IsNoetherian (s.toAuxStruct71.auxDef_136 n) := ih (le_of_lt hn)
      exact of_scheme_sheaf_lem_34 (s.toAuxStruct71.aux_lem_28122 n hn)

end AuxNs4161

private theorem aux_le_lem_10007 (h_step_47782 : schemeSheafDef_80.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (s : T.AuxNs274) :
    ∀ i : ℕ, i ≤ s.toAuxStruct71.length →
      AlgebraicGeometry.Smooth (s.schemeDef_142 i) ∧ AuxNs918 (s.schemeDef_142 i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth T.aux_sym_535 := hT.smooth
      refine ⟨?_, ?_⟩
      · rw [AuxNs4161.aux_eq_lem_2704]
        infer_instance
      · rw [AuxNs4161.aux_eq_lem_2704, s.boundary_zero]
        exact comap_of_scheme_sheaf_lem_54 T.aux_sym_535 s.toAuxStruct71.isoZero T.boundary hT.aux_sym_2968
  | succ n ih =>
      intro hn
      have hn' : n < s.toAuxStruct71.length := hn
      obtain ⟨aux_sym_4595, h_step_52795⟩ := ih (le_of_lt hn')
      have : AlgebraicGeometry.Smooth (s.schemeDef_142 n) := aux_sym_4595
      have : AlgebraicGeometry.IsNoetherian (s.toAuxStruct71.auxDef_136 (n + 1)) :=
        AuxNs4161.aux_lem_2317 h_step_47782 hT s (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(s.toAuxStruct71.auxDef_136 (n + 1)) := inferInstance
      have hπ := s.toAuxStruct71.aux_lem_28122 n hn'
      have h_step_25909 : AuxNs3933 (s.schemeDef_142 n) (s.toAuxStruct71.center n) (s.boundary n) := by
        rw [AuxNs4161.aux_eq_lem_10800]
        exact s.aux_sym_2162 n hn'
      refine ⟨?_, ?_⟩
      · rw [AuxNs4161.aux_eq_lem_1192]
        exact aux_lem_11688 h_step_25909 hπ
      · rw [AuxNs4161.aux_eq_lem_1192, s.fld_44 n hn']
        exact of_scheme_sheaf_lem_56 (s.schemeDef_142 n) (s.toAuxStruct71.aux_sym_1013 n)
          (s.toAuxStruct71.center n) (s.boundary n) hπ h_step_52795 h_step_25909

namespace AuxNs4161

theorem aux_lem_15163 (h_step_47782 : schemeSheafDef_80.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (s : T.AuxNs274) (i : ℕ) (hi : i ≤ s.toAuxStruct71.length) :
    AlgebraicGeometry.Smooth (s.schemeDef_142 i) :=
  (aux_le_lem_10007 h_step_47782 hT s i hi).1

theorem aux_lem_32185 (h_step_47782 : schemeSheafDef_80.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (s : T.AuxNs274) (i : ℕ) (hi : i ≤ s.toAuxStruct71.length) :
    AuxNs918 (s.schemeDef_142 i) (s.boundary i) :=
  (aux_le_lem_10007 h_step_47782 hT s i hi).2

theorem aux_lem_30926 (h_step_47782 : schemeSheafDef_80.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (s : T.AuxNs274) (i : ℕ) (hi : i ≤ s.toAuxStruct71.length) :
    AlgebraicGeometry.Smooth (s.toAuxStruct71.aux_sym_535 i ≫ T.aux_sym_535) := by
  rw [← AuxNs4161.aux_eq_lem_10800]
  exact aux_lem_15163 h_step_47782 hT s i hi

theorem aux_lem_13807 (h_step_47782 : schemeSheafDef_80.{u})
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (s : T.AuxNs274) (i : ℕ)
    (hi : i ≤ s.toAuxStruct71.length) :
    AuxNs918 (s.toAuxStruct71.aux_sym_535 i ≫ T.aux_sym_535) (s.boundary i) := by
  rw [← AuxNs4161.aux_eq_lem_10800]
  exact aux_lem_32185 h_step_47782 hT s i hi

end AuxNs4161

def auxDef_12866 : Prop :=
  ∀ T : AuxNs6492.{u}, T.AuxNs91 → ∀ (s : T.AuxNs274) (i : ℕ), i ≤ s.toAuxStruct71.length →
    schemeDef_59 (s.toAuxStruct71.auxDef_136 i) ≤ T.dim

namespace AuxNs6492

def aux_sym_217 (T : AuxNs6492.{u}) (s : T.AuxNs274) (i : ℕ) : AuxNs6492.{u} where
  base := T.base
  instField := T.instField
  scheme := s.toAuxStruct71.auxDef_136 i
  aux_sym_535 := s.schemeDef_142 i
  ideal := s.ideal i
  mult := T.mult
  boundary := s.boundary i

@[simp]
theorem aux_eq_lem_9333 (T : AuxNs6492.{u}) (s : T.AuxNs274) (i : ℕ) :
    (T.aux_sym_217 s i).base = T.base := rfl

@[simp]
theorem aux_eq_lem_14802 (T : AuxNs6492.{u}) (s : T.AuxNs274) (i : ℕ) :
    (T.aux_sym_217 s i).scheme = s.toAuxStruct71.auxDef_136 i := rfl

@[simp]
theorem aux_eq_lem_4739 (T : AuxNs6492.{u}) (s : T.AuxNs274) (i : ℕ) :
    (T.aux_sym_217 s i).aux_sym_535 = s.schemeDef_142 i := rfl

@[simp]
theorem aux_eq_lem_773 (T : AuxNs6492.{u}) (s : T.AuxNs274) (i : ℕ) :
    (T.aux_sym_217 s i).ideal = s.ideal i := rfl

@[simp]
theorem aux_eq_lem_6089 (T : AuxNs6492.{u}) (s : T.AuxNs274) (i : ℕ) :
    (T.aux_sym_217 s i).mult = T.mult := rfl

@[simp]
theorem aux_eq_lem_3343 (T : AuxNs6492.{u}) (s : T.AuxNs274) (i : ℕ) :
    (T.aux_sym_217 s i).boundary = s.boundary i := rfl

@[simp]
theorem aux_eq_lem_7898 (T : AuxNs6492.{u}) (s : T.AuxNs274) (i : ℕ) :
    (T.aux_sym_217 s i).dim = schemeDef_59 (s.toAuxStruct71.auxDef_136 i) := rfl

theorem AuxNs91.aux_sym_217 (h_step_47782 : schemeSheafDef_80.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (s : T.AuxNs274) (i : ℕ) (hi : i ≤ s.toAuxStruct71.length) :
    (T.aux_sym_217 s i).AuxNs91 := by
  obtain ⟨aux_sym_4595, h_step_52795⟩ := aux_le_lem_10007 h_step_47782 hT s i hi
  have : AlgebraicGeometry.Smooth (s.schemeDef_142 i) := aux_sym_4595
  have : AlgebraicGeometry.IsNoetherian (s.toAuxStruct71.auxDef_136 i) :=
    AuxNs4161.aux_lem_2317 h_step_47782 hT s i hi
  have : TopologicalSpace.NoetherianSpace ↥(s.toAuxStruct71.auxDef_136 i) := inferInstance
  refine
    { charZero := hT.charZero
      fld_2769 := ?_
      fld_1223 := AuxNs4161.aux_lem_5704 h_step_47782 hT s i hi
      one_le_mult := hT.one_le_mult
      fld_16 := ?_
      smooth := aux_sym_4595
      aux_sym_2968 := h_step_52795 }
  · show AlgebraicGeometry.LocallyOfFiniteType (s.schemeDef_142 i)
    infer_instance
  · show AlgebraicGeometry.QuasiCompact (s.schemeDef_142 i)
    exact ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

theorem aux_le_lem_3043 (hdim : auxDef_12866.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (s : T.AuxNs274) (i : ℕ) (hi : i ≤ s.toAuxStruct71.length) :
    (T.aux_sym_217 s i).dim ≤ T.dim :=
  hdim T hT s i hi

end AuxNs6492

end AuxNs6572

end

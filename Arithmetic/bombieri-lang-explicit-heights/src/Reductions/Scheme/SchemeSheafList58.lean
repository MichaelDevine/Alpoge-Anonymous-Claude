import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

namespace AuxNs6572

namespace AuxNs3509

noncomputable def auxDef_710 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) : T.scheme.IdealSheafData :=
  @schemeSheafDef_39 T.base _ _ T.scheme T.aux_sym_535 aux_sym_6589.fld_2769 T.ideal T.mult

abbrev auxDef_11811 (T : AuxNs6492.{u}) : ℕ := auxDef_11915 T.mult

noncomputable def auxDef_8956 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    AuxNs2495.AuxNs2538 T :=
  AuxNs2495.sheafDef_8 T aux_sym_6589.fld_2769 (auxDef_710 T aux_sym_6589) (auxDef_11811 T)

theorem of_sheaf_lem_31 (T : AuxNs6492.{u})
    (hft : LocallyOfFiniteType T.aux_sym_535) (W : T.scheme.IdealSheafData) (μ : ℕ)
    (h : ∃ D : AuxNs2495.AuxNs2538 T, AuxNs2495.SheafISupStruct T D hft W μ) :
    AuxNs2495.SheafISupStruct T (AuxNs2495.sheafDef_8 T hft W μ) hft W μ := by
  have he : AuxNs2495.sheafDef_8 T hft W μ = h.choose := dif_pos h
  rw [he]
  exact h.choose_spec

theorem aux_lem_25791 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h : ∃ D : AuxNs2495.AuxNs2538 T,
      AuxNs2495.SheafISupStruct T D aux_sym_6589.fld_2769 (auxDef_710 T aux_sym_6589) (auxDef_11811 T)) :
    AuxNs2495.SheafISupStruct T (auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (auxDef_710 T aux_sym_6589) (auxDef_11811 T) :=
  of_sheaf_lem_31 T aux_sym_6589.fld_2769 (auxDef_710 T aux_sym_6589) (auxDef_11811 T) h

@[reducible] noncomputable def auxDef_11962 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_8956 T aux_sym_6589).aux_sym_134 ⟶ T.scheme :=
  (auxDef_8956 T aux_sym_6589).auxDef_6827

theorem aux_eq_lem_11321 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    auxDef_11962 T aux_sym_6589 = schemeDef_161 T.scheme (auxDef_8956 T aux_sym_6589).fld_601 := rfl

theorem aux_lem_16849 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    Etale (auxDef_11962 T aux_sym_6589) := by
  rw [aux_eq_lem_11321]
  exact of_scheme_lem_40 T.scheme (auxDef_8956 T aux_sym_6589).fld_601

instance h_step_15607 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    Etale (auxDef_11962 T aux_sym_6589) :=
  aux_lem_16849 T aux_sym_6589

theorem aux_lem_11847 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    AlgebraicGeometry.Smooth (auxDef_11962 T aux_sym_6589) := by
  have : Etale (auxDef_11962 T aux_sym_6589) := aux_lem_16849 T aux_sym_6589
  infer_instance

instance h_step_12927 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    AlgebraicGeometry.Smooth (auxDef_11962 T aux_sym_6589) :=
  aux_lem_11847 T aux_sym_6589

theorem aux_lem_24739 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    AlgebraicGeometry.Flat (auxDef_11962 T aux_sym_6589) := by
  have : Etale (auxDef_11962 T aux_sym_6589) := aux_lem_16849 T aux_sym_6589
  infer_instance

instance h_step_46506 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    AlgebraicGeometry.Flat (auxDef_11962 T aux_sym_6589) :=
  aux_lem_24739 T aux_sym_6589

theorem aux_lem_30876 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    LocallyOfFiniteType (auxDef_11962 T aux_sym_6589) := by
  rw [aux_eq_lem_11321]
  exact of_scheme_lem_121 T.scheme (auxDef_8956 T aux_sym_6589).fld_601

instance h_step_55838 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    LocallyOfFiniteType (auxDef_11962 T aux_sym_6589) :=
  aux_lem_30876 T aux_sym_6589

theorem aux_surjective_lem_68 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h : AuxNs2495.SheafISupStruct T (auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (auxDef_710 T aux_sym_6589) (auxDef_11811 T)) :
    Surjective (auxDef_11962 T aux_sym_6589) := by
  rw [aux_eq_lem_11321]
  exact surjective_of_scheme_i_sup_lem_2 T.scheme (auxDef_8956 T aux_sym_6589).fld_601 h.covers

@[reducible] noncomputable def sheafDef_10 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_8956 T aux_sym_6589).aux_sym_134.IdealSheafData :=
  (auxDef_8956 T aux_sym_6589).sheafIInfDef

noncomputable def auxDef_9862 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) : AuxNs6492.{u} :=
  (auxDef_8956 T aux_sym_6589).aux_decl_73 (auxDef_710 T aux_sym_6589) (auxDef_11811 T)

@[simp] theorem aux_eq_lem_1341 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_9862 T aux_sym_6589).scheme = (auxDef_8956 T aux_sym_6589).aux_sym_134 := rfl

@[simp] theorem aux_eq_lem_2547 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_9862 T aux_sym_6589).base = T.base := rfl

@[simp] theorem aux_eq_lem_633 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_9862 T aux_sym_6589).aux_sym_535 = auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535 := rfl

@[simp] theorem comap_eq_lem_29 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_9862 T aux_sym_6589).ideal = (auxDef_710 T aux_sym_6589).comap (auxDef_11962 T aux_sym_6589) := rfl

@[simp] theorem aux_eq_lem_7430 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_9862 T aux_sym_6589).mult = auxDef_11811 T := rfl

@[simp] theorem comap_eq_lem_49 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_9862 T aux_sym_6589).boundary = T.boundary.map (fun D => D.comap (auxDef_11962 T aux_sym_6589)) := rfl

@[simp] theorem aux_eq_lem_11863 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_9862 T aux_sym_6589).dim = schemeDef_59 (auxDef_8956 T aux_sym_6589).aux_sym_134 := rfl

noncomputable def auxDef_5696 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hinv : SchemeSheafListStruct6.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) :
    AuxNs3839 (auxDef_9862 T aux_sym_6589).aux_sym_535 (auxDef_9862 T aux_sym_6589).ideal
      (auxDef_9862 T aux_sym_6589).mult (auxDef_9862 T aux_sym_6589).boundary :=
  AuxNs2495.sheafDef_7 hinv T rc (auxDef_9862 T aux_sym_6589) (sheafDef_10 T aux_sym_6589)

theorem aux_lem_14890 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hinv : SchemeSheafListStruct6.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) :
    auxDef_5696 T aux_sym_6589 hinv rc =
      AuxNs2495.sheafDef_7 hinv T rc (auxDef_9862 T aux_sym_6589) (sheafDef_10 T aux_sym_6589) := rfl

theorem aux_lem_30164 {T S : AuxNs6492.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) {d : AuxStruct155 T.scheme}
    (hd : AuxNs2495.aux_sym_188 T S φ s = some d) :
    AuxNs1146 φ s.toAuxStruct155.auxDef_203 d.auxDef_203 := by
  by_cases hex : ∃ e : AuxStruct155 T.scheme, AuxNs1146 φ s.toAuxStruct155.auxDef_203 e.auxDef_203
  · have he : AuxNs2495.aux_sym_188 T S φ s = some hex.choose := dif_pos hex
    rw [he] at hd
    have h2 : hex.choose = d := Option.some.inj hd
    exact h2 ▸ hex.choose_spec
  · have he : AuxNs2495.aux_sym_188 T S φ s = none := dif_neg hex
    rw [he] at hd
    simp at hd

theorem aux_eq_lem_8787 {T S : AuxNs6492.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (h : ∃ d : AuxStruct155 T.scheme, AuxNs1146 φ s.toAuxStruct155.auxDef_203 d.auxDef_203) :
    ∃ d : AuxStruct155 T.scheme, AuxNs2495.aux_sym_188 T S φ s = some d :=
  ⟨h.choose, dif_pos h⟩

theorem aux_eq_lem_13443 {T S : AuxNs6492.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (h : ¬ ∃ d : AuxStruct155 T.scheme, AuxNs1146 φ s.toAuxStruct155.auxDef_203 d.auxDef_203) :
    AuxNs2495.aux_sym_188 T S φ s = none :=
  dif_neg h

theorem aux_lem_24787 (T : AuxNs6492.{u}) (d : AuxStruct155 T.scheme)
    (h : d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    AuxNs2495.auxDef_11949 T d =
      (d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary h).auxDef_2183 :=
  dif_pos h

theorem aux_eq_lem_11339 (T : AuxNs6492.{u}) (d : AuxStruct155 T.scheme)
    (h : ¬ d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    AuxNs2495.auxDef_11949 T d = AuxNs2495.auxDef_8326 T :=
  dif_neg h

theorem aux_eq_lem_4936 (T : AuxNs6492.{u}) (d : AuxStruct155 T.scheme)
    (h : d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (AuxNs2495.auxDef_11949 T d).toAuxStruct71 = d.auxDef_203 := by
  rw [aux_lem_24787 T d h,
    AuxStruct155.aux_eq_lem_1208]

theorem aux_eq_lem_8337 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (aux_sym_6589 : T.AuxNs91)
    (aux_sym_8036 : aux_sym_2398 T.ideal T.mult ≠ ∅)
    (h_step_29143 : (AuxNs2495.aux_decl_30 T).AuxNs91) (d : AuxStruct155 T.scheme)
    (hd : AuxNs2495.aux_sym_188 (AuxNs2495.aux_decl_30 T)
        (auxDef_9862 (AuxNs2495.aux_decl_30 T) h_step_29143)
        (auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_29143)
        (auxDef_5696 (AuxNs2495.aux_decl_30 T) h_step_29143 hinv rc) = some d) :
    AuxNs2495.aux_sym_278 hinv T rc = AuxNs2495.auxDef_11949 T d := by
  have key : AuxNs2495.auxDef_11082 hinv T rc aux_sym_6589 = AuxNs2495.auxDef_11949 T d := by
    show (match AuxNs2495.aux_sym_188 (AuxNs2495.aux_decl_30 T)
            (auxDef_9862 (AuxNs2495.aux_decl_30 T) h_step_29143)
            (auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_29143)
            (auxDef_5696 (AuxNs2495.aux_decl_30 T) h_step_29143 hinv rc) with
          | some e => AuxNs2495.auxDef_11949 T e
          | none => AuxNs2495.auxDef_8326 T) = AuxNs2495.auxDef_11949 T d
    rw [hd]
  unfold AuxNs2495.aux_sym_278
  rw [dif_pos aux_sym_6589, if_neg aux_sym_8036, key]

theorem aux_lem_31625 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (aux_sym_6589 : T.AuxNs91)
    (aux_sym_8036 : aux_sym_2398 T.ideal T.mult ≠ ∅)
    (h_step_29143 : (AuxNs2495.aux_decl_30 T).AuxNs91) (d : AuxStruct155 T.scheme)
    (hd : AuxNs2495.aux_sym_188 (AuxNs2495.aux_decl_30 T)
        (auxDef_9862 (AuxNs2495.aux_decl_30 T) h_step_29143)
        (auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_29143)
        (auxDef_5696 (AuxNs2495.aux_decl_30 T) h_step_29143 hinv rc) = some d)
    (hm : d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    AuxNs2495.aux_sym_278 hinv T rc =
      (d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary hm).auxDef_2183 := by
  rw [aux_eq_lem_8337 hinv T rc aux_sym_6589 aux_sym_8036 h_step_29143 d hd, aux_lem_24787 T d hm]

theorem aux_eq_lem_5890 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (aux_sym_6589 : T.AuxNs91)
    (aux_sym_8036 : aux_sym_2398 T.ideal T.mult ≠ ∅)
    (h_step_29143 : (AuxNs2495.aux_decl_30 T).AuxNs91)
    (hd : AuxNs2495.aux_sym_188 (AuxNs2495.aux_decl_30 T)
        (auxDef_9862 (AuxNs2495.aux_decl_30 T) h_step_29143)
        (auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_29143)
        (auxDef_5696 (AuxNs2495.aux_decl_30 T) h_step_29143 hinv rc) = none) :
    AuxNs2495.aux_sym_278 hinv T rc = AuxNs2495.auxDef_8326 T := by
  have key : AuxNs2495.auxDef_11082 hinv T rc aux_sym_6589 = AuxNs2495.auxDef_8326 T := by
    show (match AuxNs2495.aux_sym_188 (AuxNs2495.aux_decl_30 T)
            (auxDef_9862 (AuxNs2495.aux_decl_30 T) h_step_29143)
            (auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_29143)
            (auxDef_5696 (AuxNs2495.aux_decl_30 T) h_step_29143 hinv rc) with
          | some e => AuxNs2495.auxDef_11949 T e
          | none => AuxNs2495.auxDef_8326 T) = AuxNs2495.auxDef_8326 T
    rw [hd]
  unfold AuxNs2495.aux_sym_278
  rw [dif_pos aux_sym_6589, if_neg aux_sym_8036, key]

@[simp] theorem aux_eq_zero_lem_1187 (T : AuxNs6492.{u}) :
    (AuxNs2495.auxDef_8326 T).length = 0 :=
  eq_zero_of_scheme_sheaf_lem_6 T.aux_sym_535 T.ideal T.mult T.boundary

section Append

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem aux_lem_23085 (s : AuxNs3839 p I m E) (d : AuxStruct155 (s.obj s.length))
    (h : d.AuxNs5738 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    AuxNs2495.optionDef_121 s d =
      some (d.schemeSheafListDef_44 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h) :=
  dif_pos h

theorem aux_eq_lem_15813 (s : AuxNs3839 p I m E) (d : AuxStruct155 (s.obj s.length))
    (h : ¬ d.AuxNs5738 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    AuxNs2495.optionDef_121 s d = none :=
  dif_neg h

theorem aux_lem_20430 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (d : AuxStruct155 (s.obj s.length))
    (h : d.AuxNs5738 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    AuxNs2495.auxDef_511 hinv s d =
      s.auxDef_279 (d.schemeSheafListDef_44 (s.proj s.length ≫ p) (s.ideal s.length) m
        (s.boundary s.length) h) hinv := by
  have hr := aux_lem_23085 s d h
  show (match AuxNs2495.optionDef_121 s d with
        | some t => s.auxDef_279 t hinv
        | none => s) = _
  rw [hr]

theorem aux_eq_lem_12121 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (d : AuxStruct155 (s.obj s.length))
    (h : ¬ d.AuxNs5738 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    AuxNs2495.auxDef_511 hinv s d = s := by
  have hr := aux_eq_lem_15813 s d h
  show (match AuxNs2495.optionDef_121 s d with
        | some t => s.auxDef_279 t hinv
        | none => s) = _
  rw [hr]

end Append

noncomputable def sheafListDef_2 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : AuxNs6492.{u} :=
  AuxNs2495.sheafListDef_5 S s hft extra keep

@[simp] theorem eq_of_sheaf_list_lem_7 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (sheafListDef_2 S s hft extra keep).scheme = s.obj s.length := rfl

@[simp] theorem eq_of_sheaf_list_lem_9 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (sheafListDef_2 S s hft extra keep).mult = auxDef_11915 S.mult := rfl

@[simp] theorem eq_of_sheaf_list_lem (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (sheafListDef_2 S s hft extra keep).boundary = extra ++ (s.boundary s.length).drop keep := rfl

theorem eq_of_sheaf_list_lem_12 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (sheafListDef_2 S s hft extra keep).aux_sym_535 = s.proj s.length ≫ S.aux_sym_535 := rfl

theorem of_sheaf_list_lem_56 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_step_28989 : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (hdim : (sheafListDef_2 S s hft extra keep).dim ≤ T.dim) :
    AuxNs2495.sheafDef_19 hinv T rc S s extra keep h_step_28989 =
      AuxNs2495.auxDef_511 hinv s
        (AuxStruct155.auxDef_8343 (rc (sheafListDef_2 S s hft extra keep) hdim h_step_28989).toAuxStruct71) := by
  unfold AuxNs2495.sheafDef_19
  rw [dif_pos hft]
  exact dif_pos hdim

theorem eq_of_sheaf_list_lem_23 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_step_28989 : ℕ)
    (hft : ¬ LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535)) :
    AuxNs2495.sheafDef_19 hinv T rc S s extra keep h_step_28989 = s := by
  unfold AuxNs2495.sheafDef_19
  exact dif_neg hft

theorem eq_of_sheaf_list_lem_24 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_step_28989 : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (hdim : ¬ (sheafListDef_2 S s hft extra keep).dim ≤ T.dim) :
    AuxNs2495.sheafDef_19 hinv T rc S s extra keep h_step_28989 = s := by
  unfold AuxNs2495.sheafDef_19
  rw [dif_pos hft]
  exact dif_neg hdim

@[simp] theorem aux_lem_2755 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (S : AuxNs6492.{u}) :
    AuxNs2495.auxDef_1477 hinv T rc S 0 =
      schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary := rfl

theorem aux_lem_18004 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (S : AuxNs6492.{u}) (j : ℕ) :
    AuxNs2495.auxDef_1477 hinv T rc S (j + 1) =
      AuxNs2495.sheafDef_19 hinv T rc S (AuxNs2495.auxDef_1477 hinv T rc S j) [] 0 j := rfl

theorem of_sheaf_lem_10 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (S : AuxNs6492.{u})
    (H : S.scheme.IdealSheafData) :
    AuxNs2495.sheafDef_7 hinv T rc S H =
      AuxNs2495.sheafDef_19 hinv T rc S
        (AuxNs2495.auxDef_1477 hinv T rc S S.boundary.length)
        [AuxNs2495.sheafDef_29 (AuxNs2495.auxDef_1477 hinv T rc S S.boundary.length) H]
        S.boundary.length 0 := rfl

end AuxNs3509

end AuxNs6572

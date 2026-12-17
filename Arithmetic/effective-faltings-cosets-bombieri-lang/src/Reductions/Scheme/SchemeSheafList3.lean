import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafComapLe7
import Reductions.Scheme.SchemeSheafIdealIff2
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafListEq20
import Reductions.Scheme.SchemeSheafIdeal14
import Reductions.Scheme.SchemeSheafList22
import Reductions.Scheme.SchemeSheafListDefs9
import Reductions.Scheme.SchemeSheafList26
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafList6
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

section h_step_31381

abbrev aux_sym_5574 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) : AuxNs6492.{u} :=
  sheafDef_13 T s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)

theorem aux_le_lem_9690 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    ∀ x ∈ aux_sym_2398 (s.ideal s.length) T.mult,
      aux_sym_9990 (sheafDef_22 T s) x ≤ ((aux_sym_8295 T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := aux_le_lem_7053 hG hT s
  intro x hx
  have h := le_of_sheaf_lem_10 (sheafDef_22 T s) hB
    (aux_sym_2398 (s.ideal s.length) T.mult) hx
  exact h

theorem aux_le_lem_7867 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (hcont : auxDef_5721 T s) :
    ∀ x : ↥(s.obj s.length),
      aux_sym_9990 (sheafDef_14 T s) x ≤ ((T.mult * aux_sym_8295 T s : ℕ) : ℕ∞) := by
  have hs : 1 ≤ aux_sym_8295 T s := (aux_iff_lem_311 T s).mp hcont
  have hT' : (sheafDef_13 T s (s.ideal s.length) T.mult).AuxNs91 := aux_lem_24477 hG hT s
  have h_step_26621 := aux_le_lem_9690 hG hT s
  intro x
  exact (le_of_sheaf_lem_29 hT' hs h_step_26621).2 x

theorem aux_lem_32093 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (hcont : auxDef_5721 T s) :
    (aux_sym_5574 T s).AuxNs91 := by
  have h1 : (sheafDef_13 T s (s.ideal s.length) T.mult).AuxNs91 := aux_lem_24477 hG hT s
  have aux_sym_6589 : 1 ≤ aux_sym_8295 T s := (aux_iff_lem_311 T s).mp hcont
  have h_step_26621 : ∀ x ∈ aux_sym_2398 (s.ideal s.length) T.mult,
      aux_sym_9990 (sheafDef_22 T s) x ≤ ((aux_sym_8295 T s : ℕ) : ℕ∞) :=
    aux_le_lem_9690 hG hT s
  exact (le_of_sheaf_lem_29 h1 aux_sym_6589 h_step_26621).1

theorem comap_eq_of_scheme_sheaf_lem_48 {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (x : ↥A) :
    aux_sym_9990 (J.comap (eqToHom h)) x = aux_sym_9990 J ((eqToHom h).base x) := by
  subst h
  simp

end h_step_31381

section Round

theorem aux_lem_3071 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (A : AuxNs588.{u}) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_5721 T s) :
    (AuxNs3839.aux_decl_829
          (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)
            (le_of_sheaf_lem_23 hG hT s _ _))).toAuxStruct155.AuxNs5738
      (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hs : 1 ≤ aux_sym_8295 T s := (aux_iff_lem_311 T s).mp hcont
  have hT' : (sheafDef_13 T s (s.ideal s.length) T.mult).AuxNs91 := aux_lem_24477 hG hT s
  have hsplit := aux_lem_15806 hG hT s
  have h_step_26621 := aux_le_lem_9690 hG hT s
  exact of_sheaf_lem_43 hG hT' hsplit hs h_step_26621
    (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)
      (le_of_sheaf_lem_23 hG hT s _ _))

def auxDef_12366 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (A : AuxNs588.{u}) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_5721 T s) :
    AuxNs3839 (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  AuxStruct155.schemeSheafListDef_44
    (AuxNs3839.aux_decl_829
        (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)
          (le_of_sheaf_lem_23 hG hT s _ _))).toAuxStruct155
    (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult (s.boundary s.length)
    (aux_lem_3071 hG hT A s hcont)

@[simp]
theorem aux_lem_31125 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (A : AuxNs588.{u}) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_5721 T s) :
    (auxDef_12366 hG hT A s hcont).length =
      (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)
        (le_of_sheaf_lem_23 hG hT s _ _)).length :=
  rfl

private theorem eq_of_scheme_sheaf_lem_302 {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (e : Y ≅ X) (J : X.IdealSheafData) (c : ℕ)
    (aux_sym_5952 : aux_sym_2398 (J.comap e.hom) c = ∅) : aux_sym_2398 J c = ∅ := by
  have hhom : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hinv : AlgebraicGeometry.Smooth e.inv := inferInstance
  have hp : AlgebraicGeometry.Smooth (e.hom ≫ p) := inferInstance
  have hcomp : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have key := comap_subset_of_scheme_sheaf_lem_5 k (e.hom ≫ p) e.inv (J.comap e.hom) c
  rw [hcomp, aux_sym_5952] at key
  exact Set.image_eq_empty.mp (Set.subset_empty_iff.mp key)

theorem aux_lt_lem_1188 (hG : AuxNs4678.{u}) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_5721 T s) :
    0 < (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)
      (le_of_sheaf_lem_23 hG hT s _ _)).length := by
  have aux_sym_6589 : 1 ≤ aux_sym_8295 T s := (aux_iff_lem_311 T s).mp hcont
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have h_step_43567 : (aux_sym_5574 T s).AuxNs91 := aux_lem_32093 hG hT s hcont
  have h_step_14554 : (aux_sym_5574 T s).dim ≤ n :=
    le_trans (le_of_sheaf_lem_23 hG hT s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)) hdim
  have h_step_20962 : (aux_sym_5574 T s).auxDef_7325 :=
    (AuxNs6492.aux_iff_lem_225 _).mpr (aux_le_lem_7867 hG hT s hcont)
  have h_step_36362 : sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)
      (le_of_sheaf_lem_23 hG hT s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)) =
      A (aux_sym_5574 T s) := rfl
  rw [h_step_36362]
  rcases Nat.eq_zero_or_pos (A (aux_sym_5574 T s)).length with h0 | hpos
  · exfalso
    have hcz : CharZero T.base := hT.charZero
    have aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ T.aux_sym_535) := h_step_43567.smooth
    have hres := (AuxNs4161.aux_iff_lem_1403 (A (aux_sym_5574 T s))).mp
      (hspec.aux_sym_1737 (aux_sym_5574 T s) h_step_43567 h_step_14554 h_step_20962)
    rw [AuxNs4161.aux_eq_lem_7390, h0, AuxNs4161.aux_sym_3230] at hres
    have hempty : aux_sym_2398 (sheafDef_14 T s) (T.mult * aux_sym_8295 T s) = ∅ :=
      eq_of_scheme_sheaf_lem_302 (s.proj s.length ≫ T.aux_sym_535)
        (A (aux_sym_5574 T s)).isoZero (sheafDef_14 T s) (T.mult * aux_sym_8295 T s) hres
    have h_step_11076 := (iff_of_scheme_sheaf_lem_25 T.base (s.proj s.length ≫ T.aux_sym_535)
      (sheafDef_22 T s) (s.ideal s.length) hm aux_sym_6589).mp hempty
    obtain ⟨aux_sym_5701, h_step_14542⟩ := aux_le_lem_7053 hG hT s
    have hlt := lt_of_sheaf_lem_4 (sheafDef_22 T s) h_step_14542
      (aux_sym_2398 (s.ideal s.length) T.mult) aux_sym_6589 h_step_11076
    have hpi : aux_sym_8295 T s =
        sheafDef_16 (sheafDef_22 T s) (aux_sym_2398 (s.ideal s.length) T.mult) := rfl
    rw [hpi] at hlt
    exact lt_irrefl _ hlt
  · exact hpos

theorem aux_lem_33506 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (A : AuxNs588.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (hcont : auxDef_5721 T s) :
    auxDef_3090 hinv T (aux_sym_8185 T A) s =
      s.auxDef_279 (auxDef_12366 hG hT A s hcont) hinv := by
  exact of_sheaf_lem_4 hinv T (aux_sym_8185 T A) s (sheafDef_14 T s)
    (T.mult * aux_sym_8295 T s) (le_of_sheaf_lem_23 hG hT s _ _)
    (aux_lem_3071 hG hT A s hcont)

private noncomputable def auxDef_13491 {k : Type u} [Field k] (μ : ℕ)
    (D : AuxNs4521 k) : ℕ :=
  sheafDef_16 (sheafListDef_9 D.boundary D.ideal) (aux_sym_2398 D.ideal μ)

private theorem eq_of_scheme_lem_156 {k : Type u} [Field k] (μ : ℕ)
    (D : AuxNs4521 k) {A : Scheme.{u}} (h : A = D.aux_sym_7690) :
    auxDef_13491 μ (D.aux_sym_166 (eqToIso h)) = auxDef_13491 μ D := by
  subst h
  exact congrArg (auxDef_13491 μ) (AuxNs4521.aux_eq_lem_6958 D)

private noncomputable def auxDef_2481 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (A : AuxNs588.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    AuxNs4161 (s.proj s.length ≫ T.aux_sym_535) (sheafDef_14 T s)
      (T.mult * aux_sym_8295 T s) (s.boundary s.length) :=
  sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)
    (le_of_sheaf_lem_23 hG hT s _ _)

private theorem aux_eq_lem_3017 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (A : AuxNs588.{u}) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_5721 T s) : ∀ i : ℕ,
    (auxDef_12366 hG hT A s hcont).ideal i
      = AuxNs4161.sheafComapDef_9 (auxDef_2481 hG hT A s) (s.ideal s.length)
          T.mult i := by
  intro i
  induction i with
  | zero => rfl
  | succ j ih =>
      rw [AuxNs4161.comap_of_sheaf_lem_12, ← ih]
      rfl

theorem aux_lt_lem_105 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (hcont : auxDef_5721 T s) :
    aux_sym_8295 T (auxDef_3090 hinv T (aux_sym_8185 T A) s) < aux_sym_8295 T s := by
  have hs1 : 1 ≤ aux_sym_8295 T s := (aux_iff_lem_311 T s).mp hcont
  have ht : 0 < (auxDef_12366 hG hT A s hcont).length :=
    aux_lt_lem_1188 hG hspec hT hdim s hcont
  have aux_sym_10464 : (sheafDef_13 T s (s.ideal s.length) T.mult).AuxNs91 := aux_lem_24477 hG hT s
  have hsplit := aux_lem_15806 hG hT s
  have h_step_26621 := aux_le_lem_9690 hG hT s
  have aux_sym_1726 : (auxDef_12366 hG hT A s hcont).boundary (auxDef_12366 hG hT A s hcont).length
      = (auxDef_2481 hG hT A s).boundary
          (auxDef_2481 hG hT A s).length := by
    exact eq_of_scheme_sheaf_lem_253 (auxDef_2481 hG hT A s)
      (auxDef_2481 hG hT A s).length le_rfl
  have aux_sym_9842 : (auxDef_12366 hG hT A s hcont).ideal (auxDef_12366 hG hT A s hcont).length
      = AuxNs4161.sheafComapDef_9 (auxDef_2481 hG hT A s) (s.ideal s.length)
          T.mult (auxDef_2481 hG hT A s).length := by
    exact aux_eq_lem_3017 hG hT A s hcont (auxDef_12366 hG hT A s hcont).length
  have h_step_25766 : (auxDef_12366 hG hT A s hcont).ideal (auxDef_12366 hG hT A s hcont).length
      = AuxNs4161.sheafComapDef_9 (auxDef_2481 hG hT A s)
          (sheafDef_13 T s (s.ideal s.length) T.mult).ideal
          (sheafDef_13 T s (s.ideal s.length) T.mult).mult
          (auxDef_2481 hG hT A s).length := by
    exact aux_sym_9842
  have hempty : aux_sym_2398 ((auxDef_2481 hG hT A s).ideal
      (auxDef_2481 hG hT A s).length) (T.mult * aux_sym_8295 T s) = ∅ := by
    have hres := hspec.aux_sym_1737 (aux_sym_5574 T s) (aux_lem_32093 hG hT s hcont)
      (le_trans (le_of_sheaf_lem_23 hG hT s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)) hdim)
      ((AuxNs6492.aux_iff_lem_225 _).mpr (aux_le_lem_7867 hG hT s hcont))
    have h2 := (AuxNs4161.aux_iff_lem_1403 _).mp hres
    rw [AuxNs4161.aux_eq_lem_7390] at h2
    exact h2
  have h_step_14694 := lt_of_sheaf_lem_6 hG aux_sym_10464 hsplit hs1 h_step_26621
    (auxDef_2481 hG hT A s) hempty
  have hlt : ∀ x ∈ aux_sym_2398 (AuxNs4161.sheafComapDef_9 (auxDef_2481 hG hT A s)
        (s.ideal s.length) T.mult (auxDef_2481 hG hT A s).length) T.mult,
      aux_sym_9990 (AuxNs4161.sheafComapDef_2 (auxDef_2481 hG hT A s)
        (sheafDef_22 T s) (aux_sym_8295 T s)
        (auxDef_2481 hG hT A s).length) x
        < ((aux_sym_8295 T s : ℕ) : ℕ∞) := by
    exact h_step_14694
  have aux_sym_2720 := (le_of_sheaf_lem_13 hG aux_sym_10464 hsplit hs1 h_step_26621 (auxDef_2481 hG hT A s)
    (auxDef_2481 hG hT A s).length le_rfl).2.1
  have h_step_33386 : AuxNs6137
      ((auxDef_12366 hG hT A s hcont).boundary (auxDef_12366 hG hT A s hcont).length)
      ((auxDef_12366 hG hT A s hcont).ideal (auxDef_12366 hG hT A s hcont).length)
      (AuxNs4161.sheafComapDef_10 (auxDef_2481 hG hT A s)
        (sheafListDef_10 (s.boundary s.length) (s.ideal s.length)) T.mult (aux_sym_8295 T s)
        (auxDef_2481 hG hT A s).length)
      (AuxNs4161.sheafComapDef_2 (auxDef_2481 hG hT A s) (sheafDef_22 T s)
        (aux_sym_8295 T s) (auxDef_2481 hG hT A s).length) := by
    rw [aux_sym_1726, h_step_25766]
    exact aux_sym_2720
  have hT' := aux_lem_24477 hG aux_sym_10464 (auxDef_12366 hG hT A s hcont)
  have h_step_28255 := hG.eq_of_sheaf_lem_54 _ hT' _ _ h_step_33386
  have hNM : sheafListDef_9
      ((auxDef_12366 hG hT A s hcont).boundary (auxDef_12366 hG hT A s hcont).length)
      ((auxDef_12366 hG hT A s hcont).ideal (auxDef_12366 hG hT A s hcont).length)
      = AuxNs4161.sheafComapDef_2 (auxDef_2481 hG hT A s) (sheafDef_22 T s)
          (aux_sym_8295 T s) (auxDef_2481 hG hT A s).length := by
    exact h_step_28255
  obtain ⟨aux_sym_5701, h_step_14542⟩ := aux_le_lem_7053 hG aux_sym_10464 (auxDef_12366 hG hT A s hcont)
  have h_step_23850 : ∀ x : ↥((auxDef_2481 hG hT A s).auxDef_136
        (auxDef_2481 hG hT A s).length),
      aux_sym_9990 (AuxNs4161.sheafComapDef_2 (auxDef_2481 hG hT A s)
        (sheafDef_22 T s) (aux_sym_8295 T s)
        (auxDef_2481 hG hT A s).length) x ≤ (aux_sym_5701 : ℕ∞) := by
    intro x
    have h0 : aux_sym_9990 (sheafListDef_9
        ((auxDef_12366 hG hT A s hcont).boundary (auxDef_12366 hG hT A s hcont).length)
        ((auxDef_12366 hG hT A s hcont).ideal (auxDef_12366 hG hT A s hcont).length)) x
          ≤ (aux_sym_5701 : ℕ∞) := h_step_14542 x
    rw [hNM] at h0
    exact h0
  have key : aux_sym_8295 T (s.auxDef_279 (auxDef_12366 hG hT A s hcont) hinv)
      = auxDef_13491 T.mult
        ((auxDef_12366 hG hT A s hcont).aux_sym_8607 (auxDef_12366 hG hT A s hcont).length) := by
    have h1 : aux_sym_8295 T (s.auxDef_279 (auxDef_12366 hG hT A s hcont) hinv)
        = auxDef_13491 T.mult ((s.auxDef_279 (auxDef_12366 hG hT A s hcont) hinv).aux_sym_8607
            (s.auxDef_279 (auxDef_12366 hG hT A s hcont) hinv).length) := rfl
    rw [h1, AuxNs3839.aux_lem_28720 s (auxDef_12366 hG hT A s hcont) hinv ht]
    exact eq_of_scheme_lem_156 T.mult
      ((auxDef_12366 hG hT A s hcont).aux_sym_8607 (auxDef_12366 hG hT A s hcont).length) _
  rw [aux_lem_33506 hG hinv hT A s hcont, key]
  show sheafDef_16 (sheafListDef_9
      ((auxDef_12366 hG hT A s hcont).boundary (auxDef_12366 hG hT A s hcont).length)
      ((auxDef_12366 hG hT A s hcont).ideal (auxDef_12366 hG hT A s hcont).length))
      (aux_sym_2398 ((auxDef_12366 hG hT A s hcont).ideal (auxDef_12366 hG hT A s hcont).length)
        T.mult) < aux_sym_8295 T s
  rw [hNM, aux_sym_9842]
  exact lt_of_sheaf_lem_4 _ h_step_23850 _ hs1 hlt

private theorem comap_nonempty_of_scheme_sheaf_lem_3 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (h : (J.support : Set ↥Y).Nonempty) :
    ((J.comap e.hom).support : Set ↥X).Nonempty := by
  obtain ⟨y, hy⟩ := h
  refine ⟨e.inv y, ?_⟩
  have hy2 : e.hom (e.inv y) ∈ J.support := by
    rw [Scheme.inv_hom_apply]
    exact hy
  exact (comap_iff_of_scheme_sheaf_lem_3 e.hom J (e.inv y)).mpr hy2

private theorem aux_lem_8834 {k : Type u} [Field k] {μ : ℕ}
    (hμ : 2 ≤ μ) : schemeDef_99 (fun D : AuxNs4521.{u} k => AuxStruct176 μ D) := by
  intro D A e hD
  exact ⟨comap_nonempty_of_scheme_sheaf_lem_3 e D.center hD.center_nonempty,
    AuxNs3813.of_scheme_sheaf_lem_303 _ _ _ _ _ _ hμ⟩

theorem aux_lem_23745 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (hcont : auxDef_5721 T s)
    (hm : 2 ≤ T.mult) (hs : ∀ i < s.length, AuxStruct176 T.mult (s.aux_sym_8607 i)) (i : ℕ)
    (hi : i < (auxDef_3090 hinv T (aux_sym_8185 T A) s).length) :
    AuxStruct176 T.mult ((auxDef_3090 hinv T (aux_sym_8185 T A) s).aux_sym_8607 i) := by
  have aux_sym_1515 : (aux_sym_5574 T s).AuxNs91 := aux_lem_32093 hG hT s hcont
  have hd : (aux_sym_5574 T s).dim ≤ n :=
    le_trans (le_of_sheaf_lem_23 hG hT s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)) hdim
  have h_step_55938 : (aux_sym_5574 T s).auxDef_7325 :=
    (AuxNs6492.aux_iff_lem_225 (aux_sym_5574 T s)).mpr
      (aux_le_lem_7867 hG hT s hcont)
  have ht : ∀ j < (auxDef_12366 hG hT A s hcont).length,
      AuxStruct176 T.mult ((auxDef_12366 hG hT A s hcont).aux_sym_8607 j) := by
    intro j hj
    exact ⟨hspec.center_nonempty (aux_sym_5574 T s) aux_sym_1515 hd h_step_55938 j hj,
      AuxNs3813.of_scheme_sheaf_lem_303 _ _ _ _ _ _ hm⟩
  rw [aux_lem_33506 hG hinv hT A s hcont] at hi ⊢
  exact AuxNs3839.aux_lem_3789 s (auxDef_12366 hG hT A s hcont) hinv
    (fun D => AuxStruct176 T.mult D) (aux_lem_8834 hm) hs ht i hi

end Round

section Loop

theorem aux_lem_31728 (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (rc : (S : AuxNs6492.{u}) → S.dim ≤ T.dim → S.AuxNs274)
    (s₀ : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (f : ℕ)
    (h : auxDef_5721 T (auxDef_14133 hinv T rc s₀ f)) : auxDef_5721 T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rwa [aux_eq_lem_11279] at h
  | succ n ih =>
      intro h
      by_cases hc : auxDef_5721 T (auxDef_14133 hinv T rc s₀ n)
      · exact ih hc
      · rw [aux_eq_lem_9774 hinv T rc s₀ n hc] at h
        exact ih h

theorem aux_le_lem_8584 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    {n : ℕ} {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n)
    (hcont : auxDef_5721 T (aux_sym_3614 hinv T (aux_sym_8185 T A))) : 2 ≤ T.mult := by
  have aux_sym_6589 : 1 ≤ aux_sym_8295 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) :=
    (aux_iff_lem_311 T (aux_sym_3614 hinv T (aux_sym_8185 T A))).mp hcont
  obtain ⟨aux_sym_5701, h_step_14542⟩ := aux_le_lem_7053 hG hT (aux_sym_3614 hinv T (aux_sym_8185 T A))
  have hlt : sheafDef_16 (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A)))
      (aux_sym_2398 ((aux_sym_3614 hinv T (aux_sym_8185 T A)).ideal
        (aux_sym_3614 hinv T (aux_sym_8185 T A)).length) T.mult) < T.mult :=
    lt_of_sheaf_lem_4 (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A))) h_step_14542
      (aux_sym_2398 ((aux_sym_3614 hinv T (aux_sym_8185 T A)).ideal
        (aux_sym_3614 hinv T (aux_sym_8185 T A)).length) T.mult) hT.one_le_mult
      (fun x _ => aux_lt_lem_789 hG hinv hspec hT hdim x)
  have hpi : aux_sym_8295 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) =
      sheafDef_16 (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A)))
        (aux_sym_2398 ((aux_sym_3614 hinv T (aux_sym_8185 T A)).ideal
          (aux_sym_3614 hinv T (aux_sym_8185 T A)).length) T.mult) := rfl
  rw [← hpi] at hlt
  omega

theorem aux_le_lem_10308 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n)
    (s₀ : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (f : ℕ)
    (h : auxDef_5721 T (auxDef_14133 hinv T (aux_sym_8185 T A) s₀ f)) :
    aux_sym_8295 T (auxDef_14133 hinv T (aux_sym_8185 T A) s₀ f) + f ≤ aux_sym_8295 T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rw [aux_eq_lem_11279]
      omega
  | succ m ih =>
      intro h
      by_cases hc : auxDef_5721 T (auxDef_14133 hinv T (aux_sym_8185 T A) s₀ m)
      · have aux_sym_5024 := aux_lem_18106 hinv T (aux_sym_8185 T A) s₀ m hc
        have hlt : aux_sym_8295 T (auxDef_14133 hinv T (aux_sym_8185 T A) s₀ (m + 1)) <
            aux_sym_8295 T (auxDef_14133 hinv T (aux_sym_8185 T A) s₀ m) := by
          rw [aux_sym_5024]
          exact aux_lt_lem_105 hG hinv hspec hT hdim
            (auxDef_14133 hinv T (aux_sym_8185 T A) s₀ m) hc
        have h_step_38333 := ih hc
        omega
      · exfalso
        rw [aux_eq_lem_9774 hinv T (aux_sym_8185 T A) s₀ m hc] at h
        exact hc h

theorem aux_lem_27146 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) (f : ℕ) (i : ℕ)
    (hi : i <
      (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) f).length) :
    AuxStruct176 T.mult
      ((auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) f).aux_sym_8607 i) := by
  revert i
  induction f with
  | zero =>
      intro i hi
      rw [aux_eq_lem_11279] at hi ⊢
      exact aux_lem_26472 hG hinv hspec hT hdim i hi
  | succ m ih =>
      intro i hi
      by_cases hc : auxDef_5721 T
          (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m)
      · have h_step_31363 : auxDef_5721 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) :=
          aux_lem_31728 hinv T (aux_sym_8185 T A)
            (aux_sym_3614 hinv T (aux_sym_8185 T A)) m hc
        have hm : 2 ≤ T.mult :=
          aux_le_lem_8584 hG hinv hspec hT hdim h_step_31363
        rw [aux_lem_18106 hinv T (aux_sym_8185 T A)
          (aux_sym_3614 hinv T (aux_sym_8185 T A)) m hc] at hi ⊢
        exact aux_lem_23745 hG hinv hspec hT hdim
          (auxDef_14133 hinv T (aux_sym_8185 T A) (aux_sym_3614 hinv T (aux_sym_8185 T A)) m) hc hm
          (fun j hj => ih j hj) i hi
      · rw [aux_eq_lem_9774 hinv T (aux_sym_8185 T A)
          (aux_sym_3614 hinv T (aux_sym_8185 T A)) m hc] at hi ⊢
        exact ih i hi

theorem aux_lem_6393 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) :
    ¬ auxDef_5721 T (auxDef_11198 hinv T (aux_sym_8185 T A)) := by
  intro h
  rw [aux_lem_32024 hinv T (aux_sym_8185 T A)] at h
  have hle := aux_le_lem_10308 hG hinv hspec hT hdim
    (aux_sym_3614 hinv T (aux_sym_8185 T A)) (aux_sym_8295 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) + 1) h
  omega

theorem aux_lem_12200 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (auxDef_11198 hinv T (aux_sym_8185 T A)).length) :
    AuxStruct176 T.mult ((auxDef_11198 hinv T (aux_sym_8185 T A)).aux_sym_8607 i) := by
  rw [aux_lem_32024 hinv T (aux_sym_8185 T A)] at hi ⊢
  exact aux_lem_27146 hG hinv hspec hT hdim
    (aux_sym_8295 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) + 1) i hi

theorem aux_eq_zero_lem_334 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    {n : ℕ} {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) :
    ∀ x ∈ aux_sym_2398 ((auxDef_11198 hinv T (aux_sym_8185 T A)).ideal
        (auxDef_11198 hinv T (aux_sym_8185 T A)).length) T.mult,
      aux_sym_9990 (sheafDef_22 T (auxDef_11198 hinv T (aux_sym_8185 T A))) x = 0 := by
  have hnc := aux_lem_6393 hG hinv hspec hT hdim
  have aux_sym_6647 : aux_sym_8295 T (auxDef_11198 hinv T (aux_sym_8185 T A)) = 0 := by
    by_contra aux_sym_8036
    exact hnc ((aux_iff_lem_311 T (auxDef_11198 hinv T (aux_sym_8185 T A))).mpr
      (Nat.one_le_iff_ne_zero.mpr aux_sym_8036))
  obtain ⟨aux_sym_5701, h_step_14542⟩ := aux_le_lem_7053 hG hT (auxDef_11198 hinv T (aux_sym_8185 T A))
  have hpi : aux_sym_8295 T (auxDef_11198 hinv T (aux_sym_8185 T A)) =
      sheafDef_16 (sheafDef_22 T (auxDef_11198 hinv T (aux_sym_8185 T A)))
        (aux_sym_2398 ((auxDef_11198 hinv T (aux_sym_8185 T A)).ideal
          (auxDef_11198 hinv T (aux_sym_8185 T A)).length) T.mult) := rfl
  rw [hpi] at aux_sym_6647
  exact (iff_of_sheaf_lem_3 (sheafDef_22 T (auxDef_11198 hinv T (aux_sym_8185 T A))) h_step_14542
    (aux_sym_2398 ((auxDef_11198 hinv T (aux_sym_8185 T A)).ideal
      (auxDef_11198 hinv T (aux_sym_8185 T A)).length) T.mult)).mp aux_sym_6647

private theorem list_prod_eq_of_scheme_lem_6 {X : Scheme.{u}} (m : ℕ)
    (g : Fin m → X.IdealSheafData) :
    (List.ofFn g).foldr (· * ·) ⊤ = ∏ i, g i := by
  induction m with
  | zero =>
      have h1 : List.ofFn g = [] := by simp
      rw [h1, List.foldr_nil, Fin.prod_univ_zero]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ p ih =>
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

theorem aux_lem_30591 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    {n : ℕ} {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) :
    AuxNs982.AuxNs526
      (sheafDef_13 T (auxDef_11198 hinv T (aux_sym_8185 T A))
        ((auxDef_11198 hinv T (aux_sym_8185 T A)).ideal (auxDef_11198 hinv T (aux_sym_8185 T A)).length) T.mult) := by
  refine ⟨aux_lem_24477 hG hT (auxDef_11198 hinv T (aux_sym_8185 T A)), ?_⟩
  intro x hx
  have hx' : x ∈ aux_sym_2398 ((auxDef_11198 hinv T (aux_sym_8185 T A)).ideal
      (auxDef_11198 hinv T (aux_sym_8185 T A)).length) T.mult := hx
  have aux_sym_6647 := aux_eq_zero_lem_334 hG hinv hspec hT hdim x hx'
  obtain ⟨U, e, hxU, hU⟩ :=
    (aux_lem_15806 hG hT
      (auxDef_11198 hinv T (aux_sym_8185 T A))).comap_prod_eq_lem_2 aux_sym_6647
  exact ⟨U, hxU, e, hU.trans (list_prod_eq_of_scheme_lem_6 _ _).symm⟩

end Loop

end AuxNs6572

end

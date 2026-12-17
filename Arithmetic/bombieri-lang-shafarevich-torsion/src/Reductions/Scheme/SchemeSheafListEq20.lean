import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafComapLe7
import Reductions.Scheme.SchemeSheafIdealIff2
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafIdeal14
import Reductions.Scheme.SchemeSheafListDefs9
import Reductions.Scheme.SchemeSheafList26
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafList6
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

section Transport

theorem sheaf_list_eq_of_scheme_lem_16 (B : Scheme.{u}) (E : List B.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (𝟙 B)) E = E := by
  have h : ∀ D : B.IdealSheafData, D.comap (𝟙 B) = D := fun D => by simp
  induction E with
  | nil => rfl
  | cons D E ih => rw [List.map_cons, h D, ih]

theorem comap_eq_of_scheme_sheaf_lem_140 {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (c : ℕ) :
    aux_sym_2398 (J.comap (eqToHom h)) c = (eqToHom h).base ⁻¹' aux_sym_2398 J c := by
  subst h
  simp

theorem of_list_lem_53 {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F)
    (h : (AuxNs6492.mk k A p I m E).AuxNs91) :
    (AuxNs6492.mk k A q J n F).AuxNs91 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem eq_of_scheme_sheaf_lem_253 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs4161 p I m E) (i : ℕ) (hi : i ≤ s.length) :
    (AuxNs3839.aux_decl_829 s).toAuxStruct155.aux_sym_5934 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88]
      exact s.boundary_zero.symm
  | succ i ih =>
      intro hi
      have hlt : i < s.length := hi
      rw [AuxStruct155.of_scheme_sheaf_lem_39, ih (Nat.le_of_lt hlt)]
      exact (s.fld_44 i hlt).symm

end Transport

section h_step_32475

abbrev aux_sym_8185 (T : AuxNs6492.{u}) (A : AuxNs588.{u}) :
    (S : AuxNs6492.{u}) → S.dim ≤ T.dim → S.AuxNs274 :=
  fun S _ => A S

private theorem of_scheme_lem_133 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.IsNoetherian X) : AlgebraicGeometry.QuasiCompact f := by
  have := h
  infer_instance

private theorem of_scheme_lem_224 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

theorem aux_lem_24477 (h_step_21739 : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (sheafDef_13 T s (s.ideal s.length) T.mult).AuxNs91 := by
  have hlen : s.length ≤ s.auxDef_2183.length :=
    le_of_eq (AuxNs3839.aux_eq_lem_10399 s).symm
  have aux_sym_4595 : Smooth (s.proj s.length ≫ T.aux_sym_535) := by
    have h := AuxNs4161.aux_lem_15163 aux_lem_22218 hT s.auxDef_2183
      s.length hlen
    rwa [AuxNs3839.aux_eq_lem_1919] at h
  have hnz : AuxNs2963 (s.ideal s.length) := by
    have h := AuxNs4161.aux_lem_5704 aux_lem_22218 hT
      s.auxDef_2183 s.length hlen
    rwa [AuxNs3839.aux_eq_lem_8688] at h
  have h_step_52795 : AuxNs918 (s.proj s.length ≫ T.aux_sym_535) (s.boundary s.length) := by
    have h := AuxNs4161.aux_lem_32185 aux_lem_22218 hT s.auxDef_2183
      s.length hlen
    rwa [AuxNs3839.aux_eq_lem_1919, AuxNs3839.aux_eq_lem_1314] at h
  have hno : AlgebraicGeometry.IsNoetherian (s.obj s.length) := by
    have h := AuxNs4161.aux_lem_2317 aux_lem_22218 hT s.auxDef_2183
      s.length hlen
    rwa [AuxNs3839.aux_eq_lem_16142] at h
  exact ⟨hT.charZero, of_scheme_lem_224 _ aux_sym_4595, hnz, hT.one_le_mult,
    of_scheme_lem_133 _ hno, aux_sym_4595, h_step_52795⟩

theorem le_of_sheaf_lem_23 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (sheafDef_13 T s J μ).dim ≤ T.dim := by
  rw [eq_of_sheaf_lem_21]
  have hlen : s.length ≤ s.auxDef_2183.length :=
    le_of_eq (AuxNs3839.aux_eq_lem_10399 s).symm
  have h := hG.fld_1983.fld_87 T hT s.auxDef_2183 s.length hlen
  rwa [AuxNs3839.aux_eq_lem_16142] at h

theorem aux_lem_15806 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    AuxNs6137 (s.boundary s.length) (s.ideal s.length)
      (sheafListDef_10 (s.boundary s.length) (s.ideal s.length)) (sheafDef_22 T s) := by
  have h := hG.aux_lem_25654 (sheafDef_13 T s (s.ideal s.length) T.mult)
    (aux_lem_24477 hG hT s)
  exact h

theorem aux_le_lem_7053 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    ∃ B : ℕ, ∀ x : ↥(s.obj s.length), aux_sym_9990 (sheafDef_22 T s) x ≤ (B : ℕ∞) := by
  have aux_sym_6589 := aux_lem_24477 hG hT s
  have hnz : AuxNs2963 (s.ideal s.length) := aux_sym_6589.fld_1223
  have hsplit := aux_lem_15806 hG hT s
  have h_step_22983 : AuxNs2963 (sheafDef_22 T s) :=
    hsplit.aux_lem_12699 hnz
  exact hG.fld_1983.fld_2402 (sheafDef_13 T s (s.ideal s.length) T.mult) aux_sym_6589
    (sheafDef_22 T s) h_step_22983

theorem aux_le_lem_4815 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (x : ↥(s.obj s.length)) :
    aux_sym_9990 (sheafDef_22 T s) x ≤ ((auxDef_8301 T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := aux_le_lem_7053 hG hT s
  have h : auxDef_8301 T s = sheafDef_11 (sheafDef_22 T s) := rfl
  rw [h]
  exact le_of_sheaf_lem_6 (sheafDef_22 T s) hB x

abbrev auxDef_10679 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) : AuxNs6492.{u} :=
  sheafDef_13 T s (sheafDef_22 T s) (auxDef_8301 T s)

theorem aux_lem_18368 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (hcont : auxDef_10548 T s) :
    (auxDef_10679 T s).AuxNs91 := by
  have hbase : (sheafDef_13 T s (s.ideal s.length) T.mult).AuxNs91 := aux_lem_24477 hG hT s
  have hsplit : AuxNs6137 (s.boundary s.length) (s.ideal s.length)
      (sheafListDef_10 (s.boundary s.length) (s.ideal s.length)) (sheafDef_22 T s) :=
    aux_lem_15806 hG hT s
  have h_step_52056 : AuxNs2963 (s.ideal s.length) := hbase.fld_1223
  have hnz : AuxNs2963 (sheafDef_22 T s) :=
    hsplit.aux_lem_12699 h_step_52056
  have h_step_5457 : 1 ≤ auxDef_8301 T s :=
    le_trans hT.one_le_mult ((aux_iff_lem_325 T s).1 hcont).1
  exact ⟨hbase.charZero, hbase.fld_2769, hnz, h_step_5457, hbase.fld_16, hbase.smooth,
    hbase.aux_sym_2968⟩

end h_step_32475

section Round

theorem aux_lem_22592 (hG : AuxNs4678.{u}) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_10548 T s) :
    (AuxNs3839.aux_decl_829
          (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
            (le_of_sheaf_lem_23 hG hT s _ _))).toAuxStruct155.AuxNs5738
      (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hμ : T.mult ≤ auxDef_8301 T s := ((aux_iff_lem_325 T s).1 hcont).1
  have hTop : (sheafDef_13 T s (s.ideal s.length) T.mult).AuxNs91 := aux_lem_24477 hG hT s
  have haux : (auxDef_10679 T s).AuxNs91 := aux_lem_18368 hG hT s hcont
  have hsplit : AuxNs6137 (s.boundary s.length) (s.ideal s.length)
      (sheafListDef_10 (s.boundary s.length) (s.ideal s.length)) (sheafDef_22 T s) :=
    aux_lem_15806 hG hT s
  have h_step_302 : (auxDef_10679 T s).dim ≤ n :=
    le_trans (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s)) hdim
  have h_step_55938 : (auxDef_10679 T s).auxDef_7325 :=
    (AuxNs6492.aux_iff_lem_225 (auxDef_10679 T s)).2 fun x =>
      aux_le_lem_4815 hG hT s x
  have h_step_26621 := hspec.order_le (auxDef_10679 T s) haux h_step_302 h_step_55938
  exact of_sheaf_lem_25 hG hTop hsplit hμ
    (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
      (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))) h_step_26621

def auxDef_13701 (hG : AuxNs4678.{u}) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_10548 T s) :
    AuxNs3839 (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  AuxStruct155.schemeSheafListDef_44
    (AuxNs3839.aux_decl_829
        (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
          (le_of_sheaf_lem_23 hG hT s _ _))).toAuxStruct155
    (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult (s.boundary s.length)
    (aux_lem_22592 hG hspec hT hdim s hcont)

@[simp]
theorem aux_lem_8758 (hG : AuxNs4678.{u}) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_10548 T s) :
    (auxDef_13701 hG hspec hT hdim s hcont).length =
      (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
        (le_of_sheaf_lem_23 hG hT s _ _)).length := by
  exact AuxNs3839.aux_eq_lem_11218
    (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
      (le_of_sheaf_lem_23 hG hT s _ _))

private theorem comap_nonempty_of_scheme_sheaf_lem {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    (hp : AlgebraicGeometry.Smooth p) (e : Y ≅ X) (N : X.IdealSheafData) (c : ℕ)
    (aux_sym_8036 : (aux_sym_2398 N c).Nonempty) :
    (aux_sym_2398 (N.comap e.hom) c).Nonempty := by
  have := hp
  have : AlgebraicGeometry.Smooth e.inv := inferInstance
  obtain ⟨x, hx⟩ := aux_sym_8036
  have hcomp : (N.comap e.hom).comap e.inv = N := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
    simp
  have hsub := comap_subset_of_scheme_sheaf_lem_5 k p e.inv (N.comap e.hom) c
  rw [hcomp] at hsub
  exact ⟨_, hsub (Set.mem_image_of_mem _ hx)⟩

theorem aux_lt_lem_678 (hG : AuxNs4678.{u}) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_10548 T s) :
    0 < (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
      (le_of_sheaf_lem_23 hG hT s _ _)).length := by
  have haux : (auxDef_10679 T s).AuxNs91 := aux_lem_18368 hG hT s hcont
  have h_step_302 : (auxDef_10679 T s).dim ≤ n :=
    le_trans (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s)) hdim
  have h_step_55938 : (auxDef_10679 T s).auxDef_7325 :=
    (AuxNs6492.aux_iff_lem_225 (auxDef_10679 T s)).2 fun x =>
      aux_le_lem_4815 hG hT s x
  have key : 0 < (A (auxDef_10679 T s)).length := by
    by_contra aux_sym_6647
    have hlen : (A (auxDef_10679 T s)).length = 0 := by omega
    have hres := hspec.aux_sym_1737 (auxDef_10679 T s) haux h_step_302 h_step_55938
    rw [AuxNs4161.aux_iff_lem_1403] at hres
    rw [AuxNs4161.aux_eq_lem_7390] at hres
    rw [hlen] at hres
    rw [AuxNs4161.aux_sym_3230] at hres
    have := haux.charZero
    have h_step_18671 : AlgebraicGeometry.Smooth ((A (auxDef_10679 T s)).schemeDef_142 0) :=
      AuxNs4161.aux_lem_15163 aux_lem_22218 haux
        (A (auxDef_10679 T s)) 0 (Nat.zero_le _)
    have aux_sym_8036 : (aux_sym_2398 ((auxDef_10679 T s).ideal.comap
        (A (auxDef_10679 T s)).isoZero.hom) (auxDef_10679 T s).mult).Nonempty :=
      comap_nonempty_of_scheme_sheaf_lem ((A (auxDef_10679 T s)).schemeDef_142 0) h_step_18671
        (A (auxDef_10679 T s)).isoZero (auxDef_10679 T s).ideal
        (auxDef_10679 T s).mult (((aux_iff_lem_325 T s).1 hcont).2)
    exact absurd hres (Set.nonempty_iff_ne_empty.mp aux_sym_8036)
  exact key

theorem aux_lem_5343 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (hcont : auxDef_10548 T s) :
    auxDef_12498 hinv T (aux_sym_8185 T A) s =
      s.auxDef_279 (auxDef_13701 hG hspec hT hdim s hcont) hinv := by
  have h := of_sheaf_lem_4 hinv T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
    (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))
    (aux_lem_22592 hG hspec hT hdim s hcont)
  exact h

private theorem sheaf_list_eq_of_scheme_lem_11 {A B : Scheme.{u}} (hAB : A = B)
    (F : List B.IdealSheafData) (J : B.IdealSheafData) :
    sheafListDef_9 (List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB)) F)
        (J.comap (eqToHom hAB)) = (sheafListDef_9 F J).comap (eqToHom hAB) := by
  subst hAB
  simp only [eqToHom_refl]
  rw [sheaf_list_eq_of_scheme_lem_16]
  simp

theorem comap_lem_34 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (t : AuxNs3839 (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (ht : 0 < t.length)
    (h : (s.auxDef_279 t hinv).obj (s.auxDef_279 t hinv).length = t.obj t.length) :
    sheafDef_22 T (s.auxDef_279 t hinv) =
      (sheafListDef_9 (t.boundary t.length) (t.ideal t.length)).comap (eqToHom h) := by
  have key : ∀ D : AuxNs4521.{u} T.base,
      D = (s.auxDef_279 t hinv).aux_sym_8607 (s.auxDef_279 t hinv).length →
      ∀ hh : D.aux_sym_7690 = t.obj t.length,
        sheafListDef_9 D.boundary D.ideal =
          (sheafListDef_9 (t.boundary t.length) (t.ideal t.length)).comap (eqToHom hh) := by
    intro D hD
    subst hD
    rw [AuxNs3839.aux_lem_28720 s t hinv ht]
    intro hh
    simp only [AuxNs4521.comap_eq_of_scheme_lem_38, AuxNs4521.comap_eq_of_scheme_lem_33]
    exact sheaf_list_eq_of_scheme_lem_11 hh (t.boundary t.length) (t.ideal t.length)
  exact key ((s.auxDef_279 t hinv).aux_sym_8607 (s.auxDef_279 t hinv).length) rfl h

private def auxDef_2955 {k : Type u} [Field k] (D : AuxNs4521.{u} k) : ℕ :=
  sheafDef_11 (sheafListDef_9 D.boundary D.ideal)

private theorem eq_of_scheme_lem_361 {k : Type u} [Field k] (D : AuxNs4521.{u} k)
    {Y : Scheme.{u}} (hY : Y = D.aux_sym_7690) :
    auxDef_2955 (D.aux_sym_166 (eqToIso hY)) = auxDef_2955 D := by
  subst hY
  rw [eqToIso_refl, AuxNs4521.aux_eq_lem_6958]

private theorem of_scheme_sheaf_lem_58 {X : Scheme.{u}}
    {E F : List X.IdealSheafData} {I J M N : X.IdealSheafData} (hE : E = F) (hI : I = J)
    (h : AuxNs6137 F J M N) : AuxNs6137 E I M N := by
  subst hE
  subst hI
  exact h

private theorem eq_of_scheme_sheaf_lem_263 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs4161 p I m E) (J : X.IdealSheafData) (c : ℕ) (i : ℕ) :
    (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeSheafComapDef_4 J c i
      = AuxNs4161.sheafComapDef_9 s J c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      exact congrArg
        (fun Z : (s.auxDef_136 i).IdealSheafData =>
          aux_decl_96 (Z.comap (s.aux_sym_1013 i)) (s.aux_decl_737 i) c) ih

private theorem aux_lt_lem_772 (hG : AuxNs4678.{u}) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_10548 T s) :
    0 < (auxDef_13701 hG hspec hT hdim s hcont).length := by
  rw [aux_lem_8758 hG hspec hT hdim s hcont]
  exact aux_lt_lem_678 hG hspec hT hdim s hcont

private theorem aux_eq_lem_2071 (hG : AuxNs4678.{u}) {n : ℕ}
    {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_10548 T s) :
    (auxDef_13701 hG hspec hT hdim s hcont).boundary
        (auxDef_13701 hG hspec hT hdim s hcont).length
      = (A (auxDef_10679 T s)).boundary (A (auxDef_10679 T s)).length :=
  eq_of_scheme_sheaf_lem_253 (A (auxDef_10679 T s)) (A (auxDef_10679 T s)).length le_rfl

private theorem aux_eq_lem_2293 (hG : AuxNs4678.{u}) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_10548 T s) :
    (auxDef_13701 hG hspec hT hdim s hcont).ideal (auxDef_13701 hG hspec hT hdim s hcont).length
      = AuxNs4161.sheafComapDef_9 (A (auxDef_10679 T s))
          (sheafDef_13 T s (s.ideal s.length) T.mult).ideal
          (sheafDef_13 T s (s.ideal s.length) T.mult).mult
          (A (auxDef_10679 T s)).length :=
  eq_of_scheme_sheaf_lem_263
    (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
      (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s)))
    (s.ideal s.length) T.mult
    (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
      (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))).length

private theorem aux_eq_lem_6454 (hG : AuxNs4678.{u}) {n : ℕ}
    {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_10548 T s) :
    sheafListDef_9
        ((auxDef_13701 hG hspec hT hdim s hcont).boundary
          (auxDef_13701 hG hspec hT hdim s hcont).length)
        ((auxDef_13701 hG hspec hT hdim s hcont).ideal
          (auxDef_13701 hG hspec hT hdim s hcont).length)
      = (A (auxDef_10679 T s)).ideal (A (auxDef_10679 T s)).length := by
  have h_step_53620 : T.mult ≤ auxDef_8301 T s := ((aux_iff_lem_325 T s).1 hcont).1
  have hTop : (sheafDef_13 T s (s.ideal s.length) T.mult).AuxNs91 := aux_lem_24477 hG hT s
  have haux : (auxDef_10679 T s).AuxNs91 := aux_lem_18368 hG hT s hcont
  have hsplit : AuxNs6137 (s.boundary s.length) (s.ideal s.length)
      (sheafListDef_10 (s.boundary s.length) (s.ideal s.length)) (sheafDef_22 T s) :=
    aux_lem_15806 hG hT s
  have h_step_302 : (auxDef_10679 T s).dim ≤ n :=
    le_trans (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s)) hdim
  have h_step_55938 : (auxDef_10679 T s).auxDef_7325 :=
    (AuxNs6492.aux_iff_lem_225 (auxDef_10679 T s)).2 fun x =>
      aux_le_lem_4815 hG hT s x
  have h_step_15717 := hspec.order_le (auxDef_10679 T s) haux h_step_302 h_step_55938
  have aux_sym_2720 := (sheaf_comap_lt_lem_2 hG hTop hsplit h_step_53620 (A (auxDef_10679 T s)) h_step_15717
      (A (auxDef_10679 T s)).length le_rfl).1
  have hvalid := aux_lem_24477 hG hTop (auxDef_13701 hG hspec hT hdim s hcont)
  exact hG.eq_of_sheaf_lem_54 _ hvalid _ _
    (of_scheme_sheaf_lem_58 (aux_eq_lem_2071 hG hspec hT hdim s hcont)
      (aux_eq_lem_2293 hG hspec hT hdim s hcont) aux_sym_2720)

private theorem aux_lt_lem_1147 (hG : AuxNs4678.{u}) {n : ℕ}
    {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_10548 T s) :
    sheafDef_11 ((A (auxDef_10679 T s)).ideal (A (auxDef_10679 T s)).length)
      < auxDef_8301 T s := by
  have h_step_53620 : T.mult ≤ auxDef_8301 T s := ((aux_iff_lem_325 T s).1 hcont).1
  have h_step_31372 : 1 ≤ auxDef_8301 T s := le_trans hT.one_le_mult h_step_53620
  have haux : (auxDef_10679 T s).AuxNs91 := aux_lem_18368 hG hT s hcont
  have h_step_302 : (auxDef_10679 T s).dim ≤ n :=
    le_trans (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s)) hdim
  have h_step_55938 : (auxDef_10679 T s).auxDef_7325 :=
    (AuxNs6492.aux_iff_lem_225 (auxDef_10679 T s)).2 fun x =>
      aux_le_lem_4815 hG hT s x
  have hres := hspec.aux_sym_1737 (auxDef_10679 T s) haux h_step_302 h_step_55938
  rw [AuxNs4161.aux_iff_lem_1403, AuxNs4161.aux_eq_lem_7390] at hres
  exact lt_of_scheme_sheaf_lem_8 (A (auxDef_10679 T s))
    (hspec.order_le (auxDef_10679 T s) haux h_step_302 h_step_55938) hres h_step_31372

theorem aux_lt_lem_69 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (hcont : auxDef_10548 T s) :
    auxDef_8301 T (auxDef_12498 hinv T (aux_sym_8185 T A) s) < auxDef_8301 T s := by
  have ht : 0 < (auxDef_13701 hG hspec hT hdim s hcont).length :=
    aux_lt_lem_772 hG hspec hT hdim s hcont
  have hconv : auxDef_8301 T (s.auxDef_279 (auxDef_13701 hG hspec hT hdim s hcont) hinv)
      = sheafDef_11 (sheafListDef_9
          ((auxDef_13701 hG hspec hT hdim s hcont).boundary
            (auxDef_13701 hG hspec hT hdim s hcont).length)
          ((auxDef_13701 hG hspec hT hdim s hcont).ideal
            (auxDef_13701 hG hspec hT hdim s hcont).length)) := by
    show auxDef_2955 ((s.auxDef_279 (auxDef_13701 hG hspec hT hdim s hcont) hinv).aux_sym_8607
      (s.auxDef_279 (auxDef_13701 hG hspec hT hdim s hcont) hinv).length) = _
    rw [AuxNs3839.aux_lem_28720 s (auxDef_13701 hG hspec hT hdim s hcont) hinv ht]
    exact eq_of_scheme_lem_361 _ _
  rw [aux_lem_5343 hG hinv hspec hT hdim s hcont, hconv,
    aux_eq_lem_6454 hG hspec hT hdim s hcont]
  exact aux_lt_lem_1147 hG hspec hT hdim s hcont

end Round

section h_step_43504

private theorem aux_lem_30200 (T : AuxNs6492.{u}) :
    auxDef_8301 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) =
      sheafDef_11 (sheafListDef_9 T.boundary T.ideal) := by
  rfl

private theorem aux_le_lem_9378 (hG : AuxNs4678.{u})
    (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) (N : ℕ)
    (aux_sym_3246 : ∀ f : ℕ, f ≤ N → auxDef_10548 T (auxDef_11941 hinv T (aux_sym_8185 T A) f)) (f : ℕ) :
    f ≤ N →
      auxDef_8301 T (auxDef_11941 hinv T (aux_sym_8185 T A) f) + f ≤
        sheafDef_11 (sheafListDef_9 T.boundary T.ideal) := by
  induction f with
  | zero =>
      intro _
      have h0 : auxDef_8301 T (auxDef_11941 hinv T (aux_sym_8185 T A) 0) =
          sheafDef_11 (sheafListDef_9 T.boundary T.ideal) := by
        rw [aux_eq_lem_4349 hinv T (aux_sym_8185 T A)]
        exact aux_lem_30200 T
      omega
  | succ f ih =>
      intro hf
      have hf' : f ≤ N := by omega
      have hc := aux_sym_3246 f hf'
      have aux_sym_5024 := aux_eq_lem_9375 hinv T (aux_sym_8185 T A) f hc
      have hlt := aux_lt_lem_69 hG hinv hspec hT hdim
        (auxDef_11941 hinv T (aux_sym_8185 T A) f) hc
      have h_step_38333 := ih hf'
      rw [aux_sym_5024]
      omega

theorem aux_lem_23732 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : (S : AuxNs6492.{u}) → S.dim ≤ T.dim → S.AuxNs274) {f g : ℕ} (hgf : g ≤ f)
    (h : auxDef_10548 T (auxDef_11941 hinv T rc f)) :
    auxDef_10548 T (auxDef_11941 hinv T rc g) := by
  by_contra hn
  have he := aux_le_lem_4463 hinv T rc g hn f hgf
  rw [he] at h
  exact hn h

theorem aux_le_lem_6553 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) (f : ℕ)
    (hcont : auxDef_10548 T (auxDef_11941 hinv T (aux_sym_8185 T A) f)) :
    auxDef_8301 T (auxDef_11941 hinv T (aux_sym_8185 T A) f) + f ≤
      sheafDef_11 (sheafListDef_9 T.boundary T.ideal) :=
  aux_le_lem_9378 hG hinv hspec hT hdim f
    (fun _g hg => aux_lem_23732 hinv T (aux_sym_8185 T A) hg hcont) f le_rfl

theorem aux_lem_20640 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) :
    ¬ auxDef_10548 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) := by
  intro hcont
  rw [aux_lem_8344 hinv T (aux_sym_8185 T A)] at hcont
  have aux_sym_3246 : ∀ f : ℕ, f ≤ sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1 →
      auxDef_10548 T (auxDef_11941 hinv T (aux_sym_8185 T A) f) := by
    intro f hf
    by_contra hnc
    have he := aux_le_lem_4463 hinv T (aux_sym_8185 T A) f hnc
      (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1) hf
    rw [he] at hcont
    exact hnc hcont
  have hfin := aux_le_lem_9378 hG hinv hspec hT hdim
    (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1) aux_sym_3246
    (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1) le_rfl
  omega

theorem aux_eq_lem_10398 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) (g : ℕ)
    (hg : sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1 ≤ g) :
    auxDef_11941 hinv T (aux_sym_8185 T A) g = aux_sym_3614 hinv T (aux_sym_8185 T A) := by
  have hnc : ¬ auxDef_10548 T (auxDef_11941 hinv T (aux_sym_8185 T A)
      (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1)) := by
    rw [← aux_lem_8344 hinv T (aux_sym_8185 T A)]
    exact aux_lem_20640 hG hinv hspec hT hdim
  rw [aux_lem_8344 hinv T (aux_sym_8185 T A)]
  exact aux_le_lem_4463 hinv T (aux_sym_8185 T A)
    (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1) hnc g hg

private theorem of_scheme_sheaf_lem_141 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (t : AuxNs3839 p I m E) (μ i : ℕ)
    (aux_sym_8036 : (↑(t.center i).support : Set ↥(t.obj i)).Nonempty)
    (h_step_35614 : AuxNs3813 (t.obj i) (t.proj i ≫ p) (t.ideal i) μ
      (t.auxDef_2183.iUnionDef_4 i) (t.center i)) :
    AuxStruct176 μ (t.aux_sym_8607 i) := by
  refine ⟨aux_sym_8036, ?_⟩
  rw [AuxNs3839.aux_eq_lem_13431]
  exact h_step_35614

private theorem aux_lem_24760 (hG : AuxNs4678.{u}) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcont : auxDef_10548 T s) (i : ℕ)
    (hi : i < (auxDef_13701 hG hspec hT hdim s hcont).length) :
    AuxStruct176 T.mult ((auxDef_13701 hG hspec hT hdim s hcont).aux_sym_8607 i) := by
  have haux : (auxDef_10679 T s).AuxNs91 := aux_lem_18368 hG hT s hcont
  have h_step_302 : (auxDef_10679 T s).dim ≤ n :=
    le_trans (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s)) hdim
  have h_step_55938 : (auxDef_10679 T s).auxDef_7325 :=
    (AuxNs6492.aux_iff_lem_225 (auxDef_10679 T s)).2 fun x =>
      aux_le_lem_4815 hG hT s x
  have h_step_53620 : T.mult ≤ auxDef_8301 T s := ((aux_iff_lem_325 T s).1 hcont).1
  have hTop : (sheafDef_13 T s (s.ideal s.length) T.mult).AuxNs91 := aux_lem_24477 hG hT s
  have hsplit := aux_lem_15806 hG hT s
  have h_step_26621 := hspec.order_le (auxDef_10679 T s) haux h_step_302 h_step_55938
  have h_step_41915 := hspec.cert (auxDef_10679 T s) haux h_step_302 h_step_55938
  have aux_sym_8036 := hspec.center_nonempty (auxDef_10679 T s) haux h_step_302 h_step_55938
  rw [aux_lem_8758 hG hspec hT hdim s hcont] at hi
  have hprinc := of_sheaf_lem_7 hG hTop hsplit h_step_53620
    (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
      (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))) h_step_26621 h_step_41915 i hi
  have hidl : (auxDef_13701 hG hspec hT hdim s hcont).ideal i =
      AuxNs4161.sheafComapDef_9
        (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
          (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s)))
        (s.ideal s.length) T.mult i :=
    eq_of_scheme_sheaf_lem_263
      (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
        (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s)))
      (s.ideal s.length) T.mult i
  have h_step_23906 : (auxDef_13701 hG hspec hT hdim s hcont).proj i =
      (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
        (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))).aux_sym_535 i :=
    AuxStruct155.aux_eq_lem_5169
      (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
        (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))).toAuxStruct71 i
  have aux_sym_7917 : (auxDef_13701 hG hspec hT hdim s hcont).auxDef_2183.boundary i =
      (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
        (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))).boundary i := by
    rw [AuxNs3839.aux_eq_lem_1314]
    exact eq_of_scheme_sheaf_lem_253
      (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
        (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))) i (le_of_lt hi)
  have hloc : (auxDef_13701 hG hspec hT hdim s hcont).auxDef_2183.iUnionDef_4 i =
      (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
        (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))).iUnionDef_4 i := by
    apply Set.ext
    intro x
    rw [AuxNs4161.aux_iff_lem_1651
      (auxDef_13701 hG hspec hT hdim s hcont).auxDef_2183 i x]
    constructor
    · intro hx
      rw [aux_sym_7917] at hx
      exact (AuxNs4161.aux_iff_lem_1651
        (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
          (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))) i x).2 hx
    · intro hx
      have hx' := (AuxNs4161.aux_iff_lem_1651
        (sheafDef_3 T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s)
          (le_of_sheaf_lem_23 hG hT s (sheafDef_22 T s) (auxDef_8301 T s))) i x).1 hx
      rw [← aux_sym_7917] at hx'
      exact hx'
  refine of_scheme_sheaf_lem_141 (auxDef_13701 hG hspec hT hdim s hcont) T.mult i (aux_sym_8036 i hi) ?_
  rw [h_step_23906, hidl, hloc]
  exact hprinc

private theorem aux_lt_lem_801 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) (f : ℕ) :
    ∀ i < (auxDef_11941 hinv T (aux_sym_8185 T A) f).length,
      AuxStruct176 T.mult ((auxDef_11941 hinv T (aux_sym_8185 T A) f).aux_sym_8607 i) := by
  induction f with
  | zero =>
      intro i hi
      rw [aux_eq_lem_4349 hinv T (aux_sym_8185 T A)] at hi
      rw [eq_zero_of_scheme_sheaf_lem_2] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ f ih =>
      by_cases hc : auxDef_10548 T (auxDef_11941 hinv T (aux_sym_8185 T A) f)
      · have he : auxDef_11941 hinv T (aux_sym_8185 T A) (f + 1) =
            (auxDef_11941 hinv T (aux_sym_8185 T A) f).auxDef_279
              (auxDef_13701 hG hspec hT hdim (auxDef_11941 hinv T (aux_sym_8185 T A) f) hc) hinv := by
          rw [aux_eq_lem_9375 hinv T (aux_sym_8185 T A) f hc,
            aux_lem_5343 hG hinv hspec hT hdim (auxDef_11941 hinv T (aux_sym_8185 T A) f) hc]
        rw [he]
        intro i hi
        exact AuxNs3839.aux_lem_3789 _ _ hinv
          (fun D => AuxStruct176 T.mult D)
          (aux_lem_21385 hG.aux_sym_958 T.mult) ih
          (fun j hj => aux_lem_24760 hG hspec hT hdim _ hc j hj) i hi
      · rw [aux_eq_lem_1470 hinv T (aux_sym_8185 T A) f hc]
        exact ih

theorem aux_lem_26472 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (aux_sym_3614 hinv T (aux_sym_8185 T A)).length) :
    AuxStruct176 T.mult ((aux_sym_3614 hinv T (aux_sym_8185 T A)).aux_sym_8607 i) := by
  rw [aux_lem_8344 hinv T (aux_sym_8185 T A)] at hi ⊢
  exact aux_lt_lem_801 hG hinv hspec hT hdim _ i hi

theorem aux_lt_lem_789 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u}) {n : ℕ}
    {A B : AuxNs588.{u}} (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (hdim : T.dim ≤ n)
    (x : ↥((aux_sym_3614 hinv T (aux_sym_8185 T A)).obj (aux_sym_3614 hinv T (aux_sym_8185 T A)).length)) :
    aux_sym_9990 (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A))) x < ((T.mult : ℕ) : ℕ∞) := by
  have hB : ∀ y : ↥((aux_sym_3614 hinv T (aux_sym_8185 T A)).obj (aux_sym_3614 hinv T (aux_sym_8185 T A)).length),
      aux_sym_9990 (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A))) y ≤
        ((auxDef_8301 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) : ℕ) : ℕ∞) :=
    fun y => aux_le_lem_4815 hG hT (aux_sym_3614 hinv T (aux_sym_8185 T A)) y
  have : Nonempty
      ↥((aux_sym_3614 hinv T (aux_sym_8185 T A)).obj (aux_sym_3614 hinv T (aux_sym_8185 T A)).length) := ⟨x⟩
  have aux_sym_8036 : (aux_sym_2398 (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A)))
      (sheafDef_11 (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A))))).Nonempty :=
    nonempty_of_sheaf_lem (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A))) hB
  have hnc : ¬ auxDef_10548 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) :=
    aux_lem_20640 hG hinv hspec hT hdim
  rw [aux_iff_lem_325] at hnc
  have hmax : auxDef_8301 T (aux_sym_3614 hinv T (aux_sym_8185 T A)) =
      sheafDef_11 (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A))) := rfl
  have hlt : sheafDef_11 (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A))) < T.mult := by
    by_contra hle
    push Not at hle
    exact hnc ⟨by rw [hmax]; exact hle, by rw [hmax]; exact aux_sym_8036⟩
  exact lt_of_sheaf_lem_5 (sheafDef_22 T (aux_sym_3614 hinv T (aux_sym_8185 T A))) hB hlt x

end h_step_43504

end AuxNs6572

end

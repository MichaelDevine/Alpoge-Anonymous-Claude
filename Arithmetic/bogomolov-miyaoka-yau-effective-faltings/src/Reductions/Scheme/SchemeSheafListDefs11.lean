import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafList46
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafListEq20
import Reductions.Scheme.SchemeSheafList3
import Reductions.Scheme.SchemeSheafListDefs9
import Reductions.Scheme.SchemeSheafList26
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure AuxStruct174 (hinv : SchemeSheafListStruct6.{u}) : Prop where
  cert : ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
    ∀ i < (auxDef_8669 hinv T).length,
      AuxNs3813 ((auxDef_8669 hinv T).auxDef_136 i)
        ((auxDef_8669 hinv T).schemeDef_142 i)
        ((auxDef_8669 hinv T).ideal i) T.mult
        ((auxDef_8669 hinv T).iUnionDef_4 i)
        ((auxDef_8669 hinv T).center i)
  center_nonempty : ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
    ∀ i < (auxDef_8669 hinv T).length,
      (((auxDef_8669 hinv T).center i).support :
        Set ↥((auxDef_8669 hinv T).auxDef_136 i)).Nonempty
  aux_sym_1737 : ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
    AuxNs4161.auxDef_11702 (auxDef_8669 hinv T)
  fld_2097 : ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
    aux_sym_2398 T.ideal T.mult = ∅ → (auxDef_8669 hinv T).length = 0

theorem comap_eq_of_scheme_sheaf_lem_120 {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData)
    (c : ℕ) (aux_sym_5952 : aux_sym_2398 J c = ∅) : aux_sym_2398 (J.comap (eqToHom h)) c = ∅ := by
  rw [comap_eq_of_scheme_sheaf_lem_140, aux_sym_5952, Set.preimage_empty]

private theorem eq_of_scheme_sheaf_lem_302 (hinv : SchemeSheafListStruct6.{u}) {A B : Scheme.{u}}
    (e : A ≅ B) (J : B.IdealSheafData) (c : ℕ)
    (h : aux_sym_2398 (J.comap e.hom) c = ∅) : aux_sym_2398 J c = ∅ := by
  rw [hinv.aux_sym_2465] at h
  have hb : ∀ y : ↥B, (e.hom) ((e.inv) y) = y := by
    intro y
    calc (e.hom) ((e.inv) y) = (e.inv ≫ e.hom) y := by simp
      _ = (𝟙 B) y := by rw [e.inv_hom_id]
      _ = y := by simp
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨y, hy⟩
  have hmem : (e.inv) y ∈ ⇑e.hom ⁻¹' aux_sym_2398 J c := by
    have hby : (e.hom) ((e.inv) y) = y := hb y
    simp only [Set.mem_preimage, hby]
    exact hy
  rw [h] at hmem
  simp at hmem

theorem aux_eq_zero_lem_383 (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (f : AuxNs588.{u}) (h : aux_sym_2398 T.ideal T.mult = ∅) :
    (auxDef_7918 hinv T (aux_sym_8185 T f)).length = 0 := by
  simp [auxDef_7918, h, eq_zero_of_scheme_sheaf_lem_3]

abbrev auxDef_1496 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (f : AuxNs588.{u}) : AuxNs6492.{u} :=
  sheafDef_13 T (auxDef_11198 hinv T (aux_sym_8185 T f))
    ((auxDef_11198 hinv T (aux_sym_8185 T f)).ideal (auxDef_11198 hinv T (aux_sym_8185 T f)).length) T.mult

abbrev auxDef_11143 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (f : AuxNs588.{u}) :
    AuxNs3839
      ((auxDef_11198 hinv T (aux_sym_8185 T f)).proj (auxDef_11198 hinv T (aux_sym_8185 T f)).length ≫ T.aux_sym_535)
      ((auxDef_11198 hinv T (aux_sym_8185 T f)).ideal (auxDef_11198 hinv T (aux_sym_8185 T f)).length) T.mult
      ((auxDef_11198 hinv T (aux_sym_8185 T f)).boundary (auxDef_11198 hinv T (aux_sym_8185 T f)).length) :=
  AuxNs3839.aux_decl_829 (auxDef_8669 hinv (auxDef_1496 hinv T f))

theorem aux_lem_815 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (f : AuxNs588.{u}) :
    auxDef_6762 hinv T (aux_sym_8185 T f) =
      (auxDef_11198 hinv T (aux_sym_8185 T f)).auxDef_279 (auxDef_11143 hinv T f) hinv :=
  aux_lem_20601 hinv T (aux_sym_8185 T f)

private theorem of_scheme_sheaf_lem_133 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs4161 p I m E) (i : ℕ)
    (aux_sym_8036 : (((s.center i).support : Set ↥(s.auxDef_136 i))).Nonempty)
    (hc : AuxNs3813 (s.auxDef_136 i) (s.schemeDef_142 i) (s.ideal i) m (s.iUnionDef_4 i) (s.center i)) :
    AuxStruct176 m ((AuxNs3839.aux_decl_829 s).aux_sym_8607 i) := by
  refine ⟨?_, ?_⟩
  · exact aux_sym_8036
  · rw [AuxNs3839.aux_eq_lem_13431]
    exact hc

private theorem lt_of_scheme_sheaf_lem_7 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs4161 p I m E) (i : ℕ)
    (hi : i < (AuxNs3839.aux_decl_829 s).length) : i < s.length := by
  rwa [AuxNs3839.aux_eq_lem_11218] at hi

private theorem aux_lem_20238 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (h_step_16576 : AuxStruct174 hinv) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (auxDef_6762 hinv T (aux_sym_8185 T A)).length) :
    AuxStruct176 T.mult ((auxDef_6762 hinv T (aux_sym_8185 T A)).aux_sym_8607 i) := by
  have h_step_53199 := aux_lem_30591 hG hinv hspec hT hdim
  rw [aux_lem_20601 hinv T (aux_sym_8185 T A)] at hi ⊢
  refine AuxNs3839.aux_lem_3789 _ _ hinv (fun D => AuxStruct176 T.mult D)
    (aux_lem_21385 hG.aux_sym_958 T.mult)
    (aux_lem_12200 hG hinv hspec hT hdim) ?_ i hi
  intro j hj
  have hj' := lt_of_scheme_sheaf_lem_7
    (auxDef_8669 hinv
      (sheafDef_13 T (auxDef_11198 hinv T (aux_sym_8185 T A))
        ((auxDef_11198 hinv T (aux_sym_8185 T A)).ideal (auxDef_11198 hinv T (aux_sym_8185 T A)).length) T.mult))
    j hj
  exact of_scheme_sheaf_lem_133
    (auxDef_8669 hinv
      (sheafDef_13 T (auxDef_11198 hinv T (aux_sym_8185 T A))
        ((auxDef_11198 hinv T (aux_sym_8185 T A)).ideal (auxDef_11198 hinv T (aux_sym_8185 T A)).length) T.mult))
    j
    (h_step_16576.center_nonempty _ h_step_53199 j hj')
    (h_step_16576.cert _ h_step_53199 j hj')

theorem aux_nonempty_lem_22 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (h_step_16576 : AuxStruct174 hinv) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (auxDef_7918 hinv T (aux_sym_8185 T A)).length) :
    (((auxDef_7918 hinv T (aux_sym_8185 T A)).center i).support :
      Set ↥((auxDef_7918 hinv T (aux_sym_8185 T A)).auxDef_136 i)).Nonempty := by
  by_cases aux_sym_8036 : (aux_sym_2398 T.ideal T.mult).Nonempty
  · rw [aux_eq_lem_6294 hinv T (aux_sym_8185 T A) aux_sym_8036] at hi ⊢
    exact (AuxNs3839.aux_lt_lem_1168 (auxDef_6762 hinv T (aux_sym_8185 T A)) T.mult
      (aux_lem_20238 hG hinv h_step_16576 hspec hT hdim)).1 i hi
  · exact absurd (aux_eq_zero_lem_383 hinv T A
      (Set.not_nonempty_iff_eq_empty.mp aux_sym_8036)) (by omega)

theorem aux_lem_22382 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (h_step_16576 : AuxStruct174 hinv) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (auxDef_7918 hinv T (aux_sym_8185 T A)).length) :
    AuxNs3813 ((auxDef_7918 hinv T (aux_sym_8185 T A)).auxDef_136 i)
      ((auxDef_7918 hinv T (aux_sym_8185 T A)).schemeDef_142 i)
      ((auxDef_7918 hinv T (aux_sym_8185 T A)).ideal i) T.mult
      ((auxDef_7918 hinv T (aux_sym_8185 T A)).iUnionDef_4 i)
      ((auxDef_7918 hinv T (aux_sym_8185 T A)).center i) := by
  by_cases aux_sym_8036 : (aux_sym_2398 T.ideal T.mult).Nonempty
  · rw [aux_eq_lem_6294 hinv T (aux_sym_8185 T A) aux_sym_8036] at hi ⊢
    exact (AuxNs3839.aux_lt_lem_1168 (auxDef_6762 hinv T (aux_sym_8185 T A)) T.mult
      (aux_lem_20238 hG hinv h_step_16576 hspec hT hdim)).2 i hi
  · exact absurd (aux_eq_zero_lem_383 hinv T A
      (Set.not_nonempty_iff_eq_empty.mp aux_sym_8036)) (by omega)

private theorem eq_of_scheme_sheaf_lem_21 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d : AuxNs3839 p I m E) (i j : ℕ) (h : i = j) (c : ℕ)
    (hh : aux_sym_2398 (d.ideal i) c = ∅) : aux_sym_2398 (d.ideal j) c = ∅ := by
  subst h
  exact hh

private theorem eq_of_scheme_sheaf_lem_269 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs4161 p I m E) (c : ℕ) (h : aux_sym_2398 (s.ideal s.length) c = ∅) :
    aux_sym_2398 ((AuxNs3839.aux_decl_829 s).ideal
      (AuxNs3839.aux_decl_829 s).length) c = ∅ := by
  rw [AuxNs3839.aux_eq_lem_11218, AuxNs3839.aux_eq_lem_15203]
  exact h

private theorem eq_of_scheme_sheaf_lem_163 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (t : AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (ht : aux_sym_2398 (t.ideal t.length) m = ∅) :
    aux_sym_2398 ((s.auxDef_279 t hinv).ideal (s.auxDef_279 t hinv).length) m = ∅ := by
  have hlen : (s.auxDef_279 t hinv).length = s.length + t.length :=
    AuxNs3839.aux_lem_27339 s t hinv
  rcases Nat.eq_zero_or_pos t.length with h0 | hpos
  · refine eq_of_scheme_sheaf_lem_21 (s.auxDef_279 t hinv) s.length (s.auxDef_279 t hinv).length
      (by omega) m ?_
    rw [AuxNs3839.aux_eq_lem_15965, AuxNs3839.comap_eq_lem_27 s t (le_refl s.length)]
    refine comap_eq_of_scheme_sheaf_lem_120 _ _ _ ?_
    have aux_sym_9449 : aux_sym_2398 (t.ideal 0) m = ∅ :=
      eq_of_scheme_sheaf_lem_21 t t.length 0 h0 m ht
    rw [t.aux_sym_3230] at aux_sym_9449
    exact eq_of_scheme_sheaf_lem_302 hinv t.isoZero _ _ aux_sym_9449
  · refine eq_of_scheme_sheaf_lem_21 (s.auxDef_279 t hinv) (s.length + t.length)
      (s.auxDef_279 t hinv).length hlen.symm m ?_
    rw [AuxNs3839.comap_lem_55 s t hinv hpos]
    exact comap_eq_of_scheme_sheaf_lem_120 _ _ _ ht

theorem aux_lem_10152 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (h_step_16576 : AuxStruct174 hinv) {n : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (hdim : T.dim ≤ n) :
    AuxNs4161.auxDef_11702 (auxDef_7918 hinv T (aux_sym_8185 T A)) := by
  by_cases aux_sym_8036 : (aux_sym_2398 T.ideal T.mult).Nonempty
  · have h_step_53199 := aux_lem_30591 hG hinv hspec hT hdim
    have hres := h_step_16576.aux_sym_1737 _ h_step_53199
    rw [AuxNs4161.aux_iff_lem_1403, AuxNs4161.aux_eq_lem_7390] at hres
    rw [aux_eq_lem_6294 hinv T (aux_sym_8185 T A) aux_sym_8036, AuxNs4161.aux_iff_lem_1403,
      AuxNs4161.aux_eq_lem_7390, AuxNs3839.aux_eq_lem_10399,
      AuxNs3839.aux_eq_lem_8688, aux_lem_20601 hinv T (aux_sym_8185 T A)]
    exact eq_of_scheme_sheaf_lem_163 hinv _ _ (eq_of_scheme_sheaf_lem_269 _ T.mult hres)
  · rw [AuxNs4161.aux_iff_lem_1403, AuxNs4161.aux_eq_lem_7390,
      aux_eq_zero_lem_383 hinv T A
        (Set.not_nonempty_iff_eq_empty.mp aux_sym_8036),
      AuxNs4161.aux_sym_3230, hinv.aux_sym_2465,
      Set.not_nonempty_iff_eq_empty.mp aux_sym_8036, Set.preimage_empty]

end AuxNs6572

end

import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList42
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq11
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafListLe
import Reductions.Scheme.SchemeSheafListLe5
import Reductions.Scheme.SchemeSheafComapMem
import Reductions.Scheme.SchemeSheafList41
import Reductions.Scheme.SchemeSheafList34
import Reductions.Scheme.SchemeSheafListEq
import Reductions.Scheme.SchemeSheafList59
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem comap_iff_of_scheme_sheaf_lem_2 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro h
    have h2 : J.comap (e.inv ≫ e.hom) = (J.comap e.hom).comap e.inv := by
      rw [Scheme.IdealSheafData.comap_comp]
    rw [e.inv_hom_id, Scheme.IdealSheafData.comap_id, h,
      Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · rintro rfl
    exact Scheme.IdealSheafData.comap_top ..

private theorem eq_of_scheme_sheaf_lem_123 {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D = ⊤) (E : List X.IdealSheafData) :
    sheafListDef_4 (D :: E) = sheafListDef_4 E := by
  subst h
  simp [sheafListDef_4]

private theorem eq_of_scheme_sheaf_lem_299 {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D ≠ ⊤) (E : List X.IdealSheafData) :
    sheafListDef_4 (D :: E) = D :: sheafListDef_4 E := by
  simp [sheafListDef_4, h]

theorem list_comap_of_scheme_lem_4 {X Y : Scheme.{u}} (e : X ≅ Y)
    (E : List Y.IdealSheafData) :
    sheafListDef_4 (List.map (fun D => D.comap e.hom) E) =
      List.map (fun D => D.comap e.hom) (sheafListDef_4 E) := by
  induction E with
  | nil => simp [sheafListDef_4]
  | cons D E ih =>
    by_cases h : D = ⊤
    · have h' : D.comap e.hom = ⊤ := (comap_iff_of_scheme_sheaf_lem_2 e D).mpr h
      simp only [List.map_cons, eq_of_scheme_sheaf_lem_123 h,
        eq_of_scheme_sheaf_lem_123 h', ih]
    · have h' : D.comap e.hom ≠ ⊤ := fun hc => h ((comap_iff_of_scheme_sheaf_lem_2 e D).mp hc)
      simp only [List.map_cons, eq_of_scheme_sheaf_lem_299 h,
        eq_of_scheme_sheaf_lem_299 h', ih]

private theorem eq_of_scheme_sheaf_lem_27 {Y : Scheme.{u}} (A B : List Y.IdealSheafData) :
    sheafListDef_4 (A ++ B) = sheafListDef_4 A ++ sheafListDef_4 B := by
  simp only [sheafListDef_4, List.filter_append]

private theorem eq_of_scheme_sheaf_lem_157 {Y : Scheme.{u}} (a : Y.IdealSheafData)
    {L L' : List Y.IdealSheafData} (h : sheafListDef_4 L = sheafListDef_4 L') :
    sheafListDef_4 (a :: L) = sheafListDef_4 (a :: L') := by
  by_cases ha : a = ⊤
  · rw [eq_of_scheme_sheaf_lem_123 ha L, eq_of_scheme_sheaf_lem_123 ha L']
    exact h
  · rw [eq_of_scheme_sheaf_lem_299 ha L, eq_of_scheme_sheaf_lem_299 ha L', h]

private theorem list_eq_of_scheme_sheaf_lem_4 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (E : List X.IdealSheafData) :
    sheafListDef_4 (List.map f E) = sheafListDef_4 (List.map f (sheafListDef_4 E)) := by
  induction E with
  | nil => simp [sheafListDef_4]
  | cons a E ih =>
    by_cases ha : a = ⊤
    · have h1 : sheafListDef_4 (a :: E) = sheafListDef_4 E := eq_of_scheme_sheaf_lem_123 ha E
      have h2 : f a = ⊤ := by rw [ha]; exact hf
      have h3 : sheafListDef_4 (List.map f (a :: E)) = sheafListDef_4 (List.map f E) := by
        rw [List.map_cons]
        exact eq_of_scheme_sheaf_lem_123 h2 (List.map f E)
      rw [h1, h3]
      exact ih
    · have h1 : sheafListDef_4 (a :: E) = a :: sheafListDef_4 E := eq_of_scheme_sheaf_lem_299 ha E
      rw [h1]
      simp only [List.map_cons]
      exact eq_of_scheme_sheaf_lem_157 (f a) ih

theorem list_eq_of_scheme_sheaf_lem_3 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (D : Y.IdealSheafData)
    (E E' : List X.IdealSheafData) (h : sheafListDef_4 E = sheafListDef_4 E') :
    sheafListDef_4 (List.map f E ++ [D]) = sheafListDef_4 (List.map f E' ++ [D]) := by
  rw [eq_of_scheme_sheaf_lem_27 (List.map f E) [D], eq_of_scheme_sheaf_lem_27 (List.map f E') [D],
    list_eq_of_scheme_sheaf_lem_4 f hf E, list_eq_of_scheme_sheaf_lem_4 f hf E', h]

namespace aux_sym_694

theorem scheme_le_of_sheaf_list_lem_3 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) ≤
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t := by
  have hlt : t < s.toAuxStruct71.length := ht
  have hc := comap_lem_40 T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t hlt
  rw [hc, scheme_eq_of_sheaf_lem]
  exact Scheme.Hom.le_ker_comp _ _

structure AuxNs5299 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) (t : ℕ) : Prop where
  fld_932 : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l i).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)
  fld_1214 : j < ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).length
  aux_sym_3780 : ∀ [h_step_43877 : AlgebraicGeometry.LocallyOfFiniteType
        (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      schemeSheafDef_58 T.base (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) n
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t) ≤
        ⨆ l ≤ n, schemeSheafDef_30 T.base
          (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)) (n - l)
          (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t)
  h_step_26412 :
    sheafListDef_4 (List.map (fun D => D.comap (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j)) =
      sheafListDef_4 (List.map (fun D => D.comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) (s.boundary t))
  fld_1306 : AuxNs918 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t)
  fld_2965 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t)[j]'fld_1214 =
      Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)
  aux_lem_11369 :
    AlgebraicGeometry.Smooth (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)

namespace AuxNs5299

theorem sheaf_comap_lt_of_list_lem {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140}
    {U₀ : (s.toAuxStruct71.auxDef_136 0).Opens} {t : ℕ}
    (hinv : AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ t) :
    ∀ i < t, ∃ B : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult i).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := hinv.fld_932 0 (Nat.zero_le _) i hi
  refine ⟨B, ?_⟩
  have h0 : sheafDef_30 hres hno T j hj I₀ E₀ s hpr 0 i =
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult i :=
    of_sheaf_list_lem_45 hres hno T j hj I₀ E₀ s hpr i
  simp only [Nat.sub_zero] at hB
  rw [hB, h0]

private theorem comap_eq_of_scheme_sheaf_lem_110 {X A A' B : Scheme.{u}} (ι : A' ⟶ A) (p : A ⟶ X)
    (q : A' ⟶ B) (e : B ⟶ X) (I : X.IdealSheafData) (hsq : ι ≫ p = q ≫ e) :
    (I.comap p).comap ι = (I.comap e).comap q := by
  rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp]

private theorem comap_eq_of_scheme_sheaf_lem_17 {A A' B B' : Scheme.{u}} (m : ℕ)
    (π : B ⟶ A) (aux_sym_6811 : A' ⟶ A) (ιB : B' ⟶ B) (ρ : B' ⟶ A')
    (C J : A.IdealSheafData) (J' : B.IdealSheafData)
    (c aux_sym_7230 : A'.IdealSheafData) (h_step_55876 : B'.IdealSheafData)
    (hsq : ιB ≫ π = ρ ≫ aux_sym_6811)
    (aux_sym_4296 : C.comap aux_sym_6811 = c)
    (h_step_22851 : J.comap aux_sym_6811 = aux_sym_7230)
    (aux_sym_5406 : schemeSheafComapDef_21 π C ^ m * J' = J.comap π)
    (hsucc : schemeSheafComapDef_21 ρ c ^ m * h_step_55876 = aux_sym_7230.comap ρ)
    (h_step_47782 : AuxNs5008 (schemeSheafComapDef_21 ρ c)) :
    J'.comap ιB = h_step_55876 := by
  have h_step_36500 : (schemeSheafComapDef_21 π C).comap ιB = schemeSheafComapDef_21 ρ c := by
    rw [comap_eq_of_scheme_sheaf_lem_77, comap_eq_of_scheme_sheaf_lem_77, ← Scheme.IdealSheafData.comap_comp, hsq,
      Scheme.IdealSheafData.comap_comp, aux_sym_4296]
  have h_step_2030 : schemeSheafComapDef_21 ρ c ^ m * J'.comap ιB = schemeSheafComapDef_21 ρ c ^ m * h_step_55876 := by
    rw [hsucc, ← h_step_36500, ← Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, ← Scheme.IdealSheafData.aux_sym_10190,
      aux_sym_5406, ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp, h_step_22851]
  exact (h_step_47782.pow m).aux_eq_lem_5972 h_step_2030

private theorem comap_of_sheaf_lem_7
    (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) :
    t ≤ s.length →
    (∀ i < t, ∃ B : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult i).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)) →
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  induction t with
  | zero =>
      intro _ _
      have hs0 : s.aux_sym_535 0 = s.isoZero.hom := by
        rw [← AuxStruct155.aux_eq_lem_5169 s.toAuxStruct71 0, AuxStruct155.aux_eq_lem_45,
          AuxStruct155.aux_eq_lem_14280]
      have hsq := (aux_lem_3307 hres hno T j hj I₀ E₀ s hpr 0).trans
        (congrArg (fun f => f ≫ auxDef_10328 T j hj I₀ E₀) hs0)
      have hb := comap_eq_of_scheme_sheaf_lem_110 (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr 0)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj 0) s.isoZero.hom
        (auxDef_10328 T j hj I₀ E₀) I₀ hsq
      rw [AuxStruct155.aux_eq_lem_45] at hb
      rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220]
      exact hb.trans s.aux_sym_3230.symm
  | succ t ih =>
      intro ht aux_sym_2075
      have h_step_40283 : t < s.length := Nat.lt_of_succ_le ht
      have h_step_22851 := ih (Nat.le_of_lt h_step_40283) (fun i hi => aux_sym_2075 i (Nat.lt_succ_of_lt hi))
      have := of_sheaf_list_lem_9 hres hno T j hj I₀ E₀ s hpr t
      have aux_sym_4296 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).comap
            (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
        rw [of_sheaf_list_lem_49]
        exact comap_eq_of_scheme_sheaf_lem_158 _ _
      have aux_sym_5406 : schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
              ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t) ^ T.mult *
            (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult (t + 1) =
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
            ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t) :=
        AuxStruct155.comap_of_scheme_sheaf_lem_29 (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
          (aux_sym_2075 t (Nat.lt_succ_self t))
      have aux_sym_3522 : AuxNs5124 (s.aux_sym_1013 t) (s.center t) :=
        (AuxNs3839.aux_decl_829 s).toAuxStruct155.fld_1324 t
          (by rw [AuxNs3839.aux_eq_lem_11218]; exact h_step_40283)
      exact comap_eq_of_scheme_sheaf_lem_17 T.mult ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1)) (s.aux_sym_1013 t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult (t + 1))
        (s.center t) (s.ideal t) (s.ideal (t + 1))
        (aux_lem_6069 hres hno T j hj I₀ E₀ s hpr t) aux_sym_4296 h_step_22851 aux_sym_5406
        (s.fld_2193 t h_step_40283) (of_scheme_sheaf_lem_269 aux_sym_3522)

theorem comap_eq_of_sheaf_list_lem {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140}
    {U₀ : (s.toAuxStruct71.auxDef_136 0).Opens} {t : ℕ}
    (hinv : AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  comap_of_sheaf_lem_7 hres hno T j hj I₀ E₀ s hpr t ht hinv.sheaf_comap_lt_of_list_lem

theorem comap_of_sheaf_list_lem {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140}
    {U₀ : (s.toAuxStruct71.auxDef_136 0).Opens} {t : ℕ}
    (hinv : AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
        (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι := by
  refine Eq.trans (Scheme.IdealSheafData.comap_comp ..) ?_
  exact congrArg
    (fun I : (s.toAuxStruct71.auxDef_136 t).IdealSheafData =>
      I.comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι)
    (comap_eq_of_sheaf_list_lem hinv ht)

theorem subset_of_sheaf_list_lem {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140}
    {U₀ : (s.toAuxStruct71.auxDef_136 0).Opens} {t : ℕ}
    (hinv : AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91)
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))
    (ht : t < s.length) :
    (↑((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      aux_sym_2398 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t) T.mult := by
  have ht' : t < s.toAuxStruct71.length := ht
  have h_step_37723 : t ≤ s.length := le_of_lt ht
  have h_step_8699 : 0 < T.mult := hm
  have : AlgebraicGeometry.Smooth (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.aux_lem_11369
  have : AlgebraicGeometry.IsClosedImmersion
      (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    aux_lem_26392 T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have : AlgebraicGeometry.Smooth
      (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) := by
    rw [aux_lem_6030 T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact aux_lem_16272 T j hj I₀ E₀ s U₀ hV t (le_of_lt ht')
  have hdom := hinv.aux_sym_3780 (T.mult - 1) (Nat.sub_lt h_step_8699 Nat.one_pos)
  have h_step_10417 : ∀ l < T.mult,
      sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact le_of_sheaf_list_lem_3 hres hno T j hj I₀ E₀ s hpr h_step_43223 l hl t h_step_37723
      (hinv.sheaf_comap_lt_of_list_lem) (hinv.fld_932 l (le_of_lt hl))
  have hc : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t =
      schemeSheafDef_75 (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) :=
    comap_lem_40 T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht'
  have h_step_2030 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
      (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι :=
    comap_of_sheaf_list_lem hinv h_step_37723
  intro x hx
  rw [hc, eq_of_scheme_sheaf_lem_86] at hx
  obtain ⟨y, hy0, rfl⟩ := hx
  have hy1 : y ∈ aux_sym_2398 ((s.ideal t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) T.mult :=
    comap_subset_lem_2 T j hj I₀ E₀ s U₀ hV t ht' hy0
  have hy2 : y ∈ aux_sym_2398
      (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
        (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)) T.mult := by
    rw [h_step_2030]
    exact hy1
  exact mem_of_sheaf_comap_lem_2 T.base
    (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
    (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) T.mult hm
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t)
    (fun l => sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t) hdom h_step_10417 y hy2

private theorem scheme_eq_lem_76 {A S P : Scheme.{u}} (g : A ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion g] (f : S ⟶ P) :
    Scheme.Hom.ker (g ≫ f) = Scheme.Hom.ker ((Scheme.Hom.ker g).subschemeι ≫ f) := by
  symm
  rw [← scheme_eq_lem_87 g, Category.assoc, Scheme.Hom.ker_comp_of_isIso]

private theorem comap_eq_of_scheme_sheaf_lem_218 {A S P : Scheme.{u}} (e : A ≅ S) (f : S ⟶ P)
    (C : A.IdealSheafData) :
    schemeSheafDef_75 (e.hom ≫ f) C = schemeSheafDef_75 f (C.comap e.inv) := by
  have : AlgebraicGeometry.IsClosedImmersion (C.subschemeι ≫ e.hom) := inferInstance
  have aux_sym_5181 : Scheme.Hom.ker (C.subschemeι ≫ e.hom) = C.comap e.inv := by
    rw [← scheme_eq_of_sheaf_lem]
    exact comap_eq_of_scheme_sheaf_lem_175 e C
  rw [scheme_eq_of_sheaf_lem, scheme_eq_of_sheaf_lem, ← Category.assoc,
    scheme_eq_lem_76 (C.subschemeι ≫ e.hom) f, aux_sym_5181]

theorem scheme_of_sheaf_list_lem_2 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140}
    {U₀ : (s.toAuxStruct71.auxDef_136 0).Opens} {t : ℕ}
    (hinv : AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : schemeSheafListDef_18.{u}) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91)
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))
    (ht : t < s.length) :
    AuxNs3933 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) := by
  have ht' : t < s.toAuxStruct71.length := ht
  have aux_sym_4595 : AlgebraicGeometry.Smooth (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.aux_lem_11369
  have hci : AlgebraicGeometry.IsClosedImmersion
      (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    aux_lem_26392 T j hj I₀ E₀ s hres hno hpr U₀ hU t
  obtain ⟨e, he⟩ :
      ∃ e : _ ≅ (Scheme.Hom.ker
          (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).subscheme,
        e.hom ≫ (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι =
          schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t :=
    ⟨(schemeDef_78 (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).symm,
      scheme_eq_lem_51 (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)⟩
  have hcomp : e.inv ≫ schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t =
      (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
    calc e.inv ≫ schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t
        = e.inv ≫ (e.hom ≫
            (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι) := by
          rw [he]
      _ = (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
          rw [Iso.inv_hom_id_assoc]
  have h_step_27617 : AuxNs918 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) := by
    have h1 := of_scheme_sheaf_lem_183 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) j hinv.fld_1214 hinv.fld_1306
    rwa [eq_of_list_lem_90 _ _ hinv.fld_1214, hinv.fld_2965] at h1
  have h_step_9523 : AuxNs3933
      (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j)) := by
    rw [aux_lem_6030 T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact of_scheme_sheaf_lem_300 _ _ _ _ hinv.h_step_26412.symm
      (list_comap_lem T j hj I₀ E₀ s U₀ hV t ht')
  have hq : e.inv ≫ (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      = (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t := by
    rw [← Category.assoc, hcomp]
  have h_step_20517 : List.map (fun D => D.comap e.inv)
        (List.map (fun D => D.comap (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t))
          (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j))
      = List.map (fun D => D.comap
          (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
          (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro D _
    simp only [Function.comp_apply]
    rw [← Scheme.IdealSheafData.comap_comp, hcomp]
  have h_step_26588 : AuxNs3933
      ((Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      (((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι).comap e.inv)
      (List.map (fun D => D.comap
          (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
        (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j)) := by
    have h2 := comap_of_scheme_sheaf_lem_31
      (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) e.symm
      ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j)) h_step_9523
    rw [← hq, ← h_step_20517]
    exact h2
  have h_step_7688 := hlift T.base ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t)
      (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) h_step_27617
      (((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι).comap e.inv) h_step_26588
  have h_step_5657 := comap_eq_of_scheme_sheaf_lem_218 e
      (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι
      ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι)
  rw [he] at h_step_5657
  rw [← h_step_5657, ← comap_lem_40 T j hj I₀ E₀ s hres hno hpr U₀ hU hm
    hsupp t ht'] at h_step_7688
  exact h_step_7688

theorem of_sheaf_list_lem_18 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140}
    {U₀ : (s.toAuxStruct71.auxDef_136 0).Opens} {t : ℕ}
    (hinv : AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : schemeSheafListDef_18.{u}) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91)
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))
    (ht : t < s.length) :
    AuxNs3933 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) := by
  refine of_scheme_sheaf_lem_289 _ _ _ j hinv.fld_1214 ?_
  rw [eq_of_list_lem_90 _ j hinv.fld_1214, hinv.fld_2965]
  exact scheme_of_sheaf_list_lem_2 hinv hlift hm hV hU hsupp ht

theorem sheaf_comap_exists_of_list_lem
    {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140}
    {U₀ : (s.toAuxStruct71.auxDef_136 0).Opens} {t : ℕ}
    (hinv : AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (hlift : schemeSheafListDef_18.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t) := by
  by_cases hlm : l < T.mult
  · have h_step_27135 : AlgebraicGeometry.IsNoetherian
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      of_sheaf_list_lem_12 hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
    have aux_sym_4595 : AlgebraicGeometry.Smooth (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
      hinv.aux_lem_11369
    have h_step_37723 : t ≤ s.length := le_of_lt ht
    have aux_sym_5406 : sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t ^ (T.mult - l) :=
      le_of_sheaf_list_lem_3 hres hno T j hj I₀ E₀ s hpr h_step_43223 l hlm t h_step_37723
        hinv.sheaf_comap_lt_of_list_lem (hinv.fld_932 l hl)
    have hcs := subset_of_scheme_sheaf_lem_9 T.base
      (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t) l T.mult hlm aux_sym_5406
    have hsub := subset_of_sheaf_list_lem hinv h_step_43223 hm hV hU hsupp ht
    have hle : sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t ≤
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
      le_of_scheme_sheaf_lem_56 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
        (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t)
        (of_sheaf_list_lem_18 hinv hlift hm hV hU hsupp ht) (T.mult - l)
        (fun x hx => hcs (hsub hx))
    have hlen : t < (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).length := by
      rw [eq_of_sheaf_list_lem_15 hres hno T j hj I₀ E₀ s hpr]
      exact ht
    obtain ⟨B, hB, -⟩ := sheaf_comap_eq_lem_2
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t) (T.mult - l)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).fld_1324 t hlen) hle
    exact ⟨B, hB⟩
  · refine ⟨(sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t).comap
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, pow_zero, one_mul]

theorem le_of_sheaf_list_lem_6 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140}
    {U₀ : (s.toAuxStruct71.auxDef_136 0).Opens} {t : ℕ}
    (hinv : AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (hlift : schemeSheafListDef_18.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t ≤
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.aux_lem_11369
  refine le_of_scheme_sheaf_lem_56 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
    (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t)
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t)
    (of_sheaf_list_lem_18 hinv hlift hm hV hU hsupp ht) (T.mult - l) ?_
  by_cases hlm : l < T.mult
  · have h_step_37723 : t ≤ s.length := le_of_lt ht
    have aux_sym_5406 : sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t ^ (T.mult - l) :=
      le_of_sheaf_list_lem_3 hres hno T j hj I₀ E₀ s hpr h_step_43223 l hlm t h_step_37723
        hinv.sheaf_comap_lt_of_list_lem (hinv.fld_932 l hl)
    have hcs := subset_of_scheme_sheaf_lem_9 T.base
      (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t) l T.mult hlm aux_sym_5406
    have hsub := subset_of_sheaf_list_lem hinv h_step_43223 hm hV hU hsupp ht
    exact fun x hx => hcs (hsub hx)
  · have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, eq_of_sheaf_lem_53]
    exact Set.subset_univ _

end AuxNs5299

theorem of_scheme_sheaf_lem_23 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (h_step_35869 : AuxNs918 T.aux_sym_535 E₀) (h_step_34832 : j < E₀.length)
    (h_step_29053 : E₀[j]'h_step_34832 = Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : sheafListDef_4 (List.map
          (fun D => D.comap (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
        sheafListDef_4 (List.map (fun D => D.comap U₀.ι) (s.boundary 0))) :
    AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ 0 := by
  have h_step_45398 : AlgebraicGeometry.Smooth T.aux_sym_535 := inferInstance
  have h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := inferInstance
  have hps : schemeDef_52 hres hno T j hj I₀ E₀ s hpr 0 = T.aux_sym_535 :=
    eq_of_sheaf_list_lem_19 hres hno T j hj I₀ E₀ s hpr
  have aux_sym_7917 : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ 0 = E₀ :=
    eq_of_sheaf_list_lem_32 hres hno T j hj I₀ E₀ s hpr
  have hidx : j < ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ 0).length := by
    rw [aux_sym_7917]; exact h_step_34832
  have aux_sym_6653 : schemeSheafDef_58 T.base T.aux_sym_535 0 I₀ = I₀ := by
    have h1 := eq_of_sheaf_lem_46 T.base T.aux_sym_535 I₀ 1
    have h2 := eq_of_sheaf_lem_17 T.base T.aux_sym_535 I₀
    rw [h1, Nat.sub_self] at h2
    exact h2
  have h_step_30569 : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult 0 = I₀ := by
    have e1 := of_sheaf_list_lem_45 hres hno T j hj I₀ E₀ s hpr 0
    have e2 := of_sheaf_list_lem_58 hres hno T j hj I₀ E₀ s hpr 0
    rw [e2, aux_sym_6653] at e1
    exact e1.symm
  refine
    { fld_932 := ?_
      fld_1214 := hidx
      aux_sym_3780 := ?_
      h_step_26412 := ?_
      fld_1306 := ?_
      fld_2965 := ?_
      aux_lem_11369 := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro h_step_29360 n _
    have h_step_54194 := @eq_of_scheme_sheaf_lem_376 T.base _ _
      (schemeDef_52 hres hno T j hj I₀ E₀ s hpr 0) T.aux_sym_535 h_step_29360 h_step_18158 hps n I₀
    have key : schemeSheafDef_58 T.base (schemeDef_52 hres hno T j hj I₀ E₀ s hpr 0) n
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult 0) =
        sheafDef_30 hres hno T j hj I₀ E₀ s hpr n 0 := by
      rw [h_step_30569]
      exact h_step_54194.trans (of_sheaf_list_lem_58 hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_trans (le_of_eq key) (le_iSup_of_le n (le_iSup_of_le le_rfl (le_of_eq ?_)))
    simp only [Nat.sub_self, eq_of_scheme_sheaf_lem_139]
  · rw [aux_sym_7917]
    exact hcmp
  · rw [hps, aux_sym_7917]
    exact h_step_35869
  · revert hidx
    rw [aux_sym_7917]
    intro h
    exact h_step_29053
  · rw [hps]
    exact h_step_45398

end aux_sym_694

end AuxNs6572

end

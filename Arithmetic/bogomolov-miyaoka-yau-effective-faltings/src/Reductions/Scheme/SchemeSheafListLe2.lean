import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList2
import Reductions.Scheme.SchemeSheafList32
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafListIff2
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafListEq
import Reductions.Scheme.SchemeSheafList15
import Reductions.Scheme.SchemeSheafComap8
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafComap10
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem aux_le_lem_7373 (n : ℕ) : ¬ ((n : ℕ∞) + 1 ≤ (n : ℕ∞)) := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top n)]
  exact lt_irrefl _

private def schemeSheafDef_8 {X : Scheme.{u}} (d : AuxStruct155 X)
    (aux_sym_2105 : (d.obj 0).IdealSheafData) (t : ℕ) : (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) aux_sym_2105
    (fun n ih => schemeSheafDef_9 (d.map n) (d.center n) ih) t

private theorem of_scheme_sheaf_lem_158 {X : Scheme.{u}} (d : AuxStruct155 X)
    (aux_sym_2105 : (d.obj 0).IdealSheafData) (t : ℕ) :
    schemeSheafDef_8 d aux_sym_2105 (t + 1) =
      schemeSheafDef_9 (d.map t) (d.center t) (schemeSheafDef_8 d aux_sym_2105 t) := rfl

private theorem le_of_scheme_sheaf_lem_65 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : AuxNs4161 p I m E) (n : ℕ) :
    n ≤ S.length → E.length ≤ (S.boundary n).length := by
  induction n with
  | zero =>
    intro _
    simp [S.boundary_zero]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : (S.boundary (n + 1)).length = (S.boundary n).length + 1 := by
      rw [S.fld_44 n (by omega)]
      simp
    omega

private theorem comap_eq_of_scheme_sheaf_lem_92 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : AuxNs4161 p I m E) (j : ℕ) (hj : j < E.length)
    (h : j < (S.boundary 0).length) :
    (S.boundary 0).get ⟨j, h⟩ = (E.get ⟨j, hj⟩).comap S.isoZero.hom := by
  have hb := S.boundary_zero
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h, List.getElem_map]

private theorem of_scheme_sheaf_lem_274 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : AuxNs4161 p I m E) (j n : ℕ) (hn : n < S.length)
    (hjn : j < (S.boundary n).length) (h : j < (S.boundary (n + 1)).length) :
    (S.boundary (n + 1)).get ⟨j, h⟩ =
      schemeSheafDef_9 (S.aux_sym_1013 n) (S.center n) ((S.boundary n).get ⟨j, hjn⟩) := by
  have hb := S.fld_44 n hn
  have hlen : j < (List.map (schemeSheafDef_9 (S.aux_sym_1013 n) (S.center n))
      (S.boundary n)).length := by
    rw [List.length_map]
    exact hjn
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h]
  simp [List.getElem_append_left hlen]

private theorem aux_eq_lem_2064 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    aux_sym_694.schemeSheafDef_33 T j hj ^ T.mult * aux_sym_694.sheafComapDef T j hj = T.ideal := by
  obtain ⟨J, aux_sym_5952⟩ := sheaf_eq_lem T hV j hj
  have hex : schemeSheafComapDef_21 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)
      = aux_sym_694.schemeSheafDef_33 T j hj := by
    rw [comap_eq_of_scheme_sheaf_lem_77, Scheme.IdealSheafData.comap_id]
  have hA : (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) = T.ideal := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  have h1 : ∃ B, schemeSheafComapDef_21 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj) ^ T.mult * B
      = (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) := by
    refine ⟨J, ?_⟩
    rw [hex, hA]
    exact aux_sym_5952
  have h2 := eq_of_scheme_sheaf_lem_369 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (schemeSheafComapDef_21 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)) T.mult h1
  rw [hex, hA] at h2
  unfold aux_sym_694.sheafComapDef
  rw [hex, hA]
  exact h2

theorem eq_of_scheme_sheaf_lem_289 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(schemeSheafDef_75 ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) :=
  eq_of_scheme_sheaf_lem_86 ι Z

namespace AuxNs2948

theorem of_scheme_sheaf_lem_209 {X : Scheme.{u}} (d : AuxStruct155 X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) :
    (↑(auxDef_13524 d B t).support : Set ↥(d.obj t)) =
      ⇑(d.proj t ≫ d.isoZero.inv) ⁻¹' (↑B.support : Set ↥(d.obj 0)) := by
  induction t with
  | zero =>
    have h0 : d.proj 0 ≫ d.isoZero.inv = 𝟙 (d.obj 0) := by
      rw [AuxStruct155.aux_eq_lem_45]
      exact d.isoZero.hom_inv_id
    rw [eq_of_scheme_sheaf_lem_137, h0]
    ext x
    simp only [Set.mem_preimage, Scheme.Hom.id_base, TopCat.id_app]
  | succ t ih =>
    have hcomp : d.proj (t + 1) ≫ d.isoZero.inv
        = d.map t ≫ (d.proj t ≫ d.isoZero.inv) := by
      rw [AuxStruct155.aux_sym_4439, Category.assoc]
    ext x
    rw [comap_eq_of_scheme_sheaf_lem_100]
    have hmem : x ∈ (↑((auxDef_13524 d B t).comap (d.map t)).support :
          Set ↥(d.obj (t + 1))) ↔
        d.map t x ∈ (↑(auxDef_13524 d B t).support : Set ↥(d.obj t)) :=
      Scheme.IdealSheafData.comap_of_sheaf_lem_21
    rw [hmem, ih, hcomp]
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply]

end AuxNs2948

namespace aux_sym_694

theorem aux_lem_21475 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) :
    Disjoint ((sheafComapDef T j hj).support : Set ↥T.scheme)
      ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme) := by
  have := hV.charZero
  have := hV.smooth
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h_step_2030 := aux_eq_lem_2064 T hV j hj
  have ha : 1 ≤ aux_sym_9990 (schemeSheafDef_33 T j hj) x :=
    (iff_of_sheaf_lem_11 _ _).2 hx2
  have h_step_51704 : 1 ≤ aux_sym_9990 (sheafComapDef T j hj) x :=
    (iff_of_sheaf_lem_11 _ _).2 hx1
  have h3 : aux_sym_9990 T.ideal x
      = (T.mult : ℕ∞) * aux_sym_9990 (schemeSheafDef_33 T j hj) x
        + aux_sym_9990 (sheafComapDef T j hj) x := by
    rw [← h_step_2030, eq_of_scheme_sheaf_lem_206 T.base T.aux_sym_535, eq_of_scheme_sheaf_lem_332 T.base T.aux_sym_535]
  have hm : (T.mult : ℕ∞) ≤ (T.mult : ℕ∞) * aux_sym_9990 (schemeSheafDef_33 T j hj) x := by
    calc (T.mult : ℕ∞) = (T.mult : ℕ∞) * 1 := (mul_one _).symm
      _ ≤ (T.mult : ℕ∞) * aux_sym_9990 (schemeSheafDef_33 T j hj) x := by gcongr
  have h_step_26588 : (T.mult : ℕ∞) + 1 ≤ aux_sym_9990 T.ideal x := by
    rw [h3]
    exact add_le_add hm h_step_51704
  exact aux_le_lem_7373 T.mult (le_trans h_step_26588 (h_step_26621 x))

private theorem aux_eq_lem_13298 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (eq_of_scheme_lem_290 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr)

private theorem eq_of_sheaf_list_lem_35 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.inv = 𝟙 T.scheme :=
  congrArg Iso.inv (eq_of_scheme_lem_290 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr)

private theorem eq_of_sheaf_list_lem_13 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.aux_sym_535 = T.aux_sym_535 := by
  have h1 : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj 0 = 𝟙 T.scheme :=
    (AuxStruct155.aux_eq_lem_45 _).trans (aux_eq_lem_13298 hres hno T j hj I₀ E₀ s hpr)
  rw [h1]
  exact Category.id_comp T.aux_sym_535

private theorem eq_of_sheaf_list_lem_17 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (n : ℕ) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj n ≫
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.inv
      = (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj n := by
  rw [eq_of_sheaf_list_lem_35 hres hno T j hj I₀ E₀ s hpr]
  exact Category.comp_id ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj n)

private theorem aux_eq_lem_4994 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).length = s.length + 1 := by
  have h1 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).length
      = s.length + 1 := by
    rw [AuxStruct155.aux_eq_lem_6169,
      eq_of_sheaf_list_lem_15 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr]
  exact h1

private theorem aux_lem_18030 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (n : ℕ) :
    (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).aux_sym_1013 n =
      (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).map n :=
  AuxNs3839.aux_eq_lem_12104
    ((AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).schemeSheafListDef_44
      T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068) n

private theorem aux_lem_9657 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (n : ℕ) :
    (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).center n =
      (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).center n :=
  AuxNs3839.aux_eq_lem_8556
    ((AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).schemeSheafListDef_44
      T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068) n

private theorem aux_eq_lem_3752 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).aux_sym_1013 0 = 𝟙 T.scheme := by
  rw [aux_lem_18030 hres hno T j hj hb s hpr aux_sym_1068 0, AuxStruct155.aux_eq_lem_16526]
  exact aux_eq_lem_13298 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr

private theorem aux_lem_30350 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (n : ℕ) :
    (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).aux_sym_1013 (n + 1) =
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).map n :=
  (aux_lem_18030 hres hno T j hj hb s hpr aux_sym_1068 (n + 1)).trans
    (AuxStruct155.aux_eq_lem_8395 (schemeSheafDef_33 T j hj) hb
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr) n)

private theorem aux_eq_lem_1318 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).center 0 = schemeSheafDef_33 T j hj :=
  (aux_lem_9657 hres hno T j hj hb s hpr aux_sym_1068 0).trans
    (AuxStruct155.aux_eq_lem_579 (schemeSheafDef_33 T j hj) hb
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr))

private theorem aux_lem_23820 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (n : ℕ) :
    (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).center (n + 1) =
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).center n :=
  (aux_lem_9657 hres hno T j hj hb s hpr aux_sym_1068 (n + 1)).trans
    (AuxStruct155.aux_eq_lem_362 (schemeSheafDef_33 T j hj) hb
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr) n)

private theorem aux_eq_lem_16031 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (AuxStruct155.aux_eq_lem_14726 (schemeSheafDef_33 T j hj) hb
    (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr))

private theorem aux_lem_1974 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (n : ℕ) :
    (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).schemeDef_142 (n + 1) =
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).proj n ≫
        T.aux_sym_535 := by
  have h1 := AuxNs3839.aux_eq_lem_1919
    ((AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).schemeSheafListDef_44
      T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068) (n + 1)
  have h2 := AuxStruct155.eq_of_scheme_sheaf_lem_250 (schemeSheafDef_33 T j hj) hb
    (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr) n
  exact h1.trans (congrArg (fun f => f ≫ T.aux_sym_535) h2)

private theorem scheme_eq_lem_36 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr 0)
      = T.boundary.get ⟨j, hj⟩ := by
  have h2 := scheme_comap_lem_4 hres hno T j hj hb s hpr aux_sym_1068
  rw [aux_eq_lem_16031 hres hno T j hj hb s hpr aux_sym_1068,
    aux_eq_lem_3752 hres hno T j hj hb s hpr aux_sym_1068] at h2
  have h3 : ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)).comap (𝟙 T.scheme)
      = T.boundary.get ⟨j, hj⟩ := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  exact h2.trans h3

private theorem aux_lem_30447 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary)
    (i : ℕ) (hi : i ≤ s.length + 1)
    (h : j < ((auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).boundary i).length) :
    schemeSheafDef_14 ((auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).schemeDef_142 i)
      (((auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).boundary i).get ⟨j, h⟩) := by
  have h_step_756 : (T.aux_sym_217 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) i).AuxNs91 :=
    AuxNs6492.AuxNs91.aux_sym_217 aux_lem_22218 hV
      (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) i
      (by rw [aux_eq_lem_4994 hres hno T j hj hb s hpr aux_sym_1068]; omega)
  have h2 : j < (T.aux_sym_217 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) i).boundary.length := by
    rw [AuxNs6492.aux_eq_lem_3343]
    exact h
  have h3 := aux_lem_27809
    (T.aux_sym_217 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) i) h_step_756 j h2
  rw [AuxNs6492.aux_eq_lem_4739] at h3
  exact h3

private theorem comap_le_lem_3
    (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    ∀ n, n ≤ s.length →
      ∀ h : j < ((auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).boundary (n + 1)).length,
        ((auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).boundary (n + 1)).get ⟨j, h⟩ =
          schemeSheafDef_8
            (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)
            (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)
              ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))) n := by
  intro n
  induction n with
  | zero =>
    intro _ h
    have h_step_18726 : j < ((auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).boundary 0).length :=
      lt_of_lt_of_le hj
        (le_of_scheme_sheaf_lem_65 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) 0 (Nat.zero_le _))
    rw [of_scheme_sheaf_lem_274 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) j 0
        (by rw [aux_eq_lem_4994 hres hno T j hj hb s hpr aux_sym_1068]; omega) h_step_18726 h,
      comap_eq_of_scheme_sheaf_lem_92 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) j hj h_step_18726,
      aux_eq_lem_16031 hres hno T j hj hb s hpr aux_sym_1068,
      aux_eq_lem_3752 hres hno T j hj hb s hpr aux_sym_1068,
      aux_eq_lem_1318 hres hno T j hj hb s hpr aux_sym_1068]
    rfl
  | succ n ih =>
    intro hn h
    have hn1 : j < ((auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (le_of_scheme_sheaf_lem_65 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) (n + 1)
        (by rw [aux_eq_lem_4994 hres hno T j hj hb s hpr aux_sym_1068]; omega))
    rw [of_scheme_sheaf_lem_274 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) j (n + 1)
        (by rw [aux_eq_lem_4994 hres hno T j hj hb s hpr aux_sym_1068]; omega) hn1 h,
      ih (by omega) hn1,
      aux_lem_30350 hres hno T j hj hb s hpr aux_sym_1068 n,
      aux_lem_23820 hres hno T j hj hb s hpr aux_sym_1068 n]
    rfl

private theorem aux_le_lem_8186 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (auxDef_6088 T j hj).AuxNs274) :
    ∀ n, n ≤ s.length → ∀ y : ↥((AuxNs3839.aux_decl_829 s).obj n),
      y ∈ (↑((AuxNs3839.aux_decl_829 s).ideal n).support :
          Set ↥((AuxNs3839.aux_decl_829 s).obj n)) →
      (AuxNs3839.aux_decl_829 s).proj n y ∈
        (↑(auxDef_6088 T j hj).ideal.support : Set ↥(auxDef_6088 T j hj).scheme) := by
  intro n
  induction n with
  | zero =>
    intro _ y hy
    have h1 : (AuxNs3839.aux_decl_829 s).ideal 0
        = (auxDef_6088 T j hj).ideal.comap (AuxNs3839.aux_decl_829 s).isoZero.hom :=
      (AuxNs3839.aux_decl_829 s).aux_sym_3230
    rw [h1] at hy
    have h2 : (AuxNs3839.aux_decl_829 s).isoZero.hom y ∈
        (↑(auxDef_6088 T j hj).ideal.support : Set ↥(auxDef_6088 T j hj).scheme) :=
      Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hy
    have h3 : (AuxNs3839.aux_decl_829 s).proj 0
        = (AuxNs3839.aux_decl_829 s).isoZero.hom :=
      (AuxNs3839.aux_decl_829 s).proj_zero
    rw [h3]
    exact h2
  | succ n ih =>
    intro hn y hy
    have hn' : n < (AuxNs3839.aux_decl_829 s).length := by
      rw [AuxNs3839.aux_eq_lem_11218]
      omega
    have h2 := (AuxNs3839.aux_decl_829 s).fld_2193 n hn'
    have h1 : (1 : ℕ∞) ≤ aux_sym_9990 ((AuxNs3839.aux_decl_829 s).ideal (n + 1)) y :=
      (iff_of_sheaf_lem_11 _ _).2 hy
    have h5 : aux_sym_9990 (schemeSheafComapDef_21 ((AuxNs3839.aux_decl_829 s).map n)
            ((AuxNs3839.aux_decl_829 s).center n) ^ (auxDef_6088 T j hj).mult) y
          + aux_sym_9990 ((AuxNs3839.aux_decl_829 s).ideal (n + 1)) y
        ≤ aux_sym_9990 (schemeSheafComapDef_21 ((AuxNs3839.aux_decl_829 s).map n)
            ((AuxNs3839.aux_decl_829 s).center n) ^ (auxDef_6088 T j hj).mult
            * (AuxNs3839.aux_decl_829 s).ideal (n + 1)) y := by
      apply le_of_sheaf_lem_30
    rw [h2] at h5
    have aux_sym_10106 : (1 : ℕ∞) ≤ aux_sym_9990 (((AuxNs3839.aux_decl_829 s).ideal n).comap
        ((AuxNs3839.aux_decl_829 s).map n)) y :=
      le_trans (le_trans h1 le_add_self) h5
    have h7 : y ∈ (↑(((AuxNs3839.aux_decl_829 s).ideal n).comap
        ((AuxNs3839.aux_decl_829 s).map n)).support :
          Set ↥((AuxNs3839.aux_decl_829 s).obj (n + 1))) :=
      (iff_of_sheaf_lem_11 _ _).1 aux_sym_10106
    have h_step_21241 : (AuxNs3839.aux_decl_829 s).map n y ∈
        (↑((AuxNs3839.aux_decl_829 s).ideal n).support :
          Set ↥((AuxNs3839.aux_decl_829 s).obj n)) :=
      Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp h7
    have h_step_256 := ih (by omega) _ h_step_21241
    have h_step_42554 : (AuxNs3839.aux_decl_829 s).proj (n + 1)
        = (AuxNs3839.aux_decl_829 s).map n ≫ (AuxNs3839.aux_decl_829 s).proj n :=
      (AuxNs3839.aux_decl_829 s).aux_sym_4439 n
    rw [h_step_42554]
    exact h_step_256

private theorem aux_lem_29123
    (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (aux_sym_8976 : (auxDef_6088 T j hj).AuxNs91)
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (hcomp : ∀ t ≤ s.length,
      sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr t ≫
          (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).proj t =
        (AuxNs3839.aux_decl_829 s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
    (n : ℕ) (hn : n < s.length) :
    Disjoint
      (↑((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj)
          (sheafListComapDef_6 T j hj) s hpr).center n).support :
        Set ↥((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).obj n))
      (↑(AuxNs2948.auxDef_13524
          (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)
          (schemeSheafDef_33 T j hj) n).support :
        Set ↥((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj)
          (sheafListComapDef_6 T j hj) s hpr).obj n)) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [of_sheaf_list_lem_47 hres hno T j hj (sheafComapDef T j hj)
    (sheafListComapDef_6 T j hj) s hpr n] at hy1
  obtain ⟨z, hz, rfl⟩ := hy1
  have hn' : n < (AuxNs3839.aux_decl_829 s).length := by
    rw [AuxNs3839.aux_eq_lem_11218]
    exact hn
  have h_step_9555 := (AuxNs3839.aux_decl_829 s).fld_1330 n hn' hz
  rw [iff_of_sheaf_lem_16] at h_step_9555
  have hz2 : (1 : ℕ∞) ≤ aux_sym_9990 ((AuxNs3839.aux_decl_829 s).ideal n) z :=
    le_trans (by exact_mod_cast aux_sym_8976.one_le_mult) h_step_9555
  have hzs : z ∈ (↑((AuxNs3839.aux_decl_829 s).ideal n).support :
      Set ↥((AuxNs3839.aux_decl_829 s).obj n)) :=
    (iff_of_sheaf_lem_11 _ _).1 hz2
  have hw1 := aux_le_lem_8186 T j hj s n (le_of_lt hn) z hzs
  have aux_sym_5848 : (T.boundary.get ⟨j, hj⟩).subschemeι ((AuxNs3839.aux_decl_829 s).proj n z)
      ∈ (↑(sheafComapDef T j hj).support : Set ↥T.scheme) :=
    Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hw1
  have hsupp := AuxNs2948.of_scheme_sheaf_lem_209
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)
      (schemeSheafDef_33 T j hj) n
  rw [eq_of_sheaf_list_lem_17 hres hno T j hj (sheafComapDef T j hj)
    (sheafListComapDef_6 T j hj) s hpr n] at hsupp
  rw [hsupp] at hy2
  have hz' : z ∈ ⇑(sheafListDef_3 hres hno T j hj (sheafComapDef T j hj)
        (sheafListComapDef_6 T j hj) s hpr n ≫
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).proj n) ⁻¹'
      (↑(schemeSheafDef_33 T j hj).support : Set ↥T.scheme) := hy2
  rw [hcomp n (le_of_lt hn)] at hz'
  exact (Set.disjoint_left.1
    (aux_lem_21475 T hV h_step_26621 j hj)) aux_sym_5848 hz'

theorem scheme_le_lem_3 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (h_step_30741 : schemeSheafComapDef_17.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (aux_sym_8976 : (auxDef_6088 T j hj).AuxNs91)
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary)
    (hcomp : ∀ t ≤ s.length,
      sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr t ≫
          (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).proj t =
        (AuxNs3839.aux_decl_829 s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :
    ∀ t ≤ s.length,
      schemeSheafDef_14 ((auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).schemeDef_142 (t + 1))
        (AlgebraicGeometry.Scheme.Hom.ker
          (sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr t)) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have hL : s.length ≤ (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj)
      (sheafListComapDef_6 T j hj) s hpr).length :=
    le_of_eq (eq_of_sheaf_list_lem_15 hres hno T j hj (sheafComapDef T j hj)
      (sheafListComapDef_6 T j hj) s hpr).symm
  have h_step_16721 : ∀ t, t ≤ s.length → IsLocallyNoetherian
      ((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).obj t) := by
    intro t h_step_36891
    have : AlgebraicGeometry.IsNoetherian
        ((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).obj t) :=
      of_scheme_lem_423 (T.boundary.get ⟨j, hj⟩).subschemeι
        (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr t
        (le_of_le_of_eq h_step_36891 (AuxNs3839.aux_eq_lem_11218 s).symm)
    infer_instance
  have aux_sym_4595 : ∀ t, t ≤ s.length → AlgebraicGeometry.Smooth
      ((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).proj t ≫
        T.aux_sym_535) := by
    intro t h_step_36891
    have h1 := AuxNs4161.aux_lem_15163 aux_lem_22218 hV
      (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) (t + 1)
      (by rw [aux_eq_lem_4994 hres hno T j hj hb s hpr aux_sym_1068]; omega)
    rw [aux_lem_1974 hres hno T j hj hb s hpr aux_sym_1068 t] at h1
    exact h1
  intro t ht
  rw [aux_lem_1974 hres hno T j hj hb s hpr aux_sym_1068 t]
  refine AuxNs2948.le_of_scheme_sheaf_lem_86 T.aux_sym_535
    (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)
    s.length hL h_step_16721 aux_sym_4595
    (fun n => AlgebraicGeometry.Scheme.Hom.ker
      (sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr n))
    (schemeSheafDef_8
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)
      (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)
        ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))))
    (schemeSheafDef_33 T j hj) ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · rw [scheme_eq_lem_36 hres hno T j hj hb s hpr aux_sym_1068]
    exact (SchemeSheafNs29.comap_lem_38 T hV j hj).symm
  · exact SchemeSheafNs29.comap_lem_7 T hV j hj
  · intro n hn
    exact of_scheme_lem_81 (T.boundary.get ⟨j, hj⟩).subschemeι
      (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr n
      (by rw [AuxNs3839.aux_eq_lem_11218]; exact hn)
  · intro n _
    exact of_scheme_sheaf_lem_158 _ _ n
  · rw [eq_of_sheaf_list_lem_13 hres hno T j hj (sheafComapDef T j hj)
      (sheafListComapDef_6 T j hj) s hpr]
    exact SchemeSheafNs29.aux_lem_17320 T hV j hj
  · intro n hn
    have hlt : j < ((auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (le_of_scheme_sheaf_lem_65 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) (n + 1)
        (by rw [aux_eq_lem_4994 hres hno T j hj hb s hpr aux_sym_1068]; omega))
    have h1 := aux_lem_30447 hres hno T hV j hj hb s hpr aux_sym_1068 (n + 1)
      (by omega) hlt
    rw [comap_le_lem_3 hres hno T j hj hb s hpr aux_sym_1068 n hn hlt,
      aux_lem_1974 hres hno T j hj hb s hpr aux_sym_1068 n] at h1
    exact h1
  · intro n hn
    exact aux_lem_29123 hres hno T hV h_step_26621 j hj
      aux_sym_8976 s hpr hcomp n hn

end aux_sym_694

end AuxNs6572

end

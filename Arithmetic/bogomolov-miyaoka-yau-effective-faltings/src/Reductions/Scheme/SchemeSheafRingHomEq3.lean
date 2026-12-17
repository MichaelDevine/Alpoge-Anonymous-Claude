import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafComap14
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafSubmodule5
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafRingHom10
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafList55
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

private theorem comap_eq_of_scheme_sheaf_lem_166 {W : Scheme.{u}} (l : List W.IdealSheafData) :
    List.map (fun D : W.IdealSheafData => D.comap (𝟙 W)) l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

private theorem list_eq_lem_40 {α : Type*} (A : List α) (e : α) (j n : ℕ)
    (hj : j < A.length) (hn : n = A.length - 1) :
    List.take n ((A ++ [e]).eraseIdx j) = A.eraseIdx j := by
  subst hn
  have hlen : (A.eraseIdx j).length = A.length - 1 := by
    rw [List.length_eraseIdx, if_pos hj]
  rw [List.eraseIdx_append_of_lt_length hj, ← hlen, List.take_left]

private theorem list_eq_lem_25 {α : Type*} (A : List α) (j n : ℕ) (hj : j < A.length)
    (hn : n = A.length - 1) : List.take n (A.eraseIdx j) = A.eraseIdx j := by
  subst hn
  refine List.take_of_length_le ?_
  rw [List.length_eraseIdx, if_pos hj]

private theorem sheaf_eq_of_scheme_lem_6 {Y : Scheme.{u}} (m : ℕ) :
    (⊤ : Y.IdealSheafData) ^ m = ⊤ := by
  rw [← Scheme.IdealSheafData.one_eq_top, one_pow]

private theorem comap_eq_of_scheme_sheaf_lem_182 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A F : X.IdealSheafData) (F' : Y.IdealSheafData) (m : ℕ) (hF' : F' = F.comap g)
    (h_step_47782 : AuxNs5008 F') (hex : ∃ B : X.IdealSheafData, F ^ m * B = A) :
    aux_decl_96 (A.comap g) F' m = (aux_decl_96 A F m).comap g := by
  have h_step_7145 : F ^ m * aux_decl_96 A F m = A := eq_of_scheme_sheaf_lem_369 A F m hex
  have aux_sym_10764 : F' ^ m * (aux_decl_96 A F m).comap g = A.comap g := by
    rw [hF', ← Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, ← Scheme.IdealSheafData.aux_sym_10190, h_step_7145]
  have h_step_38087 : F' ^ m * aux_decl_96 (A.comap g) F' m = A.comap g :=
    eq_of_scheme_sheaf_lem_369 (A.comap g) F' m ⟨_, aux_sym_10764⟩
  exact (h_step_47782.pow m).aux_eq_lem_5972 (h_step_38087.trans aux_sym_10764.symm)

private theorem list_comap_of_scheme_lem_11 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hX : AlgebraicGeometry.IsNoetherian X) (hY : AlgebraicGeometry.IsNoetherian Y)
    (aux_sym_10493 : AlgebraicGeometry.Flat g)
    (Z : X.IdealSheafData) (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (Z' : Y.IdealSheafData) (hZ' : Z' = Z.comap g)
    (B : List X.IdealSheafData) (E : List Y.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (List.map (fun D => D.comap g) B) E)
    (j : ℕ) (hj : j < B.length) (h_step_34832 : j < E.length)
    (h_step_54454 : List.take (j + 1) E = List.take (j + 1) (List.map (fun D => D.comap g) B)) :
    AuxNs6492.AuxNs1775
      (List.take (E.length - 1)
        ((List.map (schemeSheafDef_9 (𝟙 Y) Z') (List.map (fun D => D.comap (𝟙 Y)) E)
          ++ [schemeSheafComapDef_21 (𝟙 Y) Z']).eraseIdx j))
      (List.map (fun D => D.comap g)
        (List.take (B.length - 1)
          ((List.map (schemeSheafDef_9 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
            ++ [schemeSheafComapDef_21 (𝟙 X) Z]).eraseIdx j))) := by
  have := hX
  have := hY
  have := aux_sym_10493
  subst hZ'
  have hst : ∀ D : X.IdealSheafData,
      (schemeSheafDef_9 (𝟙 X) Z D).comap g
        = schemeSheafDef_9 (𝟙 Y) (Z.comap g) (D.comap g) := fun D =>
    comap_eq_of_scheme_sheaf_lem_159 (𝟙 X) g (𝟙 Y) g
      (CategoryTheory.IsPullback.id_vert g) Z D aux_sym_5944
  have hcomp : List.map ((fun D : X.IdealSheafData => D.comap g)
        ∘ schemeSheafDef_9 (𝟙 X) Z) B
      = List.map (schemeSheafDef_9 (𝟙 Y) (Z.comap g))
          (List.map (fun D : X.IdealSheafData => D.comap g) B) := by
    rw [List.map_map]
    exact List.map_congr_left (fun D _ => hst D)
  rw [comap_eq_of_scheme_sheaf_lem_166, comap_eq_of_scheme_sheaf_lem_166,
    list_eq_lem_40 (List.map (schemeSheafDef_9 (𝟙 Y) (Z.comap g)) E)
      (schemeSheafComapDef_21 (𝟙 Y) (Z.comap g)) j (E.length - 1) (by simpa using h_step_34832) (by simp),
    list_eq_lem_40 (List.map (schemeSheafDef_9 (𝟙 X) Z) B)
      (schemeSheafComapDef_21 (𝟙 X) Z) j (B.length - 1) (by simpa using hj) (by simp),
    ← List.eraseIdx_map, List.map_map, hcomp]
  refine ((AuxNs6492.AuxNs1775.map (schemeSheafDef_9 (𝟙 Y) (Z.comap g))
    (sheaf_eq_of_scheme_lem_14 (𝟙 Y) (Z.comap g)) h_step_31046).of_scheme_sheaf_lem_2 j ?_).symm
  rw [← List.map_take, ← List.map_take, ← List.map_take, h_step_54454, List.map_take]

theorem scheme_sheaf_lt_lem_4
    (h_step_23765 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * schemeSheafDef_33 T j hj ^ T.mult = T.ideal)
    (aux_sym_3522 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
        ∀ (E' : List Y.IdealSheafData),
          AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_step_34832 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary →
            ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
            T.auxDef_7325 →
            schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 = (schemeSheafDef_33 T j hj).comap h →
              sheafComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 =
                (sheafComapDef T j hj).comap h := by
  intro T hV Y q h aux_sym_4595 hq E' h_step_31046 j hj h_step_34832 h_step_54454 hV' hO hpre
  have h_step_14987 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞) :=
    (AuxNs6492.aux_iff_lem_225 T).1 hO
  have hex : ∃ B : T.scheme.IdealSheafData, schemeSheafDef_33 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := h_step_23765 T hV h_step_14987 j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_step_47782 : AuxNs5008 (schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832) := by
    have hb := aux_sym_3522 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' j h_step_34832
    have hc := of_scheme_sheaf_lem_269 hb
    rwa [comap_eq_of_scheme_sheaf_lem_77, Scheme.IdealSheafData.comap_id] at hc
  have key := comap_eq_of_scheme_sheaf_lem_182 h T.ideal (schemeSheafDef_33 T j hj)
      (schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832) T.mult hpre h_step_47782 hex
  simp only [sheafComapDef, comap_eq_of_scheme_sheaf_lem_77, Scheme.IdealSheafData.comap_id]
  exact key

theorem scheme_sheaf_lt_lem_3
    (h_step_9193 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * schemeSheafDef_33 T j hj ^ T.mult = T.ideal)
    (aux_sym_3522 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
        ∀ (E' : List Y.IdealSheafData),
          AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_step_34832 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary →
            ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
            T.auxDef_7325 →
            schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 = (schemeSheafDef_33 T j hj).comap h →
              AuxNs6492.AuxNs1775
                (List.take (E'.length - 1)
                  ((sheafListComapDef_6 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).eraseIdx j))
                (List.map (fun D => D.comap h)
                  (List.take (T.boundary.length - 1) ((sheafListComapDef_6 T j hj).eraseIdx j))) := by
  intro T hV Y q h aux_sym_4595 hq E' h_step_31046 j hj h_step_34832 h_step_54454 hV' hO hpre
  have hsmooth : AlgebraicGeometry.Smooth h := aux_sym_4595
  have h_step_19076 : (T.aux_sym_1880 Y q h).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary :=
    AuxNs6492.comap_eq_of_scheme_lem_41 T Y q h
  rw [h_step_19076] at h_step_31046 h_step_54454
  exact list_comap_of_scheme_lem_11 h hV.aux_lem_606 hV'.aux_lem_606 inferInstance
    (schemeSheafDef_33 T j hj) (aux_sym_3522 T hV j hj)
    (schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832) hpre
    T.boundary E' h_step_31046 j hj h_step_34832 h_step_54454

theorem comap_eq_of_scheme_sheaf_lem_96
    (h_step_23765 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * schemeSheafDef_33 T j hj ^ T.mult = T.ideal)
    (h_step_51846 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (hO : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (schemeSheafDef_33 T j hj).comap h = ⊤) :
    (sheafComapDef T j hj).comap h = (sheafComapDef_5 T).comap h := by
  have hex : ∃ B : T.scheme.IdealSheafData, schemeSheafDef_33 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := h_step_23765 T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_step_7145 : schemeSheafDef_33 T j hj ^ T.mult * aux_decl_96 T.ideal (schemeSheafDef_33 T j hj) T.mult = T.ideal :=
    eq_of_scheme_sheaf_lem_369 T.ideal (schemeSheafDef_33 T j hj) T.mult hex
  have aux_sym_10764 := congrArg (fun I : T.scheme.IdealSheafData => I.comap h) h_step_7145
  simp only [Scheme.IdealSheafData.aux_sym_10190, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, htop,
    sheaf_eq_of_scheme_lem_6, Scheme.IdealSheafData.top_mul] at aux_sym_10764
  simp only [sheafComapDef, sheafComapDef_5, comap_eq_of_scheme_sheaf_lem_77,
    Scheme.IdealSheafData.comap_id]
  exact aux_sym_10764

theorem list_comap_of_scheme_lem_2
    (h_step_9193 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * schemeSheafDef_33 T j hj ^ T.mult = T.ideal)
    (h_step_51846 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (schemeSheafDef_33 T j hj).comap h = ⊤) :
    AuxNs6492.AuxNs1775
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((sheafListComapDef_6 T j hj).eraseIdx j)))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((sheafListComapDef_2 T).eraseIdx j))) := by
  have h_step_2081 : AlgebraicGeometry.IsNoetherian T.scheme := hV.aux_lem_606
  have h_step_2092 : ∀ D : T.scheme.IdealSheafData,
      (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj) D).comap h = D.comap h := by
    intro D
    have hg : ((schemeSheafDef_33 T j hj).comap (𝟙 T.scheme)).comap h = ⊤ := by
      rw [Scheme.IdealSheafData.comap_id]; exact htop
    have h2 := comap_eq_of_scheme_sheaf_lem_157 (𝟙 T.scheme) (schemeSheafDef_33 T j hj) D h hg
    rw [h2, Scheme.IdealSheafData.comap_id]
  have h_step_12408 : sheafListComapDef_6 T j hj
      = List.map (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary)
        ++ [schemeSheafComapDef_21 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)] := rfl
  have hR : sheafListComapDef_6 T j hj
      = List.map (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) T.boundary
        ++ [schemeSheafComapDef_21 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)] := by
    rw [h_step_12408, comap_eq_of_scheme_sheaf_lem_166]
  have key : List.map (fun D : T.scheme.IdealSheafData => D.comap h)
        ((List.map (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) T.boundary).eraseIdx j)
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) := by
    rw [← List.eraseIdx_map, ← List.eraseIdx_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun D _ => h_step_2092 D)
  rw [hR, aux_eq_lem_6321 T,
    list_eq_lem_40
      (List.map (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) T.boundary)
      (schemeSheafComapDef_21 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) j (T.boundary.length - 1)
      (by simpa using hj) (by simp),
    list_eq_lem_25 T.boundary j (T.boundary.length - 1) hj rfl, key]
  exact AuxNs982.of_sheaf_list_lem_57 _

theorem comap_of_sheaf_ring_hom_lem_2
    (h_step_23765 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * schemeSheafDef_33 T j hj ^ T.mult = T.ideal)
    (aux_sym_3522 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (hO : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (h_step_31873 : AuxNs6492.AuxNs1775 E' (T.aux_sym_125 K f).boundary)
    (h_step_34832 : j < E'.length)
    (h_step_45531 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary)
    (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
    (hpre : schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 =
      (schemeSheafDef_33 T j hj).comap (ringHomDef_27 T K f)) :
    sheafComapDef ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 =
      (sheafComapDef T j hj).comap (ringHomDef_27 T K f) := by
  have hex : ∃ B : T.scheme.IdealSheafData, schemeSheafDef_33 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := h_step_23765 T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_step_47782 : AuxNs5008 (schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832) := by
    have hb := aux_sym_3522 ((T.aux_sym_125 K f).aux_sym_5079 E') hV' j h_step_34832
    have hc := of_scheme_sheaf_lem_269 hb
    rwa [comap_eq_of_scheme_sheaf_lem_77, Scheme.IdealSheafData.comap_id] at hc
  have key := comap_eq_of_scheme_sheaf_lem_182 (ringHomDef_27 T K f) T.ideal
      (schemeSheafDef_33 T j hj)
      (schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832) T.mult hpre h_step_47782 hex
  simp only [sheafComapDef, comap_eq_of_scheme_sheaf_lem_77, Scheme.IdealSheafData.comap_id]
  exact key

theorem list_comap_of_sheaf_lem
    (h_step_9193 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * schemeSheafDef_33 T j hj ^ T.mult = T.ideal)
    (aux_sym_3522 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (h_step_6639 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 E' (T.aux_sym_125 K f).boundary)
    (h_step_34832 : j < E'.length)
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary)
    (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
    (hpre : schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 =
      (schemeSheafDef_33 T j hj).comap (ringHomDef_27 T K f)) :
    AuxNs6492.AuxNs1775
      (List.take (E'.length - 1)
        ((sheafListComapDef_6 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832).eraseIdx j))
      (List.map (fun D => D.comap (ringHomDef_27 T K f))
        (List.take (T.boundary.length - 1) ((sheafListComapDef_6 T j hj).eraseIdx j))) := by
  have h_step_19076 : (T.aux_sym_125 K f).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap (ringHomDef_27 T K f))
          T.boundary := AuxNs6492.comap_of_ring_hom_lem_6 T K f
  rw [h_step_19076] at h_step_31046 h_step_54454
  exact list_comap_of_scheme_lem_11 (ringHomDef_27 T K f) hV.aux_lem_606
    hV'.aux_lem_606 inferInstance
    (schemeSheafDef_33 T j hj) (aux_sym_3522 T hV j hj)
    (schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832) hpre
    T.boundary E' h_step_31046.symm j hj h_step_34832 h_step_54454

end aux_sym_694

end AuxNs6572

end

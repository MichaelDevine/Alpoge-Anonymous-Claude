import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafListDefs3
import Reductions.Scheme.SchemeSheafList18
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

def schemeSheafListDef_34 (n : ℕ) (L : AuxNs588.{u}) : Prop :=
  ∀ (T : AuxNs6492.{u}), T.AuxNs91 → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      ∀ (E' : List Y.IdealSheafData),
        AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim < n →
        AuxNs3978 h (L ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71
          (L T).toAuxStruct71

theorem aux_lem_13884 (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O) : schemeSheafListDef_34 n L := by
  intro T hV hdim Y q h aux_sym_4595 hq E' h_step_31046 hV' h_step_302
  have := aux_sym_4595
  exact hL.fld_2714 T hV hdim Y q h hq E' h_step_31046 hV' h_step_302

theorem of_scheme_lem_282 (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : AuxStruct71 X')
    (B : AuxStruct71 X) (hB' : B'.length = 0) (hB : B.length = 0) : AuxNs3978 φ B' B := by
  unfold AuxNs3978
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.aux_sym_535 0))).symm
    | succ k => exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi
    rw [hB'] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i k hk hik
    rw [hB'] at hk
    exact absurd hik (by omega)
  · exact hB.symm
  · intro i hi
    rw [hB] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · rintro (_ | k) hi
    · show (B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.aux_sym_535 0))).symm).hom ≫
          Limits.pullback.fst φ (B.aux_sym_535 0) = B'.aux_sym_535 0
      simp [AuxStruct71.aux_eq_lem_621]
    · exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi _
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)

private theorem le_of_scheme_lem_78 {X : Scheme.{u}} (s : AuxStruct71 X) :
    ∀ (j i : ℕ) (h : i ≤ j), (AuxStruct155.auxDef_8343 s).auxDef_203.aux_decl_44 h = s.aux_decl_44 h := by
  intro j
  induction j with
  | zero =>
    intro i h
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    exact (AuxStruct71.aux_eq_lem_12019 _ h).trans (AuxStruct71.aux_eq_lem_12019 s h).symm
  | succ k ih =>
    intro i h
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · subst heq
      exact (AuxStruct71.aux_eq_lem_12019 _ h).trans (AuxStruct71.aux_eq_lem_12019 s h).symm
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      have hb : (AuxStruct155.auxDef_8343 s).auxDef_203.aux_decl_44 (Nat.le_succ k) = s.aux_decl_44 (Nat.le_succ k) := by
        have e1 : (AuxStruct155.auxDef_8343 s).auxDef_203.aux_sym_1013 k = s.aux_sym_1013 k :=
          (AuxStruct155.aux_eq_lem_15066 (AuxStruct155.auxDef_8343 s) k).trans (AuxStruct155.aux_eq_lem_8336 s k)
        exact ((AuxStruct71.aux_eq_lem_9810 _ k).symm.trans e1).trans
          (AuxStruct71.aux_eq_lem_9810 s k)
      have aux_sym_10280 : (AuxStruct155.auxDef_8343 s).auxDef_203.aux_decl_44 h
          = (AuxStruct155.auxDef_8343 s).auxDef_203.aux_decl_44 (Nat.le_succ k) ≫
            (AuxStruct155.auxDef_8343 s).auxDef_203.aux_decl_44 hik :=
        (AuxStruct71.aux_eq_lem_9867 _ hik (Nat.le_succ k)).symm
      have E2 : s.aux_decl_44 h = s.aux_decl_44 (Nat.le_succ k) ≫ s.aux_decl_44 hik :=
        (AuxStruct71.aux_eq_lem_9867 s hik (Nat.le_succ k)).symm
      have c1 := congrArg (fun g => g ≫ (AuxStruct155.auxDef_8343 s).auxDef_203.aux_decl_44 hik) hb
      have c2 := congrArg (fun g => s.aux_decl_44 (Nat.le_succ k) ≫ g) (ih i hik)
      exact aux_sym_10280.trans ((c1.trans c2).trans E2.symm)

private theorem eq_of_scheme_lem_89 {X : Scheme.{u}} (s : AuxStruct71 X) {i j : ℕ} (h : i ≤ j) :
    (AuxStruct155.auxDef_8343 s).auxDef_203.aux_decl_44 h = s.aux_decl_44 h :=
  le_of_scheme_lem_78 s j i h

private theorem eq_of_scheme_lem_238 {X : Scheme.{u}} (s : AuxStruct71 X) :
    (AuxStruct155.auxDef_8343 s).auxDef_203.aux_sym_8097 = s.aux_sym_8097 := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  have hf : (homOfLE (leOfHom f.unop)).op = f :=
    congrArg (fun g => Quiver.Hom.op g) (homOfLE_leOfHom f.unop)
  have h1 : (AuxStruct155.auxDef_8343 s).auxDef_203.aux_sym_8097.map f
      = (AuxStruct155.auxDef_8343 s).auxDef_203.aux_decl_44 (leOfHom f.unop) := by
    rw [AuxStruct71.aux_eq_lem_11837, hf]
  have h2 : s.aux_sym_8097.map f = s.aux_decl_44 (leOfHom f.unop) := by
    rw [AuxStruct71.aux_eq_lem_11837, hf]
  have key : (AuxStruct155.auxDef_8343 s).auxDef_203.aux_sym_8097.map f = s.aux_sym_8097.map f :=
    h1.trans ((eq_of_scheme_lem_89 s (leOfHom f.unop)).trans h2.symm)
  have aux_sym_8526 : s.aux_sym_8097.map f
      = 𝟙 (s.aux_sym_8097.obj a) ≫ s.aux_sym_8097.map f ≫ 𝟙 (s.aux_sym_8097.obj b) := by
    simp
  exact key.trans aux_sym_8526

private theorem eq_of_scheme_lem_343 {X : Scheme.{u}} (s t : AuxStruct71 X)
    (ht : s.aux_sym_8097 = t.aux_sym_8097) (hl : s.length = t.length)
    (hiso : HEq s.isoZero t.isoZero) (hc : HEq s.center t.center) : s = t := by
  obtain ⟨l₁, F, i₁, c₁, b₁⟩ := s
  obtain ⟨l₂, G, i₂, c₂, b₂⟩ := t
  have hl' : l₁ = l₂ := hl
  have ht' : F = G := ht
  subst hl'
  subst ht'
  have h_step_42482 : HEq i₁ i₂ := hiso
  have hc' : HEq c₁ c₂ := hc
  obtain rfl := eq_of_heq h_step_42482
  obtain rfl := eq_of_heq hc'
  rfl

private theorem eq_of_scheme_lem_439 {X : Scheme.{u}} (s : AuxStruct71 X) :
    (AuxStruct155.auxDef_8343 s).auxDef_203 = s :=
  eq_of_scheme_lem_343 _ _ (eq_of_scheme_lem_238 s) rfl (HEq.refl _) (HEq.refl _)

theorem aux_lem_30459 (A B : AuxNs6492.{u})
    (φ : A.scheme ⟶ B.scheme) (aux_sym_10768 : A.AuxNs274) (aux_sym_1795 : B.AuxNs274)
    (hs : AuxNs3978 φ aux_sym_10768.toAuxStruct71 aux_sym_1795.toAuxStruct71) :
    AuxNs3978 φ (AuxNs3839.aux_decl_829 aux_sym_10768).toAuxStruct155.auxDef_203
      (AuxNs3839.aux_decl_829 aux_sym_1795).toAuxStruct155.auxDef_203 := by
  have hA : (AuxNs3839.aux_decl_829 aux_sym_10768).toAuxStruct155.auxDef_203 = aux_sym_10768.toAuxStruct71 :=
    eq_of_scheme_lem_439 _
  have hB : (AuxNs3839.aux_decl_829 aux_sym_1795).toAuxStruct155.auxDef_203 = aux_sym_1795.toAuxStruct71 :=
    eq_of_scheme_lem_439 _
  rw [hA, hB]
  exact hs

private theorem eq_of_scheme_sheaf_lem_17 {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ} {E : List X.IdealSheafData}
    {I₁ I₂ : X.IdealSheafData} (hI : I₁ = I₂) :
    (@AuxNs6492.mk k inst X p I₁ m E) = (@AuxNs6492.mk k inst X p I₂ m E) := by
  rw [hI]

private theorem of_scheme_lem_519 (L : AuxNs588.{u})
    {X : Scheme.{u}} (B : AuxStruct71 X) (S S' : AuxNs6492.{u}) (hS : S = S')
    (φ : S.scheme ⟶ X) (φ' : S'.scheme ⟶ X) (hφ : HEq φ φ')
    (hpb : AuxNs3978 φ (L S).toAuxStruct71 B) :
    AuxNs3978 φ' (L S').toAuxStruct71 B := by
  subst hS
  have hee : φ = φ' := eq_of_heq hφ
  subst hee
  exact hpb

private theorem of_scheme_sheaf_lem_166 (n : ℕ) (L : AuxNs588.{u})
    (hL : schemeSheafListDef_34 n L) (hbc : aux_sym_694.SchemeSheafListStruct4.{u})
    (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (aux_sym_4595 : AlgebraicGeometry.Smooth h) (hq : h ≫ T.aux_sym_535 = q)
    (E' : List Y.IdealSheafData) (h_step_34832 : j < E'.length)
    (hD : E'.get ⟨j, h_step_34832⟩ = (T.boundary.get ⟨j, hj⟩).comap h)
    (I₀' : Y.IdealSheafData) (h_step_21666 : List Y.IdealSheafData)
    (hI : I₀' = I₀.comap h)
    (h_step_12015 : AuxNs6492.AuxNs1775
      (List.take (E'.length - 1) (h_step_21666.eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (h_step_20369 : (aux_sym_694.sheafListComapDef T j hj I₀ E₀).AuxNs91)
    (h_step_17771 : (aux_sym_694.sheafListComapDef T j hj I₀ E₀).dim < n)
    (h_step_12061 : (aux_sym_694.sheafListComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832
      I₀' h_step_21666).AuxNs91)
    (h_step_54352 : (aux_sym_694.sheafListComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832
      I₀' h_step_21666).dim < n) :
    AuxNs3978 (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD)
      (L (aux_sym_694.sheafListComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832
        I₀' h_step_21666)).toAuxStruct71
      (L (aux_sym_694.sheafListComapDef T j hj I₀ E₀)).toAuxStruct71 := by
  have := aux_sym_4595
  have h_step_18671 : AlgebraicGeometry.Smooth
      (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD) :=
    hbc.aux_sym_10204 T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_step_34832⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_step_34832⟩).subschemeι h
      (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD)
      ((hbc.aux_sym_9626 T.scheme Y h (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, h_step_34832⟩) hD).flip) aux_sym_4595
  have hic : (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι = (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ h :=
    aux_sym_694.eq_of_scheme_sheaf_lem_304 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) hD
  have a1 : (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD) ≫
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535)
      = ((aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD) ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.aux_sym_535 :=
    (Category.assoc _ _ _).symm
  have a2 : ((aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.aux_sym_535
      = ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ h) ≫ T.aux_sym_535 :=
    congrArg (fun g => g ≫ T.aux_sym_535) hic
  have a3 : ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ h) ≫ T.aux_sym_535
      = (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (h ≫ T.aux_sym_535) := Category.assoc _ _ _
  have aux_sym_6438 : (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (h ≫ T.aux_sym_535)
      = (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q :=
    congrArg (fun g => (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ g) hq
  have hq₀ : (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD) ≫
      (aux_sym_694.sheafListComapDef T j hj I₀ E₀).aux_sym_535
      = (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q :=
    a1.trans (a2.trans (a3.trans aux_sym_6438))
  have h_step_7204 : ((aux_sym_694.sheafListComapDef T j hj I₀ E₀).ideal).comap
      (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD)
      = I₀'.comap (E'.get ⟨j, h_step_34832⟩).subschemeι := by
    rw [hI]
    exact aux_sym_694.comap_eq_of_scheme_sheaf_lem_167 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) hD I₀
  have heq : (((aux_sym_694.sheafListComapDef T j hj I₀ E₀).aux_sym_1880
        (E'.get ⟨j, h_step_34832⟩).subscheme ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
        (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD)).aux_sym_5079
        (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_21666.eraseIdx j))))
      = aux_sym_694.sheafListComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 I₀' h_step_21666 :=
    eq_of_scheme_sheaf_lem_17 h_step_7204
  have h_step_17215 : AuxNs6492.AuxNs1775
      (((aux_sym_694.sheafListComapDef T j hj I₀ E₀).aux_sym_1880
        (E'.get ⟨j, h_step_34832⟩).subscheme ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
        (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD)).boundary)
      (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
        (List.take (E'.length - 1) (h_step_21666.eraseIdx j))) :=
    (aux_sym_694.comap_of_scheme_sheaf_lem_87 h (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, h_step_34832⟩) hD (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (h_step_21666.eraseIdx j)) h_step_12015).symm
  have h_step_47763 : ((((aux_sym_694.sheafListComapDef T j hj I₀ E₀).aux_sym_1880
        (E'.get ⟨j, h_step_34832⟩).subscheme ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
        (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD)).aux_sym_5079
        (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_21666.eraseIdx j))))).AuxNs91 := by
    rw [heq]; exact h_step_12061
  have hd₀ : ((((aux_sym_694.sheafListComapDef T j hj I₀ E₀).aux_sym_1880
        (E'.get ⟨j, h_step_34832⟩).subscheme ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
        (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD)).aux_sym_5079
        (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_21666.eraseIdx j))))).dim < n := by
    rw [heq]; exact h_step_54352
  have h_step_7688 := hL (aux_sym_694.sheafListComapDef T j hj I₀ E₀) h_step_20369 h_step_17771
    (E'.get ⟨j, h_step_34832⟩).subscheme ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
    (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD) hq₀
    (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
      (List.take (E'.length - 1) (h_step_21666.eraseIdx j))) h_step_17215 h_step_47763 hd₀
  exact of_scheme_lem_519 L
    (L (aux_sym_694.sheafListComapDef T j hj I₀ E₀)).toAuxStruct71 _ _ heq _ _
    (HEq.refl (aux_sym_694.schemeSheafListDef_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_step_34832⟩) hD)) h_step_7688

theorem aux_lem_30990
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : aux_sym_694.SchemeSheafListStruct4.{u})
    (hdt : aux_sym_694.SchemeListComapStruct.{u})
    (n : ℕ) (L : AuxNs588.{u}) (j : ℕ) (hL : schemeSheafListDef_34 n L) :
    aux_sym_694.SchemeSheafListStruct5 n L j := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hV hdim hO h_step_35767 hj hcs Y q h aux_sym_4595 hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs' aux_sym_5944 hZc
      hZ'
    have := aux_sym_4595
    have hIc : aux_sym_694.sheafComapDef_5 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')
        = (aux_sym_694.sheafComapDef T j hj).comap h := by
      rw [aux_sym_694.comap_eq_of_scheme_sheaf_lem_101 T Y q h E']
      exact (hdt.comap_eq_of_scheme_sheaf_lem_96 T hV hO j hj Y h hZc).symm
    have h_step_7328 : AuxNs6492.AuxNs1775
        (List.take (E'.length - 1)
          ((aux_sym_694.sheafListComapDef_2 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).eraseIdx j))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1)
            ((aux_sym_694.sheafListComapDef_6 T j hj).eraseIdx j))) :=
      (aux_sym_694.list_comap_of_scheme_lem_17 T j hj Y q h E' h_step_31046 h_step_54454 h_step_34832).trans
        (hdt.list_comap_of_scheme_lem_2 T hV j hj Y h hZc).symm
    exact of_scheme_sheaf_lem_166 n L hL hbc T j hj (aux_sym_694.sheafComapDef T j hj)
      (aux_sym_694.sheafListComapDef_6 T j hj) Y q h aux_sym_4595 hq E' h_step_34832
      (aux_sym_694.comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454)
      (aux_sym_694.sheafComapDef_5 ((T.aux_sym_1880 Y q h).aux_sym_5079 E'))
      (aux_sym_694.sheafListComapDef_2 ((T.aux_sym_1880 Y q h).aux_sym_5079 E'))
      hIc h_step_7328
      (h_step_46701.fld_1679 T hV hO h_step_35767 j hj aux_sym_5944)
      (lt_of_lt_of_le (h_step_46701.aux_sym_2603 T hV hcs j hj
        (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)) hdim)
      (h_step_46701.fld_2452 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' h_step_27837 h_step_33038 j h_step_34832 hZ')
      (lt_of_lt_of_le (h_step_46701.aux_sym_2603 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')
        hV' hcs' j h_step_34832
        (aux_sym_694.sheafComapDef_5 ((T.aux_sym_1880 Y q h).aux_sym_5079 E'))
        (aux_sym_694.sheafListComapDef_2 ((T.aux_sym_1880 Y q h).aux_sym_5079 E'))) h_step_302)
  · intro T hV hdim hO h_step_35767 hj hcs Y q h aux_sym_4595 hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs' aux_sym_5944 hZ'
    have := aux_sym_4595
    exact of_scheme_sheaf_lem_166 n L hL hbc T j hj (aux_sym_694.sheafComapDef_5 T)
      (aux_sym_694.sheafListComapDef_2 T) Y q h aux_sym_4595 hq E' h_step_34832
      (aux_sym_694.comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454)
      (aux_sym_694.sheafComapDef_5 ((T.aux_sym_1880 Y q h).aux_sym_5079 E'))
      (aux_sym_694.sheafListComapDef_2 ((T.aux_sym_1880 Y q h).aux_sym_5079 E'))
      (aux_sym_694.comap_eq_of_scheme_sheaf_lem_101 T Y q h E')
      (aux_sym_694.list_comap_of_scheme_lem_17 T j hj Y q h E' h_step_31046 h_step_54454 h_step_34832)
      (h_step_46701.fld_2452 T hV hO h_step_35767 j hj aux_sym_5944)
      (lt_of_lt_of_le (h_step_46701.aux_sym_2603 T hV hcs j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)) hdim)
      (h_step_46701.fld_2452 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' h_step_27837 h_step_33038 j h_step_34832 hZ')
      (lt_of_lt_of_le (h_step_46701.aux_sym_2603 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')
        hV' hcs' j h_step_34832
        (aux_sym_694.sheafComapDef_5 ((T.aux_sym_1880 Y q h).aux_sym_5079 E'))
        (aux_sym_694.sheafListComapDef_2 ((T.aux_sym_1880 Y q h).aux_sym_5079 E'))) h_step_302)
  · intro T hV hdim hO h_step_35767 hj hcs Y q h aux_sym_4595 hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs' aux_sym_5944 hZc
      hZ'
    have := aux_sym_4595
    have h_step_32611 : aux_sym_694.schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 ≠ ⊤ := by
      rw [hZ']; exact hZc
    exact of_scheme_sheaf_lem_166 n L hL hbc T j hj (aux_sym_694.sheafComapDef T j hj)
      (aux_sym_694.sheafListComapDef_6 T j hj) Y q h aux_sym_4595 hq E' h_step_34832
      (aux_sym_694.comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454)
      (aux_sym_694.sheafComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)
      (aux_sym_694.sheafListComapDef_6 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)
      (hbc.fld_1089 T hV Y q h hq E' h_step_31046 j hj h_step_34832 h_step_54454 hV' hO hZ')
      (hbc.fld_1044 T hV Y q h hq E' h_step_31046 j hj h_step_34832 h_step_54454 hV' hO hZ')
      (h_step_46701.fld_1679 T hV hO h_step_35767 j hj aux_sym_5944)
      (lt_of_lt_of_le (h_step_46701.aux_sym_2603 T hV hcs j hj
        (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)) hdim)
      (h_step_46701.fld_1679 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' h_step_27837 h_step_33038 j h_step_34832 h_step_32611)
      (lt_of_lt_of_le (h_step_46701.aux_sym_2603 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')
        hV' hcs' j h_step_34832
        (aux_sym_694.sheafComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)
        (aux_sym_694.sheafListComapDef_6 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)) h_step_302)

theorem aux_lem_17217
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : aux_sym_694.SchemeSheafListStruct4.{u})
    (hdt : aux_sym_694.SchemeListComapStruct.{u})
    (n : ℕ) (L O : AuxNs588.{u}) (hL : AuxStruct255 (fun d => d < n) L O) (j : ℕ) :
    aux_sym_694.SchemeSheafListStruct5 n L j :=
  aux_lem_30990 hres h_step_46701 hbc hdt n L j
    (aux_lem_13884 n L O hL)

theorem of_scheme_sheaf_lem_213 (hres : AuxNs5746.{u})
    (L : AuxNs588.{u}) (j : ℕ)
    (h_step_25383 : ∀ (T : AuxNs6492.{u}) (_hV : T.AuxNs91) (_hj : j < T.boundary.length)
      (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.aux_sym_535 = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
        (aux_sym_2398 T.ideal T.mult).Nonempty →
        aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult = ∅ →
        ∀ (B' : AuxStruct71 Y), B'.length = 0 →
          AuxNs3978 h B' (((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71)) :
    aux_sym_694.SchemeSheafListStruct7 hres L j :=
  { h_step_18434 := h_step_25383
    of_scheme_lem_282 := fun X X' φ B' B hB' hB =>
      of_scheme_lem_282 X X' φ B' B hB' hB
    h_step_46995 := fun A B φ aux_sym_10768 aux_sym_1795 hs =>
      aux_lem_30459 A B φ aux_sym_10768 aux_sym_1795 hs }

end AuxNs6572

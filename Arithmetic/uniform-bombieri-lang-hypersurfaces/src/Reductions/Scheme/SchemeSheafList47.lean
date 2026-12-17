import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdealLe3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption2
import Reductions.Scheme.SchemeSheafComapLe
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafListDefs9
import Reductions.Scheme.SchemeSheafList26
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq12
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafList13
import Reductions.Scheme.SchemeSheafRingHom21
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

private theorem of_scheme_sheaf_lem_138 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N') (aux_sym_5944 : Z = Z')
    (h : AuxNs1066 W p N μ Mem Z) : AuxNs1066 W p' N' μ Mem Z' := by
  subst hp
  subst hN
  subst aux_sym_5944
  exact h

private theorem of_scheme_sheaf_lem_111 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m m' : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : m = m') (h : AuxNs3813 W p I m Mem Z) :
    AuxNs3813 W p I m' Mem Z := by
  subst hm
  exact h

private theorem mem_of_scheme_sheaf_lem_29 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E) (i : ℕ) (J : (s.obj i).IdealSheafData)
    (aux_sym_5952 : J ∈ s.boundary i) (x : ↥(s.obj i))
    (hx : x ∈ (J.support : Set ↥(s.obj i))) : x ∈ (s.aux_sym_8607 i).auxDef_5353 := by
  refine (AuxNs4521.aux_iff_lem_1844 (s.aux_sym_8607 i) x).2 ⟨J, ?_, hx⟩
  rw [AuxNs3839.aux_eq_lem_956]
  exact aux_sym_5952

private theorem eq_of_list_lem_128 {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (h0 : 0 < l.length) : l.get ⟨0, h0⟩ = a := by
  subst hl
  rfl

private theorem mem_of_list_lem_58 {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (idx : Fin l.length) (hidx : (idx : ℕ) ≠ 0) : l.get idx ∈ L := by
  subst hl
  obtain ⟨n, hn⟩ := idx
  cases n with
  | zero => exact absurd rfl hidx
  | succ m =>
      have hm : m < L.length := by simpa using hn
      show L.get ⟨m, hm⟩ ∈ L
      simp

private theorem eq_of_scheme_sheaf_lem_288 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs4161 p I m E) (I' : X.IdealSheafData) (m' : ℕ)
    (hI : I' = I) (hm : m' = m) (i : ℕ) (hi : i ≤ s.length) :
    (AuxStruct155.auxDef_8343 s.toAuxStruct71).schemeSheafComapDef_4 I' m' i = s.ideal i := by
  subst hI
  subst hm
  exact AuxNs3839.eq_of_scheme_sheaf_lem_26 s i hi

private theorem of_scheme_sheaf_lem_63 {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    (hfp : LocallyOfFiniteType p) (h_step_42272 : LocallyOfFiniteType p')
    {A A' H H' : X.IdealSheafData} {μ μ' : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H') (hμ : μ = μ')
    (hyp : @AuxNs4589 k _ X p hfp A μ H) :
    @AuxNs4589 k _ X p' h_step_42272 A' μ' H' := by
  subst hp
  subst hA
  subst hH
  subst hμ
  exact hyp

private theorem eq_of_scheme_sheaf_lem_247 {k : Type u} [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (hfp : LocallyOfFiniteType p)
    (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    @AuxNs6572.schemeSheafDef_39 k _ _ X p hfp I m = I := by
  subst hm
  exact AuxNs6572.eq_of_scheme_sheaf_lem_215 k p I

private theorem subset_of_sheaf_lem_5 (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u})
    (aux_sym_6589 : S.AuxNs91) [LocallyOfFiniteType S.aux_sym_535]
    (h_step_26621 : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞)) (hm1 : S.mult = 1)
    (H : S.scheme.IdealSheafData)
    (hH : AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H)
    (u : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) (t : ℕ) (ht : t ≤ u.length)
    (h_step_23420 : LocallyOfFiniteType (u.proj t ≫ S.aux_sym_535))
    (h_step_23815 : Smooth (u.proj t ≫ S.aux_sym_535))
    (h_step_34318 : CharZero S.base) :
    ((u.ideal t).support : Set ↥(u.obj t))
      ⊆ ((u.toAuxStruct155.aux_sym_166 t H).support : Set ↥(u.obj t)) := by
  have := h_step_23420
  have := h_step_23815
  have := h_step_34318
  have hadm := of_sheaf_lem_21 h_step_14244 S aux_sym_6589 h_step_26621 H hH u t ht
  have hsub := hadm.subset_of_sheaf_lem (le_of_eq hm1.symm)
  rw [AuxNs1715.eq_of_scheme_sheaf_lem_323 u H t] at hsub
  intro x hx
  apply hsub
  rw [AuxNs6572.iff_of_sheaf_lem_16]
  have hcoe : ((S.mult : ℕ) : ℕ∞) = 1 := by simp [hm1]
  rw [hcoe]
  exact (AuxNs6572.iff_of_sheaf_lem_11 (u.ideal t) x).2 hx

private theorem of_scheme_sheaf_lem_43 {k : Type u} [Field k] {W : Scheme.{u}}
    (aux_sym_7472 : SchemeSheafComapStruct4 k) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (Mem : Set ↥W) (Z : W.IdealSheafData) (aux_sym_4569 : W.IdealSheafData)
    (h_step_12505 : schemeSheafDef_14 p aux_sym_4569)
    (h_step_3066 : (↑N.support : Set ↥W) ⊆ (↑aux_sym_4569.support : Set ↥W))
    (h_step_11640 : (↑Z.support : Set ↥W) ⊆ (↑aux_sym_4569.support : Set ↥W))
    (h_step_49023 : IsOpen (⇑aux_sym_4569.subschemeι ⁻¹' (↑Z.support : Set ↥W)) ∨
      ∃ J : aux_sym_4569.subscheme.IdealSheafData, AuxNs2963 J ∧
        (∀ x : ↥aux_sym_4569.subscheme, aux_sym_4569.subschemeι x ∉ Mem →
          ∃ V : aux_sym_4569.subscheme.Opens, x ∈ V ∧
            J.comap V.ι = (N.comap aux_sym_4569.subschemeι).comap V.ι) ∧
        AuxNs3813 aux_sym_4569.subscheme (aux_sym_4569.subschemeι ≫ p) J 1 (⇑aux_sym_4569.subschemeι ⁻¹' Mem)
          (Z.comap aux_sym_4569.subschemeι)) :
    AuxNs1066 W p N 1 Mem Z := by
  have h_step_36207 : IsOpenImmersion (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) :=
    aux_sym_7472.h_step_11038 _ _
  have h_step_2030 : ∀ x : ↥(aux_sym_4569.comap (⊤ : W.Opens).ι).subscheme,
      (⊤ : W.Opens).ι ((aux_sym_4569.comap (⊤ : W.Opens).ι).subschemeι x)
        = aux_sym_4569.subschemeι ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) x) := by
    intro x
    have hc := comap_eq_of_scheme_sheaf_lem_49 (⊤ : W.Opens).ι aux_sym_4569
    have h2 := congrArg
      (fun f : (aux_sym_4569.comap (⊤ : W.Opens).ι).subscheme ⟶ W => f.base x) hc
    simpa using h2.symm
  have h_step_50599 : ∀ y, y ∈ (N.comap (⊤ : W.Opens).ι).support →
      y ∈ (aux_sym_4569.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [AuxNs6572.comap_iff_of_scheme_sheaf_lem_3] at hy ⊢
    exact h_step_3066 hy
  have h_step_36019 : ∀ y, y ∈ (Z.comap (⊤ : W.Opens).ι).support →
      y ∈ (aux_sym_4569.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [AuxNs6572.comap_iff_of_scheme_sheaf_lem_3] at hy ⊢
    exact h_step_11640 hy
  rcases h_step_49023 with aux_sym_9255 | ⟨J, h_step_25671, h_step_12252, h_step_22327⟩
  · refine AuxNs1066.aux_sym_188 (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => aux_sym_4569.comap (⊤ : W.Opens).ι)
      (fun _ _ => aux_sym_7472.h_step_4080 _ p aux_sym_4569 h_step_12505)
      (fun _ _ => h_step_50599) (fun _ _ => h_step_36019)
      (fun _ _ => none) ?_ ?_ ?_ ?_
    · intro _ _ _
      have key : IsOpen (⇑(schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹'
          (⇑aux_sym_4569.subschemeι ⁻¹' (↑Z.support : Set ↥W))) :=
        ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ
          (⟨_, aux_sym_9255⟩ : aux_sym_4569.subscheme.Opens)).isOpen
      convert key using 1
      ext x
      simp only [Set.mem_preimage]
      rw [← h_step_2030 x]
      exact AuxNs6572.comap_iff_of_scheme_sheaf_lem_3 (⊤ : W.Opens).ι Z _
    · intro _ _ _ h_step_15536; exact absurd h_step_15536 (by simp)
    · intro _ _ _ h_step_15536; exact absurd h_step_15536 (by simp)
    · intro _ _ _ h_step_15536; exact absurd h_step_15536 (by simp)
  · refine AuxNs1066.aux_sym_188 (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => aux_sym_4569.comap (⊤ : W.Opens).ι)
      (fun _ _ => aux_sym_7472.h_step_4080 _ p aux_sym_4569 h_step_12505)
      (fun _ _ => h_step_50599) (fun _ _ => h_step_36019)
      (fun _ _ => some (J.comap (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569))) ?_ ?_ ?_ ?_
    · intro _ _ hcon; exact absurd hcon (by simp)
    · intro _ _ aux_sym_1383 h_step_15536
      obtain rfl : aux_sym_1383 = J.comap (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) := by simpa using h_step_15536.symm
      exact aux_sym_7472.h_step_7993 _ J h_step_25671
    · intro _ _ aux_sym_1383 h_step_15536 x hx
      obtain rfl : aux_sym_1383 = J.comap (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) := by simpa using h_step_15536.symm
      have hx' : aux_sym_4569.subschemeι ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) x) ∉ Mem := by
        intro hc
        apply hx
        have hkx := h_step_2030 x
        simpa [hkx] using hc
      obtain ⟨V, hV, h_step_46993⟩ := h_step_12252 _ hx'
      refine ⟨(schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V, hV, ?_⟩
      have e1 : ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V).ι
            ≫ schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569
          = Scheme.Hom.resLE (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) V
              ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V) le_rfl ≫ V.ι :=
        (Scheme.Hom.resLE_comp_ι _ _).symm
      calc (J.comap (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569)).comap
              ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V).ι
          = J.comap (((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V).ι
              ≫ schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = J.comap (Scheme.Hom.resLE (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) V
              ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V) le_rfl ≫ V.ι) := by rw [e1]
        _ = (J.comap V.ι).comap (Scheme.Hom.resLE (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) V
              ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V) le_rfl) :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = ((N.comap aux_sym_4569.subschemeι).comap V.ι).comap
              (Scheme.Hom.resLE (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) V
                ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V) le_rfl) := by rw [h_step_46993]
        _ = (N.comap aux_sym_4569.subschemeι).comap
              (Scheme.Hom.resLE (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) V
                ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V) le_rfl ≫ V.ι) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = (N.comap aux_sym_4569.subschemeι).comap
              (((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V).ι
                ≫ schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) := by rw [e1]
        _ = ((N.comap aux_sym_4569.subschemeι).comap (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569)).comap
              ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V).ι :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = (N.comap (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569 ≫ aux_sym_4569.subschemeι)).comap
              ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (N.comap ((aux_sym_4569.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι)).comap
              ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V).ι := by
              rw [comap_eq_of_scheme_sheaf_lem_49]
        _ = ((N.comap (⊤ : W.Opens).ι).comap (aux_sym_4569.comap (⊤ : W.Opens).ι).subschemeι).comap
              ((schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
    · intro _ _ aux_sym_1383 h_step_15536
      obtain rfl : aux_sym_1383 = J.comap (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) := by simpa using h_step_15536.symm
      have hpc := AuxNs3813.comap_of_scheme_sheaf_lem_82 aux_sym_7472 h_step_22327
        (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569)
      have e2 : schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569 ≫ (aux_sym_4569.subschemeι ≫ p)
          = (aux_sym_4569.comap (⊤ : W.Opens).ι).subschemeι ≫ ((⊤ : W.Opens).ι ≫ p) :=
        comap_eq_of_scheme_sheaf_lem_66 _ _ _
      have aux_sym_7858 : (⇑(schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569) ⁻¹' (⇑aux_sym_4569.subschemeι ⁻¹' Mem))
          = ⇑((aux_sym_4569.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι) ⁻¹' Mem := by
        ext x
        simp only [Set.mem_preimage]
        rw [← h_step_2030 x]
        simp
      have aux_sym_755 : (Z.comap aux_sym_4569.subschemeι).comap (schemeSheafComapDef (⊤ : W.Opens).ι aux_sym_4569)
          = (Z.comap (⊤ : W.Opens).ι).comap (aux_sym_4569.comap (⊤ : W.Opens).ι).subschemeι := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          comap_eq_of_scheme_sheaf_lem_49]
      rw [e2, aux_sym_7858, aux_sym_755] at hpc
      exact hpc

namespace AuxNs1715

theorem aux_lem_32040 (h_step_14244 : AuxNs2545.{u})
    (hopen : ∀ (k : Type u) [Field k], SchemeSheafComapStruct4 k)
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T) (h_step_5457 : T.mult = 1) :
    auxDef_12614 hinv A P T h := by
  intro hft aux_sym_1068 i hi
  have h_step_15081 : LocallyOfFiniteType ((auxDef_4966 T h.valid hinv A).proj
      (auxDef_4966 T h.valid hinv A).length ≫
      (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535) := hft
  have h_step_52900 : (AuxNs3509.auxDef_9862 T h.valid).AuxNs91 := aux_lem_16126 h_step_14244 P T h
  have h_step_45050 : ∀ x : ↥(AuxNs3509.auxDef_9862 T h.valid).scheme,
      aux_sym_9990 (AuxNs3509.auxDef_9862 T h.valid).ideal x
        ≤ (((AuxNs3509.auxDef_9862 T h.valid).mult : ℕ) : ℕ∞) :=
    aux_le_lem_4753 h_step_14244 P T h
  have hS1 : (AuxNs3509.auxDef_9862 T h.valid).mult = 1 := by
    simp [AuxNs3509.aux_eq_lem_7430, AuxNs3509.auxDef_11811, h_step_5457, AuxNs6572.aux_eq_lem_10377]
  have h_step_50624 : 1 ≤ (AuxNs3509.auxDef_9862 T h.valid).mult := le_of_eq hS1.symm
  have hcz : CharZero (AuxNs3509.auxDef_9862 T h.valid).base := h_step_52900.charZero
  have h_step_18671 : Smooth ((auxDef_4966 T h.valid hinv A).proj
      (auxDef_4966 T h.valid hinv A).length ≫
      (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535) :=
    aux_lem_25327 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) h_step_52900
      (auxDef_4966 T h.valid hinv A) (auxDef_4966 T h.valid hinv A).length le_rfl
  have h_step_30449 := aux_lem_25670 h_step_14244 P T h
  have h_step_7519 := of_sheaf_lem_21 h_step_14244
    (AuxNs3509.auxDef_9862 T h.valid) h_step_52900 h_step_45050 (AuxNs3509.sheafDef_10 T h.valid)
    h_step_30449 (auxDef_4966 T h.valid hinv A) (auxDef_4966 T h.valid hinv A).length le_rfl
  have h_step_22766 : AuxNs2495.sheafComapDef_15 (auxDef_4966 T h.valid hinv A)
      (AuxNs3509.sheafDef_10 T h.valid) (auxDef_4966 T h.valid hinv A).length
      = AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid) :=
    (AuxNs2495.eq_of_sheaf_lem_16 _ _).symm
  have h_step_29937 : AuxNs4589 (AuxNs3509.auxDef_9862 T h.valid).base
      ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
      ((auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length)
      (AuxNs3509.auxDef_9862 T h.valid).mult
      (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)) :=
    of_scheme_sheaf_lem_63
      ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
      ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
      h_step_15081 h_step_15081 rfl rfl h_step_22766 rfl h_step_7519
  obtain ⟨_, hV2, hP2, _, _, _⟩ := aux_le_lem_5160 h_step_14244 hinv P hmono A B hspec T h
  have hV' : (auxDef_13031 T h.valid hinv A hft).AuxNs91 := hV2
  have hP' : P (auxDef_13031 T h.valid hinv A hft).dim := hP2
  have h_step_18158 : LocallyOfFiniteType (auxDef_13031 T h.valid hinv A hft).aux_sym_535 := by
    rw [AuxNs3509.eq_of_sheaf_list_lem_12]; exact hft
  have h_step_20020 : CharZero (auxDef_13031 T h.valid hinv A hft).base := hV'.charZero
  have h_step_39395 : (auxDef_13031 T h.valid hinv A hft).auxDef_7325 :=
    AuxNs1396.of_sheaf_list_lem_13 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) h_step_52900 h_step_50624 h_step_45050
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length hV'
  have h_step_35767 : (auxDef_13031 T h.valid hinv A hft).auxDef_9185 h_step_18158 :=
    AuxNs1396.of_sheaf_list_lem_41 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) h_step_52900 h_step_50624 h_step_45050
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length hV'
  have aux_sym_7917 : (auxDef_13031 T h.valid hinv A hft).boundary
      = AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)
        :: List.drop (AuxNs3509.auxDef_9862 T h.valid).boundary.length
            ((auxDef_4966 T h.valid hinv A).boundary
              (auxDef_4966 T h.valid hinv A).length) :=
    AuxNs3509.eq_of_sheaf_list_lem _ _ _ _ _
  have h_step_55806 : 0 < (auxDef_13031 T h.valid hinv A hft).boundary.length := by
    rw [aux_sym_7917]; simp
  obtain ⟨D, b, h_step_12505, hD0, h_step_3241, h_step_45816, h_step_37910, h_step_27675, h_step_34599⟩ :=
    (hspec 0).shape (auxDef_13031 T h.valid hinv A hft) hV' hP' h_step_39395 h_step_35767 h_step_55806
  have h_step_53620 : AuxNs6572.auxDef_11915 (AuxNs3509.auxDef_9862 T h.valid).mult
      = (auxDef_13031 T h.valid hinv A hft).mult :=
    (AuxNs3509.eq_of_sheaf_list_lem_9 _ _ _ _ _).symm
  have h_step_9312 : ((auxDef_4966 T h.valid hinv A).proj
      (auxDef_4966 T h.valid hinv A).length ≫
      (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
      = (auxDef_13031 T h.valid hinv A hft).aux_sym_535 :=
    (AuxNs3509.eq_of_sheaf_list_lem_12 _ _ _ _ _).symm
  have htm : AuxNs6572.auxDef_11915 (AuxNs3509.auxDef_9862 T h.valid).mult = 1 := by
    rw [hS1]; exact AuxNs6572.aux_eq_lem_10377
  have h_step_13342 : (auxDef_13031 T h.valid hinv A hft).mult = 1 := h_step_53620.symm.trans htm
  have h_step_7204 : (auxDef_13031 T h.valid hinv A hft).ideal
      = AuxNs1396.sheafDef_21 (AuxNs3509.auxDef_9862 T h.valid)
        (auxDef_4966 T h.valid hinv A) hft :=
    AuxNs1396.eq_of_sheaf_list_lem_25 _ _ hft _ _
  have h_step_21178 : AuxNs1396.sheafDef_21 (AuxNs3509.auxDef_9862 T h.valid)
        (auxDef_4966 T h.valid hinv A) hft
      = AuxNs6572.schemeSheafDef_39 (AuxNs3509.auxDef_9862 T h.valid).base
        ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
          (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
        ((auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length)
        (AuxNs3509.auxDef_9862 T h.valid).mult :=
    AuxNs1396.aux_lem_24933 _ _ hft
  have h_step_18217 : (auxDef_13031 T h.valid hinv A hft).ideal
      = (auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length :=
    (h_step_7204.trans h_step_21178).trans
      (eq_of_scheme_sheaf_lem_247
        ((auxDef_4966 T h.valid hinv A).proj
          (auxDef_4966 T h.valid hinv A).length ≫
          (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
        h_step_15081
        ((auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length)
        (AuxNs3509.auxDef_9862 T h.valid).mult hS1)
  have h_step_9977 : ∀ x : ↥(auxDef_13031 T h.valid hinv A hft).scheme,
      aux_sym_9990 (auxDef_13031 T h.valid hinv A hft).ideal x
        ≤ (((auxDef_13031 T h.valid hinv A hft).mult : ℕ) : ℕ∞) :=
    (AuxNs6492.aux_iff_lem_225 _).1 h_step_39395
  have h_step_26621 : ∀ x : ↥((auxDef_4966 T h.valid hinv A).obj
      (auxDef_4966 T h.valid hinv A).length),
      aux_sym_9990 ((auxDef_4966 T h.valid hinv A).ideal
        (auxDef_4966 T h.valid hinv A).length) x
        ≤ (((AuxNs3509.auxDef_9862 T h.valid).mult : ℕ) : ℕ∞) :=
    AuxNs1396.aux_le_lem_3601 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) h_step_52900 h_step_45050
      (auxDef_4966 T h.valid hinv A)
  have key := of_scheme_sheaf_lem_62 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid).base
    ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
      (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
    ((auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length)
    (AuxNs3509.auxDef_9862 T h.valid).mult h_step_50624 h_step_26621
    (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
      (AuxNs3509.sheafDef_10 T h.valid)) h_step_29937
  have h_step_54081 : AuxNs4589 (auxDef_13031 T h.valid hinv A hft).base
      (auxDef_13031 T h.valid hinv A hft).aux_sym_535
      (auxDef_13031 T h.valid hinv A hft).ideal
      (auxDef_13031 T h.valid hinv A hft).mult
      (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)) :=
    of_scheme_sheaf_lem_63
      ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
      (auxDef_13031 T h.valid hinv A hft).aux_sym_535 h_step_15081 h_step_18158 h_step_9312
      (h_step_7204.trans h_step_21178).symm rfl h_step_53620 key
  have h_step_44714 : ∀ t, t ≤ (A 0 (auxDef_13031 T h.valid hinv A hft)).length →
      IsLocallyNoetherian ((AuxStruct155.auxDef_8343
        (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).obj t) := fun t ht =>
    of_sheaf_list_lem_37 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) h_step_52900
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length hV'
      (A 0 (auxDef_13031 T h.valid hinv A hft)) t ht
  have aux_sym_989 : (auxDef_13031 T h.valid hinv A hft).boundary.get ⟨0, h_step_55806⟩
      = AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid) :=
    eq_of_list_lem_128 _ _ _ aux_sym_7917 h_step_55806
  have hi' : i ≤ (AuxNs3839.aux_decl_829
      (A 0 (auxDef_13031 T h.valid hinv A hft))).length := by
    rw [AuxNs3839.aux_eq_lem_11218]
    exact le_of_lt hi
  have hK0 : D 0 = (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
      (AuxNs3509.sheafDef_10 T h.valid)).comap
      (A 0 (auxDef_13031 T h.valid hinv A hft)).isoZero.hom :=
    hD0.trans (congrArg (fun J => J.comap
      (A 0 (auxDef_13031 T h.valid hinv A hft)).isoZero.hom) aux_sym_989)
  have h_step_2614 : ∀ t < (A 0 (auxDef_13031 T h.valid hinv A hft)).length,
      D (t + 1) = schemeSheafDef_9 ((A 0 (auxDef_13031 T h.valid hinv A hft)).aux_sym_1013 t)
          ((A 0 (auxDef_13031 T h.valid hinv A hft)).center t) (D t)
        ∨ D (t + 1) = (D t).comap
          ((A 0 (auxDef_13031 T h.valid hinv A hft)).aux_sym_1013 t) := by
    intro t h_step_6761
    by_cases hbc : b = true ∧ t = 0
    · obtain ⟨hbt, aux_sym_9449⟩ := hbc
      subst aux_sym_9449
      exact Or.inr (h_step_45816 hbt).2.2
    · exact Or.inl (h_step_37910 t h_step_6761 hbc)
  have h_step_48412 : (↑((A 0 (auxDef_13031 T h.valid hinv A hft)).ideal i).support :
        Set ↥((A 0 (auxDef_13031 T h.valid hinv A hft)).auxDef_136 i))
      ⊆ ↑(D i).support := by
    intro x hx
    have h1 := subset_of_sheaf_lem_5 h_step_14244 (auxDef_13031 T h.valid hinv A hft) hV'
      h_step_9977 h_step_13342
      (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)) h_step_54081
      (AuxNs3839.aux_decl_829 (A 0 (auxDef_13031 T h.valid hinv A hft))) i hi'
      (aux_lem_32272 h_step_14244 (auxDef_13031 T h.valid hinv A hft) hV'
        (AuxNs3839.aux_decl_829 (A 0 (auxDef_13031 T h.valid hinv A hft))) i hi')
      (aux_lem_25327 h_step_14244 (auxDef_13031 T h.valid hinv A hft) hV'
        (AuxNs3839.aux_decl_829 (A 0 (auxDef_13031 T h.valid hinv A hft))) i hi')
      h_step_20020 hx
    exact AuxStruct155.subset_of_scheme_sheaf_lem_16
      (AuxNs3839.aux_decl_829 (A 0 (auxDef_13031 T h.valid hinv A hft))).toAuxStruct155
      h_step_44714
      (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)) D hK0 h_step_2614 i hi' h1
  have h_step_30569 : (AuxStruct155.auxDef_8343
      (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).schemeSheafComapDef_4
      ((auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length)
      (AuxNs3509.auxDef_9862 T h.valid).mult i
      = (A 0 (auxDef_13031 T h.valid hinv A hft)).ideal i :=
    eq_of_scheme_sheaf_lem_288 (A 0 (auxDef_13031 T h.valid hinv A hft))
      ((auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length)
      (AuxNs3509.auxDef_9862 T h.valid).mult h_step_18217.symm (hS1.trans h_step_13342.symm) i (le_of_lt hi)
  have h_step_2495 : (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
        (auxDef_4966 T h.valid hinv A) hft
        [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)]
        (AuxNs3509.auxDef_9862 T h.valid).boundary.length
        (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).schemeSheafComapDef_4
      ((auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length)
      (AuxNs3509.auxDef_9862 T h.valid).mult i
      = (A 0 (auxDef_13031 T h.valid hinv A hft)).ideal i := h_step_30569
  have h_step_29795 : (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length
      (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).ideal i
      = (A 0 (auxDef_13031 T h.valid hinv A hft)).ideal i :=
    (AuxNs3839.eq_of_scheme_sheaf_lem_193
      (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
        (auxDef_4966 T h.valid hinv A) hft
        [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)]
        (AuxNs3509.auxDef_9862 T h.valid).boundary.length
        (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068) i (le_of_lt hi)).symm.trans h_step_2495
  have aux_sym_8526 : ((sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length
      (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).aux_sym_8607 i).ideal
      = (A 0 (auxDef_13031 T h.valid hinv A hft)).ideal i :=
    (AuxNs3839.aux_eq_lem_7743
      (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
        (auxDef_4966 T h.valid hinv A) hft
        [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)]
        (AuxNs3509.auxDef_9862 T h.valid).boundary.length
        (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068) i).trans h_step_29795
  have h_step_5559 : (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length
      (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).center i
      = (A 0 (auxDef_13031 T h.valid hinv A hft)).center i :=
    AuxStruct155.aux_eq_lem_15711 (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71 i
  have hce : ((sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length
      (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).aux_sym_8607 i).center
      = (A 0 (auxDef_13031 T h.valid hinv A hft)).center i :=
    (AuxNs3839.aux_eq_lem_16505
      (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
        (auxDef_4966 T h.valid hinv A) hft
        [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)]
        (AuxNs3509.auxDef_9862 T h.valid).boundary.length
        (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068) i).trans h_step_5559
  have h_step_28350 : (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length
      (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).proj i
      = (A 0 (auxDef_13031 T h.valid hinv A hft)).aux_sym_535 i :=
    AuxStruct155.aux_eq_lem_5169 (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71 i
  have h_step_18904 : ((sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length
      (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).aux_sym_8607 i).aux_sym_535
      = AuxNs4161.schemeDef_142 (A 0 (auxDef_13031 T h.valid hinv A hft)) i :=
    ((AuxNs3839.aux_eq_lem_16188
      (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
        (auxDef_4966 T h.valid hinv A) hft
        [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)]
        (AuxNs3509.auxDef_9862 T h.valid).boundary.length
        (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068) i).trans
      (congrArg (fun f => f ≫ ((auxDef_4966 T h.valid hinv A).proj
        (auxDef_4966 T h.valid hinv A).length ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)) h_step_28350)).trans
      ((congrArg (fun g => (A 0 (auxDef_13031 T h.valid hinv A hft)).aux_sym_535 i ≫ g)
            h_step_9312).trans
        (AuxNs4161.aux_eq_lem_10800 (A 0 (auxDef_13031 T h.valid hinv A hft)) i).symm)
  have h_step_51502 : (A 0 (auxDef_13031 T h.valid hinv A hft)).boundary i
      = (AuxStruct155.auxDef_8343 (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_5934
          (auxDef_13031 T h.valid hinv A hft).boundary i :=
    (AuxNs3839.eq_of_scheme_sheaf_lem_284 (A 0 (auxDef_13031 T h.valid hinv A hft)) i
      (le_of_lt hi)).symm
  have h_step_29872 : (AuxStruct155.auxDef_8343
        (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_5934
        (auxDef_13031 T h.valid hinv A hft).boundary i
      = (AuxStruct155.auxDef_8343 (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_5934
          (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
            (AuxNs3509.sheafDef_10 T h.valid)
            :: List.drop (AuxNs3509.auxDef_9862 T h.valid).boundary.length
              ((auxDef_4966 T h.valid hinv A).boundary
                (auxDef_4966 T h.valid hinv A).length)) i :=
    congrArg (fun E => (AuxStruct155.auxDef_8343
      (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_5934 E i) aux_sym_7917
  have h_step_14714 : (AuxStruct155.auxDef_8343
        (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_5934
        (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)
          :: List.drop (AuxNs3509.auxDef_9862 T h.valid).boundary.length
            ((auxDef_4966 T h.valid hinv A).boundary
              (auxDef_4966 T h.valid hinv A).length)) i
      = (AuxStruct155.auxDef_8343
          (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_166 i
          (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
            (AuxNs3509.sheafDef_10 T h.valid))
        :: (AuxStruct155.auxDef_8343 (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_5934
            (List.drop (AuxNs3509.auxDef_9862 T h.valid).boundary.length
              ((auxDef_4966 T h.valid hinv A).boundary
                (auxDef_4966 T h.valid hinv A).length)) i :=
    AuxStruct155.eq_of_scheme_sheaf_lem_265 _ _ _ i
  have h_step_53769 : (AuxStruct155.auxDef_8343
        (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_5934
        (List.drop (AuxNs3509.auxDef_9862 T h.valid).boundary.length
          ((auxDef_4966 T h.valid hinv A).boundary
            (auxDef_4966 T h.valid hinv A).length)) i
      = List.map ((AuxStruct155.auxDef_8343
            (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_166 i)
          (List.drop (AuxNs3509.auxDef_9862 T h.valid).boundary.length
            ((auxDef_4966 T h.valid hinv A).boundary
              (auxDef_4966 T h.valid hinv A).length))
        ++ (AuxStruct155.auxDef_8343
            (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_5934 [] i :=
    AuxStruct155.sheaf_list_eq_of_scheme_lem_12 _ _ i
  have h_step_47259 : (A 0 (auxDef_13031 T h.valid hinv A hft)).boundary i
      = (AuxStruct155.auxDef_8343
          (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_166 i
          (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
            (AuxNs3509.sheafDef_10 T h.valid))
        :: (List.map ((AuxStruct155.auxDef_8343
              (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_166 i)
            (List.drop (AuxNs3509.auxDef_9862 T h.valid).boundary.length
              ((auxDef_4966 T h.valid hinv A).boundary
                (auxDef_4966 T h.valid hinv A).length))
          ++ (AuxStruct155.auxDef_8343
              (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_5934 [] i) :=
    (h_step_51502.trans h_step_29872).trans (h_step_14714.trans (congrArg (fun l =>
      (AuxStruct155.auxDef_8343 (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_166 i
        (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)) :: l) h_step_53769))
  have hRb : (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length
      (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).boundary i
      = List.map ((AuxStruct155.auxDef_8343
            (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_166 i)
          ((auxDef_4966 T h.valid hinv A).boundary
            (auxDef_4966 T h.valid hinv A).length)
        ++ (AuxStruct155.auxDef_8343
            (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).aux_sym_5934 [] i :=
    (AuxNs3839.eq_of_scheme_sheaf_lem_253
      (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
        (auxDef_4966 T h.valid hinv A) hft
        [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid)]
        (AuxNs3509.auxDef_9862 T h.valid).boundary.length
        (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068) i (le_of_lt hi)).symm.trans
      (AuxStruct155.sheaf_list_eq_of_scheme_lem_12
        (AuxStruct155.auxDef_8343 (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71)
        ((auxDef_4966 T h.valid hinv A).boundary
          (auxDef_4966 T h.valid hinv A).length) i)
  have h_step_53461 : AuxNs4161.iUnionDef_6
      (A 0 (auxDef_13031 T h.valid hinv A hft)) 0 i
      ⊆ ((sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
          (auxDef_4966 T h.valid hinv A) hft
          [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
            (AuxNs3509.sheafDef_10 T h.valid)]
          (AuxNs3509.auxDef_9862 T h.valid).boundary.length
          (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).aux_sym_8607 i).auxDef_5353 := by
    intro x hx
    obtain ⟨idx, hidx, hxs⟩ :=
      (AuxNs4161.aux_iff_lem_1711
        (A 0 (auxDef_13031 T h.valid hinv A hft)) 0 i x).1 hx
    have hmem := mem_of_list_lem_58 _ _ _ h_step_47259 idx hidx
    have h_step_8116 : ((A 0 (auxDef_13031 T h.valid hinv A hft)).boundary i).get idx
        ∈ (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
            (auxDef_4966 T h.valid hinv A) hft
            [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
              (AuxNs3509.sheafDef_10 T h.valid)]
            (AuxNs3509.auxDef_9862 T h.valid).boundary.length
            (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).boundary i := by
      rw [hRb]
      rcases List.mem_append.1 hmem with h1 | h2
      · obtain ⟨y, hy, hfy⟩ := List.mem_map.1 h1
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨y, List.mem_of_mem_drop hy, hfy⟩))
      · exact List.mem_append.2 (Or.inr h2)
    exact mem_of_scheme_sheaf_lem_29 _ i _ h_step_8116 x hxs
  have h_step_7688 : AuxNs1066 ((A 0 (auxDef_13031 T h.valid hinv A hft)).auxDef_136 i)
      (AuxNs4161.schemeDef_142 (A 0 (auxDef_13031 T h.valid hinv A hft)) i)
      ((A 0 (auxDef_13031 T h.valid hinv A hft)).ideal i) 1
      ((sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
          (auxDef_4966 T h.valid hinv A) hft
          [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
            (AuxNs3509.sheafDef_10 T h.valid)]
          (AuxNs3509.auxDef_9862 T h.valid).boundary.length
          (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).aux_sym_8607 i).auxDef_5353
      ((A 0 (auxDef_13031 T h.valid hinv A hft)).center i) := by
    refine of_scheme_sheaf_lem_43 (hopen (auxDef_13031 T h.valid hinv A hft).base) _ _ _ _ (D i)
      (h_step_12505 i (le_of_lt hi)) h_step_48412 (h_step_3241 i hi) ?_
    by_cases hbc : b = true ∧ i = 0
    · left
      obtain ⟨hbt, aux_sym_8999⟩ := hbc
      subst aux_sym_8999
      exact (h_step_45816 hbt).2.1
    · right
      obtain ⟨J, h_step_25671, h_step_3082, h_step_21458⟩ := h_step_34599 i hi hbc
      refine ⟨J, h_step_25671, ?_, ?_⟩
      · intro x hxm
        exact h_step_3082 x (fun hc => hxm (h_step_53461 hc))
      · exact of_scheme_sheaf_lem_148 (Set.preimage_mono h_step_53461)
          (of_scheme_sheaf_lem_111 h_step_13342 h_step_21458)
  exact of_scheme_sheaf_lem_138 h_step_18904.symm aux_sym_8526.symm hce.symm h_step_7688

theorem aux_lem_10402 (h_step_14244 : AuxNs2545.{u})
    (hopen : ∀ (k : Type u) [Field k], SchemeSheafComapStruct4 k)
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T) (h_step_5457 : T.mult = 1) (t : ℕ)
    (ht : t <
      (AuxNs3509.auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).length) :
    AuxNs1066
      ((AuxNs3509.auxDef_5696 T h.valid hinv
        (AuxNs2242.auxDef_658 A T)).auxDef_2183.auxDef_136 t)
      ((AuxNs3509.auxDef_5696 T h.valid hinv
          (AuxNs2242.auxDef_658 A T)).auxDef_2183.aux_sym_535 t ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
      ((AuxNs3509.auxDef_5696 T h.valid hinv
        (AuxNs2242.auxDef_658 A T)).auxDef_2183.ideal t) 1
      ((AuxNs3509.auxDef_5696 T h.valid hinv
        (AuxNs2242.auxDef_658 A T)).auxDef_2183.iUnionDef_4 t)
      ((AuxNs3509.auxDef_5696 T h.valid hinv
        (AuxNs2242.auxDef_658 A T)).auxDef_2183.center t) :=
  aux_lem_5999 h_step_14244 hinv P hmono A B hspec T h
    (aux_lem_32040 h_step_14244 hopen hinv P hmono A B hspec T h h_step_5457) h_step_5457 t ht

end AuxNs1715

end AuxNs6572

end

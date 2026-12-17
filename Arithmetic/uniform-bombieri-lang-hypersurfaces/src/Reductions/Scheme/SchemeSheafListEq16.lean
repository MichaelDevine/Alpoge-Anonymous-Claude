import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeMvpolyPolyLt
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace SchemeSheafNs30

private theorem eq_of_scheme_sheaf_lem_159 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E₁ E₂ : List X.IdealSheafData} (s₁ : AuxNs4161 p I₁ m₁ E₁)
    (s₂ : AuxNs4161 p I₂ m₂ E₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : HEq s₁ s₂) : s₁.toAuxStruct71 = s₂.toAuxStruct71 := by
  subst hI
  subst hm
  subst hE
  rw [eq_of_heq h]

theorem comap_eq_of_scheme_sheaf_lem_20 {A B C : Scheme.{u}} (e : A ⟶ B) (J : B.IdealSheafData)
    (f g : B ⟶ C) (h : J.subschemeι ≫ f = J.subschemeι ≫ g) :
    (J.comap e).subschemeι ≫ (e ≫ f) = (J.comap e).subschemeι ≫ (e ≫ g) := by
  have : IsClosedImmersion (Limits.pullback.fst e J.subschemeι) := inferInstance
  have aux_sym_5181 : J.comap e = Scheme.Hom.ker (Limits.pullback.fst e J.subschemeι) := rfl
  have hc := Limits.pullback.condition (f := e) (g := J.subschemeι)
  have key : Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
      = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by
    calc Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
        = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ f := by rw [Category.assoc]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ f := by rw [hc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ f) := by rw [Category.assoc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ g) := by rw [h]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ g := by rw [Category.assoc]
      _ = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ g := by rw [hc]
      _ = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by rw [Category.assoc]
  rw [aux_sym_5181, ← scheme_eq_lem_87 (Limits.pullback.fst e J.subschemeι), Category.assoc,
    Category.assoc, key]

theorem le_of_sheaf_lem_28 (aux_sym_7472 : AuxNs6528.AuxNs1972.{u}) (T : AuxNs6492.{u}) (s : T.AuxNs274)
    (i : ℕ) (hi : i < s.length) (J : (s.auxDef_136 i).IdealSheafData)
    (aux_sym_5952 : (((s.center i).support : Set ↥(s.auxDef_136 i))) ⊆ ((J.support : Set ↥(s.auxDef_136 i)))) :
    J ≤ s.center i :=
  aux_sym_7472.scheme_fld_12 T.base (s.auxDef_136 i) (s.aux_sym_535 i ≫ T.aux_sym_535) (s.center i)
    (s.aux_sym_4760 i hi) J aux_sym_5952

theorem of_scheme_lem_273
    (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (P : ℕ → Prop) (h_step_30016 : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : AuxNs588.{u}) (hspec : AuxNs6162 P 0 A B)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535, T.auxDef_9185 hft)
    (hlen : 0 < T.boundary.length)
    (V : Scheme.{u}) (q : V ⟶ Spec (CommRingCat.of T.base)) (ψ : V ⟶ T.scheme)
    (hψ : AlgebraicGeometry.Etale ψ) (hq : AlgebraicGeometry.QuasiCompact q)
    (hcomp : ψ ≫ T.aux_sym_535 = q)
    (hcov : aux_sym_2398 T.ideal T.mult ⊆ Set.range ψ.base) :
    (T.aux_sym_1880 V q ψ).AuxNs91 ∧
      AuxNs1146 ψ (A (T.aux_sym_1880 V q ψ)).toAuxStruct71 (A T).toAuxStruct71 := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := hV.fld_2769
  have : AlgebraicGeometry.QuasiCompact T.aux_sym_535 := hV.fld_16
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hV.smooth
  have : AlgebraicGeometry.Etale ψ := hψ
  have : AlgebraicGeometry.QuasiCompact q := hq
  have : AlgebraicGeometry.Smooth ψ := inferInstance
  have := hV.aux_lem_606
  have : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have aux_sym_5794 : (T.aux_sym_1880 V q ψ).AuxNs91 := aux_sym_7472.scheme_fld_9 T hV V q ψ hcomp
  have h_step_674 : AlgebraicGeometry.LocallyOfFiniteType q := aux_sym_5794.fld_2769
  have h_step_50906 : T.auxDef_7325 := (T.aux_iff_lem_225).2 hO
  have hP' : P (T.aux_sym_1880 V q ψ).dim := by
    refine h_step_30016 _ _ ?_ hP
    exact aux_sym_7472.aux_sym_6173 V T.scheme ψ hV.aux_lt_lem_893
  have h_step_27837 : (T.aux_sym_1880 V q ψ).auxDef_7325 := by
    rw [AuxNs6492.aux_iff_lem_225]
    intro x
    exact le_of_eq_of_le (aux_sym_7727 T.base T.aux_sym_535 ψ T.ideal x) (hO _)
  have h_step_35767 : AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult := hD hft
  have h_step_33038 : AuxNs2537 T.base q (T.ideal.comap ψ) T.mult :=
    aux_sym_7472.aux_sym_2201 T hV V q ψ hcomp h_step_35767
  have hD' : ∀ h_step_32010 : AlgebraicGeometry.LocallyOfFiniteType (T.aux_sym_1880 V q ψ).aux_sym_535,
      (T.aux_sym_1880 V q ψ).auxDef_9185 h_step_32010 := fun _ => h_step_33038
  have hj' : 0 < (T.aux_sym_1880 V q ψ).boundary.length := by
    simpa [AuxNs6492.comap_eq_of_scheme_lem_41] using hlen
  have aux_sym_3375 : AuxNs3978 ψ (A (T.aux_sym_1880 V q ψ)).toAuxStruct71 (A T).toAuxStruct71 :=
    hspec.of_scheme_lem_199 T hV hP h_step_50906 (hD _) hlen V q ψ hcomp aux_sym_5794 hP' h_step_27837 (hD' _) hj'
  refine ⟨aux_sym_5794, aux_sym_7472.aux_sym_4903 V T.scheme ψ _ _ aux_sym_3375 ?_ ?_⟩
  · intro i hi
    exact hspec.center_nonempty T hV hP h_step_50906 (hD _) hlen i hi
  · intro i hi x hx
    exact hcov (aux_sym_7472.aux_sym_6798 T hV (A T) i hi x hx)

theorem of_sheaf_list_lem_39
    (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (P : ℕ → Prop) (h_step_30016 : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : AuxNs588.{u}) (hspec : AuxNs6162 P 0 A B)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535, T.auxDef_9185 hft)
    (h_step_366 : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs5816 T.base T.aux_sym_535 T.ideal T.mult)
    (N : List T.scheme.IdealSheafData) (H₁ H₂ : T.scheme.IdealSheafData)
    (aux_sym_7917 : T.boundary = H₁ :: N)
    (hV₂ : (T.aux_sym_5079 (H₂ :: N)).AuxNs91)
    (hH₁ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs4589 T.base T.aux_sym_535 T.ideal T.mult H₁)
    (hH₂ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs4589 T.base T.aux_sym_535 T.ideal T.mult H₂) :
    (A T).toAuxStruct71.AuxNs202 (A (T.aux_sym_5079 (H₂ :: N))).toAuxStruct71 := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := hV.fld_2769
  have : AlgebraicGeometry.QuasiCompact T.aux_sym_535 := hV.fld_16
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hV.smooth
  have h_step_40047 : AuxNs918 T.aux_sym_535 (H₁ :: N) := by
    rw [← aux_sym_7917]; exact hV.aux_sym_2968
  have h_step_28885 : AuxNs918 T.aux_sym_535 (H₂ :: N) := hV₂.aux_sym_2968
  obtain ⟨V, ψ₁, ψ₂, hψ₁, hψ₂, hqc, h_step_674, h_step_34658, h_step_19431, h_step_32417, hidl, h_step_45267, hNN, hmax⟩ :=
    aux_sym_7472.fld_697 T.base T.scheme T.aux_sym_535 T.ideal T.mult hV.one_le_mult h_step_366 hO
      N H₁ H₂ h_step_40047 h_step_28885 hH₁ hH₂
  have : AlgebraicGeometry.Etale ψ₁ := hψ₁
  have : AlgebraicGeometry.Etale ψ₂ := hψ₂
  have : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ T.aux_sym_535) := hqc
  have h_step_54541 : ψ₂ ≫ (T.aux_sym_5079 (H₂ :: N)).aux_sym_535 = ψ₁ ≫ T.aux_sym_535 := h_step_34658.symm
  obtain ⟨h_step_5688, h_step_36572⟩ :=
    of_scheme_lem_273 aux_sym_7472 P h_step_30016 A B hspec T hV hP hO hD
      (by simp [aux_sym_7917]) V (ψ₁ ≫ T.aux_sym_535) ψ₁ hψ₁ hqc rfl h_step_19431
  obtain ⟨h_step_47052, h_step_24175⟩ :=
    of_scheme_lem_273 aux_sym_7472 P h_step_30016 A B hspec (T.aux_sym_5079 (H₂ :: N)) hV₂
      (by rw [AuxNs6492.eq_of_sheaf_list_lem_6]; exact hP) (fun x => hO x) (fun h2 => hD h2)
      (by simp [AuxNs6492.eq_of_sheaf_list_lem_34])
      V (ψ₁ ≫ T.aux_sym_535) ψ₂ hψ₂ hqc h_step_54541 h_step_32417
  have : AlgebraicGeometry.Smooth (ψ₁ ≫ T.aux_sym_535) := h_step_5688.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ T.aux_sym_535) := h_step_674
  have h_step_36485 : List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N) := by
    rw [aux_sym_7917]
    simp only [List.map_cons]
    rw [h_step_45267, hNN]
  have h_step_23329 : T.aux_sym_1880 V (ψ₁ ≫ T.aux_sym_535) ψ₁
      = (T.aux_sym_5079 (H₂ :: N)).aux_sym_1880 V (ψ₁ ≫ T.aux_sym_535) ψ₂ := by
    show AuxNs6492.mk T.base V (ψ₁ ≫ T.aux_sym_535) (T.ideal.comap ψ₁) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      = AuxNs6492.mk T.base V (ψ₁ ≫ T.aux_sym_535) (T.ideal.comap ψ₂) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N))
    rw [hidl, h_step_36485]
  have h_step_22825 : (A (T.aux_sym_1880 V (ψ₁ ≫ T.aux_sym_535) ψ₁)).toAuxStruct71
      = (A ((T.aux_sym_5079 (H₂ :: N)).aux_sym_1880 V (ψ₁ ≫ T.aux_sym_535) ψ₂)).toAuxStruct71 :=
    eq_of_scheme_sheaf_lem_159 _ _ hidl rfl h_step_36485 (congr_arg_heq A h_step_23329)
  rw [← h_step_22825] at h_step_24175
  obtain ⟨c, hc0, h_step_25531, hcle⟩ :=
    aux_sym_7472.fld_2505 T.base V (ψ₁ ≫ T.aux_sym_535) (T.ideal.comap ψ₁) T.mult hV.one_le_mult
      (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      (A (T.aux_sym_1880 V (ψ₁ ≫ T.aux_sym_535) ψ₁))
      (fun i hi => aux_sym_7472.aux_sym_9691 (T.aux_sym_1880 V (ψ₁ ≫ T.aux_sym_535) ψ₁) h_step_5688
        (A (T.aux_sym_1880 V (ψ₁ ≫ T.aux_sym_535) ψ₁)) i hi)
      (fun i hi J aux_sym_5952 => le_of_sheaf_lem_28 aux_sym_7472 (T.aux_sym_1880 V (ψ₁ ≫ T.aux_sym_535) ψ₁)
        (A (T.aux_sym_1880 V (ψ₁ ≫ T.aux_sym_535) ψ₁)) i hi J aux_sym_5952)
  refine AuxStruct71.of_sheaf_comap_lem (A T).toAuxStruct71
    (A (T.aux_sym_5079 (H₂ :: N))).toAuxStruct71 aux_sym_7472.aux_sym_7585 h_step_36572 h_step_24175 ?_ ?_ ?_ ?_ c ?_ h_step_25531 hcle
  · intro i hi x hx
    exact h_step_19431 (aux_sym_7472.aux_sym_6798 T hV (A T) i hi x hx)
  · intro i hi x hx
    exact h_step_32417 (aux_sym_7472.aux_sym_6798 (T.aux_sym_5079 (H₂ :: N)) hV₂
      (A (T.aux_sym_5079 (H₂ :: N))) i hi x hx)
  · intro i hi J aux_sym_5952
    exact le_of_sheaf_lem_28 aux_sym_7472 T (A T) i hi J (SetLike.coe_subset_coe.mpr aux_sym_5952)
  · intro i hi J aux_sym_5952
    exact le_of_sheaf_lem_28 aux_sym_7472 (T.aux_sym_5079 (H₂ :: N)) (A (T.aux_sym_5079 (H₂ :: N))) i hi J
      (SetLike.coe_subset_coe.mpr aux_sym_5952)
  · rw [hc0]
    exact comap_eq_of_scheme_sheaf_lem_20 _ _ ψ₁ ψ₂ hmax

end SchemeSheafNs30

end AuxNs6572

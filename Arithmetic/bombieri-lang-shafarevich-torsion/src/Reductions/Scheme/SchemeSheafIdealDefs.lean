import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

structure SchemeSheafListStruct3 (k : Type u) [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData)
    (H₁ H₂ : P.IdealSheafData) (pt : P) where
  W : Scheme.{u}
  f₁ : W ⟶ P
  f₂ : W ⟶ P
  w : W
  [fld_2854 : IsAffine W]
  [h_step_32706 : Etale f₁]
  [h_step_18303 : Etale f₂]
  [h_step_43053 : LocallyOfFiniteType (f₁ ≫ p)]
  fld_2644 : f₁.base w = pt
  fld_2417 : f₂.base w = pt
  comap_fld_4 : A.comap f₁ = A.comap f₂
  comap_fld_7 : H₁.comap f₁ = H₂.comap f₂
  comap_fld_8 : ∀ J ∈ N, J.comap f₁ = J.comap f₂
  comp_p : f₁ ≫ p = f₂ ≫ p
  h_step_55946 :
    (@sheafDef_2 k _ _ W (f₁ ≫ p) h_step_43053 (A.comap f₁) μ).subschemeι ≫ f₁ =
      (@sheafDef_2 k _ _ W (f₁ ≫ p) h_step_43053 (A.comap f₁) μ).subschemeι ≫ f₂

private theorem eq_of_ideal_ring_hom_lem_14 {R S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (τ : S →+* R) (h_step_47946 : τ.comp σ = RingHom.id R)
    {A B : Ideal R} (aux_sym_5060 : Ideal.map σ A = Ideal.map σ B) : A = B := by
  have h2 := congrArg (Ideal.map τ) aux_sym_5060
  rwa [Ideal.map_map, Ideal.map_map, h_step_47946, Ideal.map_id, Ideal.map_id] at h2

theorem eq_of_scheme_sheaf_lem_275 {X : Scheme.{u}} {ι : Type u} (Y : ι → Scheme.{u})
    (f : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcov : (⋃ i, Set.range ⇑(f i).base) = Set.univ)
    (I J : X.IdealSheafData) (h : ∀ i, I.comap (f i) = J.comap (f i)) : I = J := by
  have key : ∀ x : X, sheafIdealDef I x = sheafIdealDef J x := by
    intro x
    have hx : x ∈ (⋃ i, Set.range ⇑(f i).base) := by
      rw [hcov]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy⟩ := Set.mem_range.mp hi
    subst hy
    have hiso : IsIso ((f i).stalkMap y) := inferInstance
    have hinv : (inv ((f i).stalkMap y)).hom.comp ((f i).stalkMap y).hom
        = RingHom.id (X.presheaf.stalk ((f i).base y)) := by
      rw [← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id]
    have aux_sym_5060 : Ideal.map ((f i).stalkMap y).hom (sheafIdealDef I ((f i).base y))
        = Ideal.map ((f i).stalkMap y).hom (sheafIdealDef J ((f i).base y)) := by
      rw [← comap_of_scheme_sheaf_lem_79 (f i) I y, ← comap_of_scheme_sheaf_lem_79 (f i) J y, h i]
    exact eq_of_ideal_ring_hom_lem_14 _ _ hinv aux_sym_5060
  refine le_antisymm ?_ ?_
  · exact (iff_of_scheme_sheaf_lem_8 I J).mpr fun x => le_of_eq (key x)
  · exact (iff_of_scheme_sheaf_lem_8 J I).mpr fun x => le_of_eq (key x).symm

private theorem scheme_comap_eq_of_sheaf_lem_12 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    I.comap f = Scheme.Hom.ker (Limits.pullback.fst f I.subschemeι) := rfl

open CategoryTheory.Limits in
private theorem i_union_eq_of_scheme_lem {ι : Type u} (X : ι → Scheme.{u}) :
    (⋃ i, Set.range ⇑(Sigma.ι X i).base) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk X).surjective x
  have hx' : (Sigma.ι X i).base y = x := by simpa using hx
  exact Set.mem_iUnion.mpr ⟨i, ⟨y, hx'⟩⟩

private theorem eq_of_scheme_sheaf_lem_238 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p q : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] (hpq : p = q) (r : ℕ)
    (I J : X.IdealSheafData) (hIJ : I = J) :
    schemeSheafDef_58 k p r I = schemeSheafDef_58 k q r J := by
  subst hpq
  subst hIJ
  rfl

private theorem eq_of_scheme_lem_119 {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hcov : ∀ x : ↥X, ∃ i, x ∈ U i) {Q : Scheme.{u}} (a b : X ⟶ Q)
    (hab : ∀ i, (U i).ι ≫ a = (U i).ι ≫ b) : a = b := by
  have hc : ∀ x : ↥X, ∃ i, ∃ y : ↥((U i).toScheme), ((U i).ι).base y = x := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  exact Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers ι (fun i => (U i).toScheme) (fun i => (U i).ι) hc) a b
    (fun i => hab i)

open CategoryTheory.Limits in
private theorem eq_of_scheme_sheaf_lem_344 {ι : Type u} (aux_sym_7879 : ι → Scheme.{u})
    {Q : Scheme.{u}} (M : (∐ aux_sym_7879).IdealSheafData) (a b : (∐ aux_sym_7879) ⟶ Q)
    (h : ∀ i, (M.comap (Sigma.ι aux_sym_7879 i)).subschemeι ≫ Sigma.ι aux_sym_7879 i ≫ a
            = (M.comap (Sigma.ι aux_sym_7879 i)).subschemeι ≫ Sigma.ι aux_sym_7879 i ≫ b) :
    M.subschemeι ≫ a = M.subschemeι ≫ b := by
  refine eq_of_scheme_lem_119
    (fun i => M.subschemeι ⁻¹ᵁ (Sigma.ι aux_sym_7879 i).opensRange) ?_ _ _ ?_
  · intro x
    have hx : M.subschemeι.base x ∈ (⋃ i, Set.range ⇑(Sigma.ι aux_sym_7879 i).base) := by
      rw [i_union_eq_of_scheme_lem]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi⟩
  · intro i
    have hrange : Set.range ⇑((M.subschemeι ⁻¹ᵁ (Sigma.ι aux_sym_7879 i).opensRange).ι
          ≫ M.subschemeι).base ⊆ Set.range ⇑(Sigma.ι aux_sym_7879 i).base := by
      rintro y ⟨z, rfl⟩
      exact z.2
    obtain ⟨α, hα⟩ : ∃ α : (M.subschemeι ⁻¹ᵁ (Sigma.ι aux_sym_7879 i).opensRange).toScheme ⟶ aux_sym_7879 i,
        α ≫ Sigma.ι aux_sym_7879 i
          = (M.subschemeι ⁻¹ᵁ (Sigma.ι aux_sym_7879 i).opensRange).ι ≫ M.subschemeι :=
      ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ hrange⟩
    obtain ⟨β, hβ⟩ : ∃ β : (M.subschemeι ⁻¹ᵁ (Sigma.ι aux_sym_7879 i).opensRange).toScheme
          ⟶ pullback (Sigma.ι aux_sym_7879 i) M.subschemeι,
        β ≫ pullback.fst (Sigma.ι aux_sym_7879 i) M.subschemeι = α :=
      ⟨pullback.lift α ((M.subschemeι ⁻¹ᵁ (Sigma.ι aux_sym_7879 i).opensRange).ι) hα,
        pullback.lift_fst _ _ _⟩
    have aux_sym_5181 : Scheme.Hom.ker ((M.comap (Sigma.ι aux_sym_7879 i)).subschemeι)
        ≤ Scheme.Hom.ker (pullback.fst (Sigma.ι aux_sym_7879 i) M.subschemeι) := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact le_of_eq (scheme_comap_eq_of_sheaf_lem_12 (Sigma.ι aux_sym_7879 i) M)
    obtain ⟨u, hu⟩ : ∃ u : pullback (Sigma.ι aux_sym_7879 i) M.subschemeι
          ⟶ (M.comap (Sigma.ι aux_sym_7879 i)).subscheme,
        u ≫ (M.comap (Sigma.ι aux_sym_7879 i)).subschemeι
          = pullback.fst (Sigma.ι aux_sym_7879 i) M.subschemeι :=
      ⟨IsClosedImmersion.lift _ _ aux_sym_5181, IsClosedImmersion.lift_fac _ _ aux_sym_5181⟩
    have h_step_14979 : (M.subschemeι ⁻¹ᵁ (Sigma.ι aux_sym_7879 i).opensRange).ι ≫ M.subschemeι
        = (β ≫ u) ≫ ((M.comap (Sigma.ι aux_sym_7879 i)).subschemeι ≫ Sigma.ι aux_sym_7879 i) := by
      simp only [Category.assoc]
      rw [← Category.assoc u, hu, ← Category.assoc, hβ, hα]
    have e1 : ((M.subschemeι ⁻¹ᵁ (Sigma.ι aux_sym_7879 i).opensRange).ι ≫ M.subschemeι) ≫ a
        = ((M.subschemeι ⁻¹ᵁ (Sigma.ι aux_sym_7879 i).opensRange).ι ≫ M.subschemeι) ≫ b := by
      rw [h_step_14979]
      simp only [Category.assoc]
      rw [h i]
    simpa only [Category.assoc] using e1

open CategoryTheory.Limits in
private theorem scheme_comap_eq_of_sheaf_lem_4 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    {ι : Type u} [Finite ι] (aux_sym_8060 : ι → ↥P)
    (c : ∀ i, SchemeSheafListStruct3 k p A μ N H₁ H₂ (aux_sym_8060 i))
    (hcov : aux_sym_2398 A μ ⊆ ⋃ i, (Set.range ⇑(c i).f₁.base ∩ Set.range ⇑(c i).f₂.base)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_step_54781 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      aux_sym_2398 A μ ⊆ Set.range ⇑g₁.base ∧
      aux_sym_2398 A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@sheafDef_2 k _ _ V (g₁ ≫ p) h_step_54781 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@sheafDef_2 k _ _ V (g₁ ≫ p) h_step_54781 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have h_step_45073 : ∀ i, IsAffine (c i).W := fun i => (c i).fld_2854
  have h_step_24083 : ∀ i, Etale (c i).f₁ := fun i => (c i).h_step_32706
  have h_step_7608 : ∀ i, Etale (c i).f₂ := fun i => (c i).h_step_18303
  have h_step_23495 : ∀ i, LocallyOfFiniteType ((c i).f₁ ≫ p) := fun i => (c i).h_step_43053
  have h_step_36207 : ∀ i, IsOpenImmersion (Sigma.ι (fun j => (c j).W) i) := fun i => inferInstance
  have h_step_24819 : IsAffine (∐ fun i => (c i).W) := inferInstance
  have he₁ : Etale (Sigma.desc fun i => (c i).f₁) :=
    of_scheme_lem_235 (fun i => (c i).f₁) fun i => (c i).h_step_32706
  have he₂ : Etale (Sigma.desc fun i => (c i).f₂) :=
    of_scheme_lem_235 (fun i => (c i).f₂) fun i => (c i).h_step_18303
  have h_step_54781 : LocallyOfFiniteType ((Sigma.desc fun i => (c i).f₁) ≫ p) := inferInstance
  have h_step_28097 : CompactSpace ↥(∐ fun i => (c i).W) := inferInstance
  have hss : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hqc : QuasiCompact ((Sigma.desc fun i => (c i).f₁) ≫ p) := by
    apply AlgebraicGeometry.of_scheme_compact_lem
  refine ⟨∐ (fun i => (c i).W), Sigma.desc (fun i => (c i).f₁), Sigma.desc (fun i => (c i).f₂),
    he₁, he₂, hqc, h_step_54781, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Sigma.hom_ext _ _ fun i => ?_
    simp only [← Category.assoc, Sigma.ι_desc]
    exact (c i).comp_p
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.1
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₁).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.2
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₂).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · refine eq_of_scheme_sheaf_lem_275 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (i_union_eq_of_scheme_lem _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comap_fld_4
  · refine eq_of_scheme_sheaf_lem_275 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (i_union_eq_of_scheme_lem _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comap_fld_7
  · refine List.map_congr_left fun J aux_sym_5952 => ?_
    refine eq_of_scheme_sheaf_lem_275 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (i_union_eq_of_scheme_lem _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comap_fld_8 J aux_sym_5952
  · have h_step_22929 : ∀ i, (@sheafDef_2 k _ _ (∐ fun j => (c j).W)
          ((Sigma.desc fun j => (c j).f₁) ≫ p) h_step_54781
          (A.comap (Sigma.desc fun j => (c j).f₁)) μ).comap (Sigma.ι (fun j => (c j).W) i)
        = @sheafDef_2 k _ _ (c i).W ((c i).f₁ ≫ p) (h_step_23495 i) (A.comap (c i).f₁) μ := by
      intro i
      rw [eq_of_sheaf_lem_46, eq_of_sheaf_lem_46,
        ← comap_eq_of_scheme_sheaf_lem_13 k ((Sigma.desc fun j => (c j).f₁) ≫ p)
          (Sigma.ι (fun j => (c j).W) i) (μ - 1) (A.comap (Sigma.desc fun j => (c j).f₁))]
      refine eq_of_scheme_sheaf_lem_238 k _ _ ?_ (μ - 1) _ _ ?_
      · rw [← Category.assoc, Sigma.ι_desc]
      · rw [← Scheme.IdealSheafData.comap_comp, Sigma.ι_desc]
    refine eq_of_scheme_sheaf_lem_344 _ _ _ _ fun i => ?_
    rw [h_step_22929 i, Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).h_step_55946

theorem scheme_comap_eq_of_sheaf_lem_8 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (A : P.IdealSheafData) (μ : ℕ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (hloc : ∀ pt ∈ aux_sym_2398 A μ, Nonempty (SchemeSheafListStruct3 k p A μ N H₁ H₂ pt)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_step_54781 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      aux_sym_2398 A μ ⊆ Set.range ⇑g₁.base ∧
      aux_sym_2398 A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@sheafDef_2 k _ _ V (g₁ ≫ p) h_step_54781 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@sheafDef_2 k _ _ V (g₁ ≫ p) h_step_54781 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_step_17893 : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_step_48520 : CompactSpace ↥P := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  have hcomp : IsCompact (aux_sym_2398 A μ) := (of_scheme_sheaf_lem_9 k p A μ).isCompact
  have c : ∀ x : ↥(aux_sym_2398 A μ), SchemeSheafListStruct3 k p A μ N H₁ H₂ x.1 :=
    fun x => Classical.choice (hloc x.1 x.2)
  have hopen : ∀ x : ↥(aux_sym_2398 A μ),
      IsOpen (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro x
    have := (c x).h_step_32706
    have := (c x).h_step_18303
    exact (c x).f₁.isOpenMap.isOpen_range.inter (c x).f₂.isOpenMap.isOpen_range
  have h_step_45345 : aux_sym_2398 A μ ⊆ ⋃ x : ↥(aux_sym_2398 A μ),
      (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).fld_2644⟩,
      ⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).fld_2417⟩⟩⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover
    (fun x : ↥(aux_sym_2398 A μ) => Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base)
    hopen h_step_45345
  refine scheme_comap_eq_of_sheaf_lem_4 p A μ N H₁ H₂
    (fun i : {x : ↥(aux_sym_2398 A μ) // x ∈ T} => (i.1 : ↥P)) (fun i => c i.1) ?_
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨h_step_14262, hmem⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨x, h_step_14262⟩, hmem⟩

end AuxNs6572

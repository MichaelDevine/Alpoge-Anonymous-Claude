import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

structure IdealSchemeStruct (k : Type u) [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData)
    (H₁ H₂ : P.IdealSheafData) (pt : P) where
  W : Scheme.{u}
  f₁ : W ⟶ P
  f₂ : W ⟶ P
  w : W
  [prop_fld_2292 : IsAffine W]
  [val_fld_3976 : Etale f₁]
  [val_fld_2322 : Etale f₂]
  [val_fld_5250 : LocallyOfFiniteType (f₁ ≫ p)]
  val_fld_5990 : f₁.base w = pt
  val_fld_5488 : f₂.base w = pt
  val_fld_4638 : A.comap f₁ = A.comap f₂
  val_fld_5718 : H₁.comap f₁ = H₂.comap f₂
  prop_fld_2076 : ∀ J ∈ N, J.comap f₁ = J.comap f₂
  comp_p : f₁ ≫ p = f₂ ≫ p
  val_fld_6732 :
    (@idealIdealDef_2 k _ _ W (f₁ ≫ p) val_fld_5250 (A.comap f₁) μ).subschemeι ≫ f₁ =
      (@idealIdealDef_2 k _ _ W (f₁ ≫ p) val_fld_5250 (A.comap f₁) μ).subschemeι ≫ f₂

private theorem schemes_curves_eq_of_ideal_lem_292 {R S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (τ : S →+* R) (h_step_hyp_54162 : τ.comp σ = RingHom.id R)
    {A B : Ideal R} (mvpoly_poly_coeff_eq_lem_106 : Ideal.map σ A = Ideal.map σ B) : A = B := by
  have h2 := congrArg (Ideal.map τ) mvpoly_poly_coeff_eq_lem_106
  rwa [Ideal.map_map, Ideal.map_map, h_step_hyp_54162, Ideal.map_id, Ideal.map_id] at h2

theorem schemes_curves_eq_of_ideal_scheme_lem_800 {X : Scheme.{u}} {ι : Type u} (Y : ι → Scheme.{u})
    (f : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcov : (⋃ i, Set.range ⇑(f i).base) = Set.univ)
    (I J : X.IdealSheafData) (h : ∀ i, I.comap (f i) = J.comap (f i)) : I = J := by
  have key : ∀ x : X, IsIdealPrimeAbsExistsPred4 I x = IsIdealPrimeAbsExistsPred4 J x := by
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
    have mvpoly_poly_coeff_eq_lem_106 : Ideal.map ((f i).stalkMap y).hom (IsIdealPrimeAbsExistsPred4 I ((f i).base y))
        = Ideal.map ((f i).stalkMap y).hom (IsIdealPrimeAbsExistsPred4 J ((f i).base y)) := by
      rw [← schemes_curves_eq_of_ideal_scheme_lem_734 (f i) I y, ← schemes_curves_eq_of_ideal_scheme_lem_734 (f i) J y, h i]
    exact schemes_curves_eq_of_ideal_lem_292 _ _ hinv mvpoly_poly_coeff_eq_lem_106
  refine le_antisymm ?_ ?_
  · exact (schemes_curves_le_of_ideal_scheme_lem_28 I J).mpr fun x => le_of_eq (key x)
  · exact (schemes_curves_le_of_ideal_scheme_lem_28 J I).mpr fun x => le_of_eq (key x).symm

private theorem scheme_eq_of_ideal_lem_48 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    I.comap f = Scheme.Hom.ker (Limits.pullback.fst f I.subschemeι) := rfl

open CategoryTheory.Limits in
private theorem schemes_curves_eq_of_scheme_lem_154 {ι : Type u} (X : ι → Scheme.{u}) :
    (⋃ i, Set.range ⇑(Sigma.ι X i).base) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk X).surjective x
  have hx' : (Sigma.ι X i).base y = x := by simpa using hx
  exact Set.mem_iUnion.mpr ⟨i, ⟨y, hx'⟩⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_696 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p q : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] (hpq : p = q) (r : ℕ)
    (I J : X.IdealSheafData) (hIJ : I = J) :
    idealAbsDef_28 k p r I = idealAbsDef_28 k q r J := by
  subst hpq
  subst hIJ
  rfl

private theorem schemes_curves_eq_of_scheme_lem_248 {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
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
private theorem schemes_curves_eq_of_ideal_scheme_lem_996 {ι : Type u} (CoreArithmeticNs2910 : ι → Scheme.{u})
    {Q : Scheme.{u}} (M : (∐ CoreArithmeticNs2910).IdealSheafData) (a b : (∐ CoreArithmeticNs2910) ⟶ Q)
    (h : ∀ i, (M.comap (Sigma.ι CoreArithmeticNs2910 i)).subschemeι ≫ Sigma.ι CoreArithmeticNs2910 i ≫ a
            = (M.comap (Sigma.ι CoreArithmeticNs2910 i)).subschemeι ≫ Sigma.ι CoreArithmeticNs2910 i ≫ b) :
    M.subschemeι ≫ a = M.subschemeι ≫ b := by
  refine schemes_curves_eq_of_scheme_lem_248
    (fun i => M.subschemeι ⁻¹ᵁ (Sigma.ι CoreArithmeticNs2910 i).opensRange) ?_ _ _ ?_
  · intro x
    have hx : M.subschemeι.base x ∈ (⋃ i, Set.range ⇑(Sigma.ι CoreArithmeticNs2910 i).base) := by
      rw [schemes_curves_eq_of_scheme_lem_154]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi⟩
  · intro i
    have hrange : Set.range ⇑((M.subschemeι ⁻¹ᵁ (Sigma.ι CoreArithmeticNs2910 i).opensRange).ι
          ≫ M.subschemeι).base ⊆ Set.range ⇑(Sigma.ι CoreArithmeticNs2910 i).base := by
      rintro y ⟨z, rfl⟩
      exact z.2
    obtain ⟨α, hα⟩ : ∃ α : (M.subschemeι ⁻¹ᵁ (Sigma.ι CoreArithmeticNs2910 i).opensRange).toScheme ⟶ CoreArithmeticNs2910 i,
        α ≫ Sigma.ι CoreArithmeticNs2910 i
          = (M.subschemeι ⁻¹ᵁ (Sigma.ι CoreArithmeticNs2910 i).opensRange).ι ≫ M.subschemeι :=
      ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ hrange⟩
    obtain ⟨β, hβ⟩ : ∃ β : (M.subschemeι ⁻¹ᵁ (Sigma.ι CoreArithmeticNs2910 i).opensRange).toScheme
          ⟶ pullback (Sigma.ι CoreArithmeticNs2910 i) M.subschemeι,
        β ≫ pullback.fst (Sigma.ι CoreArithmeticNs2910 i) M.subschemeι = α :=
      ⟨pullback.lift α ((M.subschemeι ⁻¹ᵁ (Sigma.ι CoreArithmeticNs2910 i).opensRange).ι) hα,
        pullback.lift_fst _ _ _⟩
    have det_exists_lem_30 : Scheme.Hom.ker ((M.comap (Sigma.ι CoreArithmeticNs2910 i)).subschemeι)
        ≤ Scheme.Hom.ker (pullback.fst (Sigma.ι CoreArithmeticNs2910 i) M.subschemeι) := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact le_of_eq (scheme_eq_of_ideal_lem_48 (Sigma.ι CoreArithmeticNs2910 i) M)
    obtain ⟨u, hu⟩ : ∃ u : pullback (Sigma.ι CoreArithmeticNs2910 i) M.subschemeι
          ⟶ (M.comap (Sigma.ι CoreArithmeticNs2910 i)).subscheme,
        u ≫ (M.comap (Sigma.ι CoreArithmeticNs2910 i)).subschemeι
          = pullback.fst (Sigma.ι CoreArithmeticNs2910 i) M.subschemeι :=
      ⟨IsClosedImmersion.lift _ _ det_exists_lem_30, IsClosedImmersion.lift_fac _ _ det_exists_lem_30⟩
    have h_step_hyp_16994 : (M.subschemeι ⁻¹ᵁ (Sigma.ι CoreArithmeticNs2910 i).opensRange).ι ≫ M.subschemeι
        = (β ≫ u) ≫ ((M.comap (Sigma.ι CoreArithmeticNs2910 i)).subschemeι ≫ Sigma.ι CoreArithmeticNs2910 i) := by
      simp only [Category.assoc]
      rw [← Category.assoc u, hu, ← Category.assoc, hβ, hα]
    have e1 : ((M.subschemeι ⁻¹ᵁ (Sigma.ι CoreArithmeticNs2910 i).opensRange).ι ≫ M.subschemeι) ≫ a
        = ((M.subschemeι ⁻¹ᵁ (Sigma.ι CoreArithmeticNs2910 i).opensRange).ι ≫ M.subschemeι) ≫ b := by
      rw [h_step_hyp_16994]
      simp only [Category.assoc]
      rw [h i]
    simpa only [Category.assoc] using e1

open CategoryTheory.Limits in
private theorem scheme_exists_of_ideal_lem_4 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    {ι : Type u} [Finite ι] (matrix_linear_nonempty_lem_12 : ι → ↥P)
    (c : ∀ i, IdealSchemeStruct k p A μ N H₁ H₂ (matrix_linear_nonempty_lem_12 i))
    (hcov : IsIdealAbsIdealIffPred2 A μ ⊆ ⋃ i, (Set.range ⇑(c i).f₁.base ∩ Set.range ⇑(c i).f₂.base)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_finite_hyp_222 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      IsIdealAbsIdealIffPred2 A μ ⊆ Set.range ⇑g₁.base ∧
      IsIdealAbsIdealIffPred2 A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@idealIdealDef_2 k _ _ V (g₁ ≫ p) h_finite_hyp_222 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@idealIdealDef_2 k _ _ V (g₁ ≫ p) h_finite_hyp_222 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have h_step_hyp_50912 : ∀ i, IsAffine (c i).W := fun i => (c i).prop_fld_2292
  have h_step_hyp_27232 : ∀ i, Etale (c i).f₁ := fun i => (c i).val_fld_3976
  have h_step_hyp_8652 : ∀ i, Etale (c i).f₂ := fun i => (c i).val_fld_2322
  have h_finite_hyp_84 : ∀ i, LocallyOfFiniteType ((c i).f₁ ≫ p) := fun i => (c i).val_fld_5250
  have h_step_hyp_40996 : ∀ i, IsOpenImmersion (Sigma.ι (fun j => (c j).W) i) := fun i => inferInstance
  have h_step_hyp_28078 : IsAffine (∐ fun i => (c i).W) := inferInstance
  have he₁ : Etale (Sigma.desc fun i => (c i).f₁) :=
    schemes_curves_prop_of_scheme_lem_392 (fun i => (c i).f₁) fun i => (c i).val_fld_3976
  have he₂ : Etale (Sigma.desc fun i => (c i).f₂) :=
    schemes_curves_prop_of_scheme_lem_392 (fun i => (c i).f₂) fun i => (c i).val_fld_2322
  have h_finite_hyp_222 : LocallyOfFiniteType ((Sigma.desc fun i => (c i).f₁) ≫ p) := inferInstance
  have h_step_hyp_31854 : CompactSpace ↥(∐ fun i => (c i).W) := inferInstance
  have hss : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hqc : QuasiCompact ((Sigma.desc fun i => (c i).f₁) ≫ p) := by
    apply AlgebraicGeometry.schemes_curves_prop_of_scheme_lem_338
  refine ⟨∐ (fun i => (c i).W), Sigma.desc (fun i => (c i).f₁), Sigma.desc (fun i => (c i).f₂),
    he₁, he₂, hqc, h_finite_hyp_222, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · refine schemes_curves_eq_of_ideal_scheme_lem_800 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (schemes_curves_eq_of_scheme_lem_154 _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).val_fld_4638
  · refine schemes_curves_eq_of_ideal_scheme_lem_800 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (schemes_curves_eq_of_scheme_lem_154 _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).val_fld_5718
  · refine List.map_congr_left fun J matrix_eq_zero_lem_168 => ?_
    refine schemes_curves_eq_of_ideal_scheme_lem_800 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (schemes_curves_eq_of_scheme_lem_154 _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).prop_fld_2076 J matrix_eq_zero_lem_168
  · have h_ne_zero_hyp_806 : ∀ i, (@idealIdealDef_2 k _ _ (∐ fun j => (c j).W)
          ((Sigma.desc fun j => (c j).f₁) ≫ p) h_finite_hyp_222
          (A.comap (Sigma.desc fun j => (c j).f₁)) μ).comap (Sigma.ι (fun j => (c j).W) i)
        = @idealIdealDef_2 k _ _ (c i).W ((c i).f₁ ≫ p) (h_finite_hyp_84 i) (A.comap (c i).f₁) μ := by
      intro i
      rw [schemes_curves_eq_of_ideal_lem_392, schemes_curves_eq_of_ideal_lem_392,
        ← schemes_curves_eq_of_ideal_scheme_lem_64 k ((Sigma.desc fun j => (c j).f₁) ≫ p)
          (Sigma.ι (fun j => (c j).W) i) (μ - 1) (A.comap (Sigma.desc fun j => (c j).f₁))]
      refine schemes_curves_eq_of_ideal_scheme_lem_696 k _ _ ?_ (μ - 1) _ _ ?_
      · rw [← Category.assoc, Sigma.ι_desc]
      · rw [← Scheme.IdealSheafData.comap_comp, Sigma.ι_desc]
    refine schemes_curves_eq_of_ideal_scheme_lem_996 _ _ _ _ fun i => ?_
    rw [h_ne_zero_hyp_806 i, Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).val_fld_6732

theorem scheme_exists_of_ideal_lem_10 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (A : P.IdealSheafData) (μ : ℕ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (hloc : ∀ pt ∈ IsIdealAbsIdealIffPred2 A μ, Nonempty (IdealSchemeStruct k p A μ N H₁ H₂ pt)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_finite_hyp_222 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      IsIdealAbsIdealIffPred2 A μ ⊆ Set.range ⇑g₁.base ∧
      IsIdealAbsIdealIffPred2 A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@idealIdealDef_2 k _ _ V (g₁ ≫ p) h_finite_hyp_222 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@idealIdealDef_2 k _ _ V (g₁ ≫ p) h_finite_hyp_222 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_step_hyp_20232 : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_step_hyp_54798 : CompactSpace ↥P := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  have hcomp : IsCompact (IsIdealAbsIdealIffPred2 A μ) := (closed_prop_of_ideal_scheme_lem k p A μ).isCompact
  have c : ∀ x : ↥(IsIdealAbsIdealIffPred2 A μ), IdealSchemeStruct k p A μ N H₁ H₂ x.1 :=
    fun x => Classical.choice (hloc x.1 x.2)
  have hopen : ∀ x : ↥(IsIdealAbsIdealIffPred2 A μ),
      IsOpen (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro x
    have := (c x).val_fld_3976
    have := (c x).val_fld_2322
    exact (c x).f₁.isOpenMap.isOpen_range.inter (c x).f₂.isOpenMap.isOpen_range
  have h_step_hyp_51202 : IsIdealAbsIdealIffPred2 A μ ⊆ ⋃ x : ↥(IsIdealAbsIdealIffPred2 A μ),
      (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).val_fld_5990⟩,
      ⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).val_fld_5488⟩⟩⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover
    (fun x : ↥(IsIdealAbsIdealIffPred2 A μ) => Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base)
    hopen h_step_hyp_51202
  refine scheme_exists_of_ideal_lem_4 p A μ N H₁ H₂
    (fun i : {x : ↥(IsIdealAbsIdealIffPred2 A μ) // x ∈ T} => (i.1 : ↥P)) (fun i => c i.1) ?_
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨h_step_hyp_16180, hmem⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨x, h_step_hyp_16180⟩, hmem⟩

end SchemesCurvesNs936

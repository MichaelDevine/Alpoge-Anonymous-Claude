import Proofs.SchemesCurves.SemiabelianSpec

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace SchemesCurvesNs848

variable {k : Type} [Field k]

lemma mvpolyPolyDef_6 {G₀ G : ArtinGaloisStruct584 k} (j : G₀ ⟶ G) [IsOpenImmersion j.hom.hom.left]
    {Z : Over (Spec (.of k))} (g : Z ⟶ G.X)
    (hg : Set.range g.left.base ⊆ Set.range j.hom.hom.left.base) :
    ∃ h : Z ⟶ G₀.X, h ≫ j.hom.hom = g := by
  refine ⟨Over.homMk (IsOpenImmersion.lift j.hom.hom.left g.left hg) ?_, ?_⟩
  · rw [← Over.w j.hom.hom, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w g]
  · ext1
    simp [IsOpenImmersion.lift_fac]

lemma artin_galois_eq_lem_84 {G₀ G : ArtinGaloisStruct584 k} (j : G₀ ⟶ G) {Z : Over (Spec (.of k))}
    (h : Z ⟶ G₀.X) (z : Z.left) : (h ≫ j.hom.hom).left.base z ∈ Set.range j.hom.hom.left.base :=
  ⟨h.left.base z, rfl⟩

end SchemesCurvesNs848

theorem schemes_curves_eq_lem_3764 : SchemesCurvesStruct242 := by
  intro k _ G₀ G _ j n hft hj h_step_hyp_50694 Ω _ _
  have : LocallyOfFiniteType G.X.hom := hft.1
  have : QuasiCompact G.X.hom := hft.2
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  let Y : Over (Spec (.of k)) :=
    Over.mk (pullback.snd G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
  let artinGaloisDef_670 : Y ⟶ G.X :=
    Over.homMk (pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
      pullback.condition
  let sY : Y ⟶ spec k Ω :=
    Over.homMk (pullback.snd G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) rfl
  let U := Set.range j.hom.hom.left.base
  have hU : IsOpen U := j.hom.hom.left.isOpenEmbedding.isOpen_range
  let W : (spec k Ω ⟶ G.X) → Set Y.left := fun P => (artinGaloisDef_670 * (sY ≫ P)⁻¹).left.base ⁻¹' U
  have hW : ∀ P, IsOpen (W P) := fun P => hU.preimage (artinGaloisDef_670 * (sY ≫ P)⁻¹).left.base.hom.continuous
  have ideal_mem_lem_130 : ∀ P : spec k Ω ⟶ G.X, ∃ y, y ∈ W P := by
    intro P
    let artinGaloisDef_1286 : spec k Ω ⟶ Y := Over.homMk (pullback.lift P.left (𝟙 _) (by simp))
      (by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
        rw [pullback.lift_snd_assoc, Category.id_comp]
        rfl)
    have h1 : artinGaloisDef_1286 ≫ artinGaloisDef_670 = P := by
      ext1
      exact pullback.lift_fst _ _ _
    have h2 : artinGaloisDef_1286 ≫ sY = 𝟙 _ := by
      ext1
      exact pullback.lift_snd _ _ _
    have h3 : artinGaloisDef_1286 ≫ (artinGaloisDef_670 * (sY ≫ P)⁻¹) = (1 : _ ⟶ G₀.X) ≫ j.hom.hom := by
      rw [MonObj.one_comp, comp_mul, GrpObj.comp_inv, h1, ← Category.assoc, h2, Category.id_comp,
        mul_inv_cancel]
    obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
    refine ⟨artinGaloisDef_1286.left.base x, ?_⟩
    show (artinGaloisDef_1286 ≫ (artinGaloisDef_670 * (sY ≫ P)⁻¹)).left.base x ∈ U
    rw [h3]
    exact SchemesCurvesNs848.artin_galois_eq_lem_84 j _ _
  have h_step_hyp_35970 : ∀ (P Q : spec k Ω ⟶ G.X) y, y ∈ W P → y ∈ W Q →
      ∃ h : spec k Ω ⟶ G₀.X, h ≫ j.hom.hom = P * Q⁻¹ := by
    intro P Q y hP hQ
    let Z : Over (Spec (.of k)) := Over.mk (Y.left.fromSpecResidueField y ≫ Y.hom)
    let t : Z ⟶ Y := Over.homMk (Y.left.fromSpecResidueField y) rfl
    have key : ∀ R : spec k Ω ⟶ G.X, y ∈ W R → ∃ a : Z ⟶ G₀.X,
        a ≫ j.hom.hom = t ≫ (artinGaloisDef_670 * (sY ≫ R)⁻¹) := by
      intro R hR
      apply SchemesCurvesNs848.mvpolyPolyDef_6
      rintro _ ⟨z, rfl⟩
      have hz : (t.left.base z) = y := by
        rw [← Set.mem_singleton_iff, ← Scheme.range_fromSpecResidueField]
        exact ⟨z, rfl⟩
      show (artinGaloisDef_670 * (sY ≫ R)⁻¹).left.base (t.left.base z) ∈ U
      rw [hz]
      exact hR
    obtain ⟨a, ha⟩ := key P hP
    obtain ⟨b, hb⟩ := key Q hQ
    have hab : (a⁻¹ * b) ≫ j.hom.hom = (t ≫ sY) ≫ (P * Q⁻¹) := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, ha, hb]
      simp only [comp_mul, GrpObj.comp_inv, Category.assoc]
      group
    apply SchemesCurvesNs848.mvpolyPolyDef_6
    rintro _ ⟨x, rfl⟩
    obtain ⟨z⟩ : Nonempty (Spec (Y.left.residueField y)) := inferInstance
    have hx : (t ≫ sY).left.base z = x := Subsingleton.elim (α := Spec (.of Ω)) _ _
    rw [← hx]
    show ((t ≫ sY) ≫ (P * Q⁻¹)).left.base z ∈ _
    rw [← hab]
    exact SchemesCurvesNs848.artin_galois_eq_lem_84 j _ _
  have h1 : IsLocallyNoetherian Y.left := by dsimp [Y]; infer_instance
  have h2 : CompactSpace Y.left := by dsimp [Y]; infer_instance
  have : IsNoetherian Y.left := { toIsLocallyNoetherian := h1, toCompactSpace := h2 }
  have hgen : ∀ C ∈ irreducibleComponents Y.left, ∃ e, IsGenericPoint e C := fun C hC =>
    QuasiSober.sober hC.1
      (isClosed_of_mem_irreducibleComponents C hC)
  choose gp hgp using hgen
  have hcomp : (irreducibleComponents Y.left).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hcover : {P : spec k Ω ⟶ G.X | P ^ n = 1} ⊆
      ⋃ (C) (hC : C ∈ irreducibleComponents Y.left), {P | P ^ n = 1 ∧ gp C hC ∈ W P} := by
    intro P hP
    obtain ⟨y, hy⟩ := ideal_mem_lem_130 P
    obtain ⟨C, hC, h_step_hyp_36306⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y}
      isIrreducible_singleton
    exact Set.mem_iUnion₂.2 ⟨C, hC, hP, ((hgp C hC).specializes (h_step_hyp_36306 rfl)).mem_open (hW P) hy⟩
  refine (hcomp.biUnion' fun C hC => ?_).subset hcover
  rcases Set.eq_empty_or_nonempty {P : spec k Ω ⟶ G.X | P ^ n = 1 ∧ gp C hC ∈ W P} with
    hE | ⟨Q, h_nat_deg_hyp_20, hQ⟩
  · rw [hE]
    exact Set.finite_empty
  refine ((h_step_hyp_50694 Ω).image fun R => R ≫ j.hom.hom * Q).subset ?_
  rintro P ⟨h_mem_hyp_3346, hP⟩
  obtain ⟨h, hh⟩ := h_step_hyp_35970 P Q _ hP hQ
  refine ⟨h, ?_, by simp only [hh, inv_mul_cancel_right]⟩
  show h ^ n = 1
  apply (cancel_mono j.hom.hom).1
  rw [MonObj.pow_comp, hh, MonObj.one_comp, mul_pow, inv_pow, h_mem_hyp_3346, h_nat_deg_hyp_20, inv_one, _root_.mul_one]

end Arithmetic2.AbelianHeights.Semiabelian

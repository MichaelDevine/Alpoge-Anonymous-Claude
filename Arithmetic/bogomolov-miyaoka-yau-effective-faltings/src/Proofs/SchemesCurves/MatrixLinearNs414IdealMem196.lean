import Proofs.SchemesCurves.HyperbolicHyperbolicFinite
import Proofs.MatrixLinear.MatrixLinearNs414MatrixLinear1988

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.MatrixLinearNs414

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K)

lemma ideal_mem_lem_196 {v : K} (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_288 Y) : v ∈ submoduleDef_288 Y ^ 1 := by
  rwa [pow_one]

lemma ideal_mem_lem_172 {w : K} (hw : w ∈ submoduleDef_288 Y) (h : w ∈ submoduleDef_288 Y ^ 1) :
    DirectSum.of (fun d => ↥(submoduleDef_288 Y ^ d)) 1 ⟨w, h⟩ ∈
      Ideal.span (Set.range (artinGaloisDef_50 Y)) := by
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Ideal.subset_span ⟨i, rfl⟩
  | zero =>
    rw [show (⟨0, h⟩ : ↥(submoduleDef_288 Y ^ 1)) = 0 from rfl, map_zero]
    exact zero_mem _
  | add x y hx hy h1 h2 =>
    rw [show (⟨x + y, h⟩ : ↥(submoduleDef_288 Y ^ 1)) =
      ⟨x, ideal_mem_lem_196 Y hx⟩ + ⟨y, ideal_mem_lem_196 Y hy⟩ from rfl, map_add]
    exact add_mem (h1 _) (h2 _)
  | smul c x hx h1 =>
    rw [show (⟨c • x, h⟩ : ↥(submoduleDef_288 Y ^ 1)) = c • ⟨x, ideal_mem_lem_196 Y hx⟩ from rfl,
      ← DirectSum.lof_eq_of k, LinearMap.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h1 _)

lemma schemes_curves_mem_lem_302 {n : ℕ} {v : K} (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_288 Y ^ n * submoduleDef_288 Y) :
    v ∈ submoduleDef_288 Y ^ (n + 1) := by
  rwa [pow_succ]

lemma ideal_mem_lem_104 (n : ℕ) {v : K} (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_288 Y ^ (n + 1)) :
    DirectSum.of (fun d => ↥(submoduleDef_288 Y ^ d)) (n + 1) ⟨v, core_arithmetic_eq_lem_15176⟩ ∈
      Ideal.span (Set.range (artinGaloisDef_50 Y)) := by
  have hv' : v ∈ submoduleDef_288 Y ^ n * submoduleDef_288 Y := by rwa [← pow_succ]
  refine Submodule.mul_induction_on' (C := fun v core_arithmetic_eq_lem_15176 =>
    DirectSum.of (fun d => ↥(submoduleDef_288 Y ^ d)) (n + 1) ⟨v, schemes_curves_mem_lem_302 Y core_arithmetic_eq_lem_15176⟩ ∈
      Ideal.span (Set.range (artinGaloisDef_50 Y))) ?_ ?_ hv'
  · intro u hu w hw
    have e : DirectSum.of (fun d => ↥(submoduleDef_288 Y ^ d)) (n + 1)
        ⟨u * w, schemes_curves_mem_lem_302 Y (Submodule.mul_mem_mul hu hw)⟩ =
        DirectSum.of _ n ⟨u, hu⟩ * DirectSum.of _ 1 ⟨w, ideal_mem_lem_196 Y hw⟩ := by
      rw [DirectSum.of_mul_of]
      rfl
    rw [e]
    exact Ideal.mul_mem_left _ _ (ideal_mem_lem_172 Y hw _)
  · intro x hx y hy h1 h2
    rw [show (⟨x + y, schemes_curves_mem_lem_302 Y (add_mem hx hy)⟩ : ↥(submoduleDef_288 Y ^ (n + 1))) =
      ⟨x, schemes_curves_mem_lem_302 Y hx⟩ + ⟨y, schemes_curves_mem_lem_302 Y hy⟩ from rfl, map_add]
    exact add_mem h1 h2

lemma ideal_le_lem :
    (HomogeneousIdeal.irrelevant (submoduleDef_10 Y)).toIdeal ≤ Ideal.span (Set.range (artinGaloisDef_50 Y)) := by
  classical
  intro a ha
  have ha' := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha
  rw [GradedRing.proj_apply] at ha'
  rw [← DirectSum.sum_support_decompose (submoduleDef_10 Y) a]
  refine Ideal.sum_mem _ fun i _ => ?_
  cases i with
  | zero => rw [ha']; exact zero_mem _
  | succ n =>
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_exists_lem_1022 Y (DirectSum.decompose (submoduleDef_10 Y) a (n + 1)).2
    rw [core_arithmetic_eq_lem_15176]
    exact ideal_mem_lem_104 Y n v.2

def schemesCurvesDef_422 : Proj (submoduleDef_10 Y) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (submoduleDef_10 Y) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (submoduleDef_10 Y 0)))

def schemesCurvesDef_182 (b : Fin (Y.M + 1)) : Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ Proj (submoduleDef_10 Y) :=
  Spec.map (CommRingCat.ofHom (bijDef_20 Y b).toRingHom) ≫
    Proj.awayι (submoduleDef_10 Y) (artinGaloisDef_50 Y b) (matrix_linear_mem_lem_1166 Y b) one_pos

instance (b : Fin (Y.M + 1)) : IsIso (Spec.map (CommRingCat.ofHom (bijDef_20 Y b).toRingHom)) := by
  have : IsIso (CommRingCat.ofHom (bijDef_20 Y b).toRingHom) :=
    (bijDef_20 Y b).toCommRingCatIso.isIso_hom
  infer_instance

lemma schemes_curves_eq_lem_2894 {f : SubmoduleStruct Y} (h0 : value_2 Y f ≠ 0) (a : submoduleDef_10 Y 0) :
    matrixLinearDef_18 Y h0 (fromZeroRingHom (submoduleDef_10 Y) _ a) = value_2 Y a := by
  rw [matrixLinearDef_18, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have : (fromZeroRingHom (submoduleDef_10 Y) (Submonoid.powers f) a).val =
      algebraMap (SubmoduleStruct Y) (Localization.Away f) a := by
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  rw [this, IsLocalization.lift_eq]
  rfl

lemma schemes_curves_eq_lem_2620 (b : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ schemesCurvesDef_182 Y b =
      Spec.map (CommRingCat.ofHom (matrixLinearDef_1256 Y b)) ≫
        Proj.awayι (submoduleDef_10 Y) (artinGaloisDef_50 Y b) (matrix_linear_mem_lem_1166 Y b) one_pos := by
  rw [schemesCurvesDef_182, ← Category.assoc, ← Spec.map_comp]
  rfl

lemma schemes_curves_ne_zero_lem_96 (b c : Fin (Y.M + 1)) : value_2 Y (artinGaloisDef_50 Y b * artinGaloisDef_50 Y c) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero (matrix_linear_ne_zero_lem_68 Y b) (matrix_linear_ne_zero_lem_68 Y c)

lemma schemes_curves_eq_lem_4074 (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (matrixLinearDef_1256 Y b)) ≫
        Proj.awayι (submoduleDef_10 Y) (artinGaloisDef_50 Y b) (matrix_linear_mem_lem_1166 Y b) one_pos =
      Spec.map (CommRingCat.ofHom (matrixLinearDef_1256 Y c)) ≫
        Proj.awayι (submoduleDef_10 Y) (artinGaloisDef_50 Y c) (matrix_linear_mem_lem_1166 Y c) one_pos := by
  have e1 := matrix_linear_eq_lem_6214 Y (matrix_linear_mem_lem_1166 Y b) (matrix_linear_mem_lem_1166 Y c) rfl (matrix_linear_ne_zero_lem_68 Y b)
    (schemes_curves_ne_zero_lem_96 Y b c)
  have e2 := matrix_linear_eq_lem_6214 Y (matrix_linear_mem_lem_1166 Y c) (matrix_linear_mem_lem_1166 Y b) (mul_comm _ _)
    (matrix_linear_ne_zero_lem_68 Y c)
    (schemes_curves_ne_zero_lem_96 Y b c)
  rw [show matrixLinearDef_1256 Y b = _ from e1.symm, show matrixLinearDef_1256 Y c = _ from e2.symm,
    CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

lemma schemes_curves_eq_lem_1480 (b c : Fin (Y.M + 1)) :
    bijDef_20 Y b (Away.isLocalizationElem (matrix_linear_mem_lem_1166 Y b) (matrix_linear_mem_lem_1166 Y c)) =
      ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ := by
  apply Subtype.ext
  rw [matrix_linear_eq_lem_6888, matrix_linear_eq_lem_2408]
  simp

theorem schemes_curves_eq_lem_1610 : ArtinGaloisNs766 Y (schemesCurvesDef_422 Y) := by
  refine ⟨schemesCurvesDef_182 Y, Spec.map (CommRingCat.ofHom (matrixLinearDef_1256 Y 0)) ≫
    Proj.awayι (submoduleDef_10 Y) (artinGaloisDef_50 Y 0) (matrix_linear_mem_lem_1166 Y 0) one_pos, fun b => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [schemesCurvesDef_182]
    infer_instance
  · rw [schemesCurvesDef_182, schemesCurvesDef_422, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    ext r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, matrix_linear_eq_lem_6888, schemes_curves_eq_lem_2894, Subalgebra.coe_algebraMap]
    rw [SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]
  · rw [schemes_curves_eq_lem_2620, schemes_curves_eq_lem_4074 Y b 0]
  · intro z
    have hz : z ∈ ⨆ b, Proj.basicOpen (submoduleDef_10 Y) (artinGaloisDef_50 Y b) := by
      rw [Proj.iSup_basicOpen_eq_top _ _ (ideal_le_lem Y)]
      trivial
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    rw [← Proj.opensRange_awayι _ _ (matrix_linear_mem_lem_1166 Y b) one_pos] at hb
    obtain ⟨p, rfl⟩ := hb
    obtain ⟨q, rfl⟩ :=
      (Spec.map (CommRingCat.ofHom (bijDef_20 Y b).toRingHom)).homeomorph.surjective p
    exact ⟨b, q, rfl⟩
  · intro b c q
    have hr : Set.range (schemesCurvesDef_182 Y c).base =
        (Proj.basicOpen (submoduleDef_10 Y) (artinGaloisDef_50 Y c) : Set (Proj (submoduleDef_10 Y))) := by
      ext y
      constructor
      · rintro ⟨q', rfl⟩
        rw [← Proj.opensRange_awayι _ _ (matrix_linear_mem_lem_1166 Y c) one_pos]
        exact ⟨_, rfl⟩
      · intro hy
        rw [← Proj.opensRange_awayι _ _ (matrix_linear_mem_lem_1166 Y c) one_pos] at hy
        obtain ⟨p, rfl⟩ := hy
        obtain ⟨q', rfl⟩ :=
          (Spec.map (CommRingCat.ofHom (bijDef_20 Y c).toRingHom)).homeomorph.surjective p
        exact ⟨q', rfl⟩
    have key := SetLike.ext_iff.mp (Proj.awayι_preimage_basicOpen (submoduleDef_10 Y) (matrix_linear_mem_lem_1166 Y b) one_pos
      (matrix_linear_mem_lem_1166 Y c) one_pos) ((Spec.map (CommRingCat.ofHom (bijDef_20 Y b).toRingHom)).base q)
    change (schemesCurvesDef_182 Y b).base q ∈ Set.range (schemesCurvesDef_182 Y c).base ↔ _
    rw [hr, ← schemes_curves_eq_lem_1480]
    exact key.trans ((PrimeSpectrum.mem_basicOpen _ _).trans Iff.rfl)

end Arithmetic2.Hyperbolic.MatrixLinearNs414

namespace Arithmetic2.Hyperbolic

theorem schemes_curves_eq_lem_1868 : SchemeStruct42 := fun _ _ _ _ _ Y =>
  ⟨_, MatrixLinearNs414.schemesCurvesDef_422 Y, MatrixLinearNs414.schemes_curves_eq_lem_1610 Y⟩

end Arithmetic2.Hyperbolic

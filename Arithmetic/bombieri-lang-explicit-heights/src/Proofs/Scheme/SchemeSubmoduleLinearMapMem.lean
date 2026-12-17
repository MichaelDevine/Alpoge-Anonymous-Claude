import Proofs.Scheme.SchemeSheafIntermediateField2
import Proofs.Submodule.SubmoduleLocalizationRingHom

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs1160

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K)

lemma aux_mem_lem_2238 {v : K} (aux_sym_6589 : v ∈ submoduleDef_130 Y) : v ∈ submoduleDef_130 Y ^ 1 := by
  rwa [pow_one]

lemma ideal_mem_lem_32 {w : K} (hw : w ∈ submoduleDef_130 Y) (h : w ∈ submoduleDef_130 Y ^ 1) :
    DirectSum.of (fun d => ↥(submoduleDef_130 Y ^ d)) 1 ⟨w, h⟩ ∈
      Ideal.span (Set.range (aux_sym_271 Y)) := by
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Ideal.subset_span ⟨i, rfl⟩
  | zero =>
    rw [show (⟨0, h⟩ : ↥(submoduleDef_130 Y ^ 1)) = 0 from rfl, map_zero]
    exact zero_mem _
  | add x y hx hy h1 h2 =>
    rw [show (⟨x + y, h⟩ : ↥(submoduleDef_130 Y ^ 1)) =
      ⟨x, aux_mem_lem_2238 Y hx⟩ + ⟨y, aux_mem_lem_2238 Y hy⟩ from rfl, map_add]
    exact add_mem (h1 _) (h2 _)
  | smul c x hx h1 =>
    rw [show (⟨c • x, h⟩ : ↥(submoduleDef_130 Y ^ 1)) = c • ⟨x, aux_mem_lem_2238 Y hx⟩ from rfl,
      ← DirectSum.lof_eq_of k, LinearMap.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h1 _)

lemma aux_mem_lem_1942 {n : ℕ} {v : K} (aux_sym_6589 : v ∈ submoduleDef_130 Y ^ n * submoduleDef_130 Y) :
    v ∈ submoduleDef_130 Y ^ (n + 1) := by
  rwa [pow_succ]

lemma ideal_mem_lem_23 (n : ℕ) {v : K} (aux_sym_6589 : v ∈ submoduleDef_130 Y ^ (n + 1)) :
    DirectSum.of (fun d => ↥(submoduleDef_130 Y ^ d)) (n + 1) ⟨v, aux_sym_6589⟩ ∈
      Ideal.span (Set.range (aux_sym_271 Y)) := by
  have hv' : v ∈ submoduleDef_130 Y ^ n * submoduleDef_130 Y := by rwa [← pow_succ]
  refine Submodule.mul_induction_on' (C := fun v aux_sym_6589 =>
    DirectSum.of (fun d => ↥(submoduleDef_130 Y ^ d)) (n + 1) ⟨v, aux_mem_lem_1942 Y aux_sym_6589⟩ ∈
      Ideal.span (Set.range (aux_sym_271 Y))) ?_ ?_ hv'
  · intro u hu w hw
    have e : DirectSum.of (fun d => ↥(submoduleDef_130 Y ^ d)) (n + 1)
        ⟨u * w, aux_mem_lem_1942 Y (Submodule.mul_mem_mul hu hw)⟩ =
        DirectSum.of _ n ⟨u, hu⟩ * DirectSum.of _ 1 ⟨w, aux_mem_lem_2238 Y hw⟩ := by
      rw [DirectSum.of_mul_of]
      rfl
    rw [e]
    exact Ideal.mul_mem_left _ _ (ideal_mem_lem_32 Y hw _)
  · intro x hx y hy h1 h2
    rw [show (⟨x + y, aux_mem_lem_1942 Y (add_mem hx hy)⟩ : ↥(submoduleDef_130 Y ^ (n + 1))) =
      ⟨x, aux_mem_lem_1942 Y hx⟩ + ⟨y, aux_mem_lem_1942 Y hy⟩ from rfl, map_add]
    exact add_mem h1 h2

lemma ideal_le_lem :
    (HomogeneousIdeal.irrelevant (aux_decl_237 Y)).toIdeal ≤ Ideal.span (Set.range (aux_sym_271 Y)) := by
  classical
  intro a ha
  have ha' := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha
  rw [GradedRing.proj_apply] at ha'
  rw [← DirectSum.sum_support_decompose (aux_decl_237 Y) a]
  refine Ideal.sum_mem _ fun i _ => ?_
  cases i with
  | zero => rw [ha']; exact zero_mem _
  | succ n =>
    obtain ⟨v, aux_sym_6589⟩ := aux_eq_lem_11238 Y (DirectSum.decompose (aux_decl_237 Y) a (n + 1)).2
    rw [aux_sym_6589]
    exact ideal_mem_lem_23 Y n v.2

def algHomDef_131 : Proj (aux_decl_237 Y) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (aux_decl_237 Y) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (aux_decl_237 Y 0)))

def schemeDef_49 (b : Fin (Y.M + 1)) : Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ Proj (aux_decl_237 Y) :=
  Spec.map (CommRingCat.ofHom (auxDef_7744 Y b).toRingHom) ≫
    Proj.awayι (aux_decl_237 Y) (aux_sym_271 Y b) (aux_sym_4821 Y b) one_pos

instance (b : Fin (Y.M + 1)) : IsIso (Spec.map (CommRingCat.ofHom (auxDef_7744 Y b).toRingHom)) := by
  have : IsIso (CommRingCat.ofHom (auxDef_7744 Y b).toRingHom) :=
    (auxDef_7744 Y b).toCommRingCatIso.isIso_hom
  infer_instance

lemma aux_eq_lem_11840 {f : auxDef_49 Y} (h0 : aux_sym_42 Y f ≠ 0) (a : aux_decl_237 Y 0) :
    aux_sym_137 Y h0 (fromZeroRingHom (aux_decl_237 Y) _ a) = aux_sym_42 Y a := by
  rw [aux_sym_137, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have : (fromZeroRingHom (aux_decl_237 Y) (Submonoid.powers f) a).val =
      algebraMap (auxDef_49 Y) (Localization.Away f) a := by
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  rw [this, IsLocalization.lift_eq]
  rfl

lemma scheme_lem_71 (b : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ schemeDef_49 Y b =
      Spec.map (CommRingCat.ofHom (auxDef_10895 Y b)) ≫
        Proj.awayι (aux_decl_237 Y) (aux_sym_271 Y b) (aux_sym_4821 Y b) one_pos := by
  rw [schemeDef_49, ← Category.assoc, ← Spec.map_comp]
  rfl

lemma aux_ne_zero_lem_554 (b c : Fin (Y.M + 1)) : aux_sym_42 Y (aux_sym_271 Y b * aux_sym_271 Y c) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero (aux_ne_zero_lem_81 Y b) (aux_ne_zero_lem_81 Y c)

lemma scheme_lem_110 (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (auxDef_10895 Y b)) ≫
        Proj.awayι (aux_decl_237 Y) (aux_sym_271 Y b) (aux_sym_4821 Y b) one_pos =
      Spec.map (CommRingCat.ofHom (auxDef_10895 Y c)) ≫
        Proj.awayι (aux_decl_237 Y) (aux_sym_271 Y c) (aux_sym_4821 Y c) one_pos := by
  have e1 := aux_eq_lem_7299 Y (aux_sym_4821 Y b) (aux_sym_4821 Y c) rfl (aux_ne_zero_lem_81 Y b)
    (aux_ne_zero_lem_554 Y b c)
  have e2 := aux_eq_lem_7299 Y (aux_sym_4821 Y c) (aux_sym_4821 Y b) (mul_comm _ _)
    (aux_ne_zero_lem_81 Y c)
    (aux_ne_zero_lem_554 Y b c)
  rw [show auxDef_10895 Y b = _ from e1.symm, show auxDef_10895 Y c = _ from e2.symm,
    CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

lemma aux_lem_12080 (b c : Fin (Y.M + 1)) :
    auxDef_7744 Y b (Away.isLocalizationElem (aux_sym_4821 Y b) (aux_sym_4821 Y c)) =
      ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ := by
  apply Subtype.ext
  rw [aux_eq_lem_8025, aux_eq_lem_3004]
  simp

theorem aux_sym_4495 : AuxNs1843 Y (algHomDef_131 Y) := by
  refine ⟨schemeDef_49 Y, Spec.map (CommRingCat.ofHom (auxDef_10895 Y 0)) ≫
    Proj.awayι (aux_decl_237 Y) (aux_sym_271 Y 0) (aux_sym_4821 Y 0) one_pos, fun b => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [schemeDef_49]
    infer_instance
  · rw [schemeDef_49, algHomDef_131, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    ext r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, aux_eq_lem_8025, aux_eq_lem_11840, Subalgebra.coe_algebraMap]
    rw [SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]
  · rw [scheme_lem_71, scheme_lem_110 Y b 0]
  · intro z
    have hz : z ∈ ⨆ b, Proj.basicOpen (aux_decl_237 Y) (aux_sym_271 Y b) := by
      rw [Proj.iSup_basicOpen_eq_top _ _ (ideal_le_lem Y)]
      trivial
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    rw [← Proj.opensRange_awayι _ _ (aux_sym_4821 Y b) one_pos] at hb
    obtain ⟨p, rfl⟩ := hb
    obtain ⟨q, rfl⟩ :=
      (Spec.map (CommRingCat.ofHom (auxDef_7744 Y b).toRingHom)).homeomorph.surjective p
    exact ⟨b, q, rfl⟩
  · intro b c q
    have hr : Set.range (schemeDef_49 Y c).base =
        (Proj.basicOpen (aux_decl_237 Y) (aux_sym_271 Y c) : Set (Proj (aux_decl_237 Y))) := by
      ext y
      constructor
      · rintro ⟨q', rfl⟩
        rw [← Proj.opensRange_awayι _ _ (aux_sym_4821 Y c) one_pos]
        exact ⟨_, rfl⟩
      · intro hy
        rw [← Proj.opensRange_awayι _ _ (aux_sym_4821 Y c) one_pos] at hy
        obtain ⟨p, rfl⟩ := hy
        obtain ⟨q', rfl⟩ :=
          (Spec.map (CommRingCat.ofHom (auxDef_7744 Y c).toRingHom)).homeomorph.surjective p
        exact ⟨q', rfl⟩
    have key := SetLike.ext_iff.mp (Proj.awayι_preimage_basicOpen (aux_decl_237 Y) (aux_sym_4821 Y b) one_pos
      (aux_sym_4821 Y c) one_pos) ((Spec.map (CommRingCat.ofHom (auxDef_7744 Y b).toRingHom)).base q)
    change (schemeDef_49 Y b).base q ∈ Set.range (schemeDef_49 Y c).base ↔ _
    rw [hr, ← aux_lem_12080]
    exact key.trans ((PrimeSpectrum.mem_basicOpen _ _).trans Iff.rfl)

end aux_sym_5167.AuxNs5459.AuxNs1160

namespace aux_sym_5167.AuxNs5459

theorem aux_lem_15187 : schemeDef_126 := fun _ _ _ _ _ Y =>
  ⟨_, AuxNs1160.algHomDef_131 Y, AuxNs1160.aux_sym_4495 Y⟩

end aux_sym_5167.AuxNs5459

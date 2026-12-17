module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve Polynomial

private def weierstrassDef_3 {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {W : WeierstrassCurve R} : (W.baseChange K).toAffine.Point → Set K
  | 0 => ∅
  | .some x y _ => {x, y}

private lemma of_weierstrass_lem_27 {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {W : WeierstrassCurve R} (T : (W.baseChange K).toAffine.Point) :
    (weierstrassDef_3 T).Finite := by
  cases T
  exacts [Set.finite_empty, (Set.finite_singleton _).insert _]

private lemma eq_of_weierstrass_alg_hom_lem_2 {R K L : Type} [CommRing R] [Field K] [Field L] [Algebra R K]
    [Algebra R L] [DecidableEq K] [DecidableEq L] {W : WeierstrassCurve R} (f : K →ₐ[R] L) (T : (W.baseChange K).toAffine.Point) :
    weierstrassDef_3 (Affine.Point.map (W' := W) f T) = f '' weierstrassDef_3 T := by
  cases T
  · exact (Set.image_empty _).symm
  · exact (Set.image_pair _ _ _).symm

private lemma aux_lem_1235 {F : Type} [Field F] [Algebra F ℂ]
    (ι : AlgebraicClosure F →ₐ[F] ℂ) {z : ℂ} (hz : IsAlgebraic F z) : z ∈ ι.range := by
  have h0 : minpoly F z ≠ 0 := minpoly.ne_zero hz.isIntegral
  obtain ⟨a, ha⟩ := (IsAlgClosed.splits ((minpoly F z).map (algebraMap F _))).mem_range_of_isRoot
    (map_ne_zero h0) (i := ι.toRingHom) (x := z) <| by
      rw [Polynomial.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, IsRoot, eval_map_algebraMap,
        minpoly.aeval]
  exact ⟨a, ha⟩

theorem aux_lem_24543 : auxDef_10412 := by
  intro h_step_20424 F _ _ ι W n hfin T hT
  let P := {T : (W.baseChange ℂ).toAffine.Point | n • T = 0}
  have hS : (⋃ T ∈ P, weierstrassDef_3 T).Finite :=
    hfin.biUnion fun T _ => of_weierstrass_lem_27 T
  have hstab (f : ℂ →ₐ[F] ℂ) : ∀ z ∈ ⋃ T ∈ P, weierstrassDef_3 T,
      f z ∈ ⋃ T ∈ P, weierstrassDef_3 T := by
    simp only [Set.mem_iUnion]
    rintro z ⟨T, hT, hz⟩
    refine ⟨Affine.Point.map (W' := W) f T, ?_, ?_⟩
    · change n • _ = 0
      rw [← map_nsmul]
      exact (congrArg _ hT).trans (map_zero _)
    · rw [eq_of_weierstrass_alg_hom_lem_2]
      exact Set.mem_image_of_mem f hz
  have halg := h_step_20424 F ℂ (⋃ T ∈ P, weierstrassDef_3 T) hS hstab
  have hmem {z : ℂ} (hz : z ∈ weierstrassDef_3 T) : z ∈ ι.range :=
    aux_lem_1235 ι <| halg z <| Set.mem_biUnion hT hz
  cases T with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    obtain ⟨a, rfl⟩ := hmem (z := x) (Set.mem_insert _ _)
    obtain ⟨b, rfl⟩ := hmem (z := y) (Set.mem_insert_of_mem _ rfl)
    exact ⟨.some a b ((W.toAffine.baseChange_nonsingular ι.injective a b).mp h), rfl⟩

end AuxNs3019

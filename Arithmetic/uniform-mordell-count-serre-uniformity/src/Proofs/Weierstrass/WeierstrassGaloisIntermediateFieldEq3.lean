module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField10

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs791

open aux_sym_4157 Module Matrix WeierstrassCurve
open scoped Classical

variable {F : Type} [Field F]

private lemma eq_of_weierstrass_lem_98 {K : Type} [Field K] {C : WeierstrassCurve K} {x y x' y' : K}
    (h : C.toAffine.Nonsingular x y) (h' : C.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

private lemma alg_hom_of_weierstrass_lem_5 [Algebra F aux_sym_335] (W : WeierstrassCurve F)
    (σ : aux_sym_335 ≃ₐ[ℚ] aux_sym_335) (h_step_32232 : aux_sym_335 ≃ₐ[F] aux_sym_335) (hσ : ∀ x, h_step_32232 x = σ x)
    (P : (W.baseChange aux_sym_335).toAffine.Point) :
    weierstrassAlgHomDef_5 σ P (Affine.Point.map (W' := W) (h_step_32232 : aux_sym_335 →ₐ[F] aux_sym_335) P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [Affine.Point.map_some]
    have H := (Affine.baseChange_nonsingular (W := W.toAffine)
      (f := (h_step_32232 : aux_sym_335 →ₐ[F] aux_sym_335)) h_step_32232.injective x y).mpr hxy
    exact Or.inr ⟨x, y, hxy, by simpa [hσ] using H, rfl, eq_of_weierstrass_lem_98 _ _ (by simp [hσ]) (by simp [hσ])⟩

private lemma alg_hom_lem_5 {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) (Affine.Point.map (W' := W) (τ : K →ₐ[F] L) P) =
      P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · exact eq_of_weierstrass_lem_98 _ _ (by simp) (by simp)

private lemma alg_hom_of_weierstrass_lem {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (σ₀ : K ≃ₐ[F] K) (h_step_32232 : L ≃ₐ[F] L)
    (h : ((τ : K →ₐ[F] L).comp (σ₀ : K →ₐ[F] K)).comp (τ.symm : L →ₐ[F] K) = h_step_32232)
    (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map (W' := W) (τ : K →ₐ[F] L) (Affine.Point.map (W' := W) (σ₀ : K →ₐ[F] K)
      (Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) P)) =
      Affine.Point.map (W' := W) (h_step_32232 : L →ₐ[F] L) P := by
  rw [Affine.Point.map_map, Affine.Point.map_map, h]

private lemma finrank_eq_of_intermediate_field_number_field_lem_3 [NumberField F] [Algebra F aux_sym_335]
    [IsScalarTower ℚ F aux_sym_335] (L : IntermediateField F aux_sym_335) [FiniteDimensional F L] :
    FiniteDimensional ℚ (L.restrictScalars ℚ) ∧
      finrank ℚ (L.restrictScalars ℚ) = finrank ℚ F * finrank F L := by
  let φ : L.restrictScalars ℚ ≃ₗ[ℚ] L :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  exact ⟨φ.symm.finiteDimensional, φ.finrank_eq.trans (Module.finrank_mul_finrank ℚ F L).symm⟩

theorem aux_lem_30422 : auxDef_11556 := by
  intro h_step_11312 F _ _ ι W p _ e hp he h_step_26873 h_step_34892
  let _ : Algebra F aux_sym_335 := ι.toAlgebra
  have : IsScalarTower ℚ F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun q => by simp
  have : Algebra.IsAlgebraic F aux_sym_335 :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ F).injective
  have : IsAlgClosure F aux_sym_335 := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  let τ : AlgebraicClosure F ≃ₐ[F] aux_sym_335 := IsAlgClosure.equiv F _ _
  let h_step_32253 : (W.map ι).toAffine.Point →+ auxDef_4766 W :=
    Affine.Point.map (W' := W) (τ.symm : aux_sym_335 →ₐ[F] AlgebraicClosure F)
  let toA : auxDef_4766 W →+ (W.map ι).toAffine.Point :=
    Affine.Point.map (W' := W) (τ : AlgebraicClosure F →ₐ[F] aux_sym_335)
  have hto : ∀ P : (W.map ι).toAffine.Point, toA (h_step_32253 P) = P := alg_hom_lem_5 W τ.symm
  have h_step_40769 : ∀ P, h_step_32253 (toA P) = P := alg_hom_lem_5 W τ
  let e₀ : (Fin 2 → ZMod p) →+ auxDef_4766 W := h_step_32253.comp e
  have aux_sym_8993 : weierstrassZmodDef_3 W p e₀ := by
    refine ⟨(Affine.Point.map_injective _).comp he, fun T hT => ?_⟩
    obtain ⟨a, ha⟩ := h_step_26873 (toA T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨a, show h_step_32253 (e a) = T by rw [ha, h_step_40769]⟩
  obtain ⟨K₀, A, hfd, aux_sym_8921, hA, hact⟩ := h_step_11312 F W p e₀ hp aux_sym_8993 h_step_34892
  let L : IntermediateField F aux_sym_335 := K₀.map (τ : AlgebraicClosure F →ₐ[F] aux_sym_335)
  have hLK : finrank F L = finrank F K₀ :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] aux_sym_335)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional F L :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] aux_sym_335)).toLinearEquiv.finiteDimensional
  obtain ⟨h_step_29651, hrk⟩ := finrank_eq_of_intermediate_field_number_field_lem_3 L
  have hmem : ∀ x ∈ K₀, τ x ∈ L.restrictScalars ℚ := fun x hx =>
    (IntermediateField.mem_restrictScalars ℚ).mpr ⟨x, hx, rfl⟩
  have hι : ∀ t, ι t ∈ L.restrictScalars ℚ := fun t => by
    have h := hmem _ (K₀.algebraMap_mem t)
    rwa [AlgEquiv.commutes] at h
  refine ⟨L.restrictScalars ℚ, A, hι, h_step_29651, ?_, hA, fun σ hσ => ?_⟩
  · rw [hrk, hLK, mul_comm]
    exact Nat.mul_le_mul_right _ aux_sym_8921
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  let h_step_32232 : aux_sym_335 ≃ₐ[F] aux_sym_335 :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun t => hσ _ (hι t)
  let σ₀ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := (τ.trans h_step_32232).trans τ.symm
  have h_step_36334 : σ₀ ∈ K₀.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have : h_step_32232 (τ x) = τ x := hσ _ (hmem x hx)
    simp [σ₀, this]
  obtain ⟨g, hgA, hgu, hg⟩ := hact σ₀ h_step_36334
  refine ⟨g, hgA, hgu, fun a => ?_⟩
  have h1 : toA (aux_sym_5431 W σ₀ (h_step_32253 (e a))) = e (a ᵥ* g) := by
    rw [show aux_sym_5431 W σ₀ (h_step_32253 (e a)) = e₀ (a ᵥ* g) from hg a]
    exact hto _
  have hcomp : ((τ : AlgebraicClosure F →ₐ[F] aux_sym_335).comp
      (σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)).comp (τ.symm : aux_sym_335 →ₐ[F] AlgebraicClosure F) =
        (h_step_32232 : aux_sym_335 →ₐ[F] aux_sym_335) := AlgHom.ext fun x => by simp [σ₀]
  have h2 : toA (aux_sym_5431 W σ₀ (h_step_32253 (e a))) =
      Affine.Point.map (W' := W) (h_step_32232 : aux_sym_335 →ₐ[F] aux_sym_335) (e a) :=
    alg_hom_of_weierstrass_lem W τ σ₀ h_step_32232 hcomp (e a)
  rw [← h1, h2]
  exact alg_hom_of_weierstrass_lem_5 W σ h_step_32232 (fun _ => rfl) (e a)

end AuxNs3019.AuxNs6114.AuxNs791

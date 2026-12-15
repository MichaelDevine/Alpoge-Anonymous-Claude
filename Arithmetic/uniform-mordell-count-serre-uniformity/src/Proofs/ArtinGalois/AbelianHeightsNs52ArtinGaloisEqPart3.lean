module
public import Proofs.AbelianHeights.AbelianHeightsNs52DerivSurjIff

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

open AbcStatement Module Matrix WeierstrassCurve
open scoped Classical

variable {F : Type} [Field F]

private lemma artin_galois_eq_lem_10566 {K : Type} [Field K] {C : WeierstrassCurve K} {x y x' y' : K}
    (h : C.toAffine.Nonsingular x y) (h' : C.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

private lemma artin_galois_prop_lem_2052 [Algebra F Algebraic2] (W : WeierstrassCurve F)
    (σ : Algebraic2 ≃ₐ[ℚ] Algebraic2) (h_step_hyp_36522 : Algebraic2 ≃ₐ[F] Algebraic2) (hσ : ∀ x, h_step_hyp_36522 x = σ x)
    (P : (W.baseChange Algebraic2).toAffine.Point) :
    IsAbelianHeightsPropPred10 σ P (Affine.Point.map (W' := W) (h_step_hyp_36522 : Algebraic2 →ₐ[F] Algebraic2) P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [Affine.Point.map_some]
    have H := (Affine.baseChange_nonsingular (W := W.toAffine)
      (f := (h_step_hyp_36522 : Algebraic2 →ₐ[F] Algebraic2)) h_step_hyp_36522.injective x y).mpr hxy
    exact Or.inr ⟨x, y, hxy, by simpa [hσ] using H, rfl, artin_galois_eq_lem_10566 _ _ (by simp [hσ]) (by simp [hσ])⟩

private lemma artin_galois_eq_lem_98 {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) (Affine.Point.map (W' := W) (τ : K →ₐ[F] L) P) =
      P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · exact artin_galois_eq_lem_10566 _ _ (by simp) (by simp)

private lemma artin_galois_prop_lem_1494 {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (σ₀ : K ≃ₐ[F] K) (h_step_hyp_36522 : L ≃ₐ[F] L)
    (h : ((τ : K →ₐ[F] L).comp (σ₀ : K →ₐ[F] K)).comp (τ.symm : L →ₐ[F] K) = h_step_hyp_36522)
    (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map (W' := W) (τ : K →ₐ[F] L) (Affine.Point.map (W' := W) (σ₀ : K →ₐ[F] K)
      (Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) P)) =
      Affine.Point.map (W' := W) (h_step_hyp_36522 : L →ₐ[F] L) P := by
  rw [Affine.Point.map_map, Affine.Point.map_map, h]

private lemma finrank_eq_lem_184 [NumberField F] [Algebra F Algebraic2]
    [IsScalarTower ℚ F Algebraic2] (L : IntermediateField F Algebraic2) [FiniteDimensional F L] :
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

theorem artin_galois_eq_lem_9658 : IsAbelianHeightsEqPred950 := by
  intro h_step_hyp_12804 F _ _ ι W p _ e hp he h_mem_hyp_2074 h_eq_hyp_6070
  let _ : Algebra F Algebraic2 := ι.toAlgebra
  have : IsScalarTower ℚ F Algebraic2 := IsScalarTower.of_algebraMap_eq fun q => by simp
  have : Algebra.IsAlgebraic F Algebraic2 :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ F).injective
  have : IsAlgClosure F Algebraic2 := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  let τ : AlgebraicClosure F ≃ₐ[F] Algebraic2 := IsAlgClosure.equiv F _ _
  let h_eq_hyp_5606 : (W.map ι).toAffine.Point →+ SchemesCurvesStruct92 W :=
    Affine.Point.map (W' := W) (τ.symm : Algebraic2 →ₐ[F] AlgebraicClosure F)
  let toA : SchemesCurvesStruct92 W →+ (W.map ι).toAffine.Point :=
    Affine.Point.map (W' := W) (τ : AlgebraicClosure F →ₐ[F] Algebraic2)
  have hto : ∀ P : (W.map ι).toAffine.Point, toA (h_eq_hyp_5606 P) = P := artin_galois_eq_lem_98 W τ.symm
  have h_step_hyp_46182 : ∀ P, h_eq_hyp_5606 (toA P) = P := artin_galois_eq_lem_98 W τ
  let e₀ : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W := h_eq_hyp_5606.comp e
  have val_prod_le_lem_4 : IsInjZmodEqZeroPred W p e₀ := by
    refine ⟨(Affine.Point.map_injective _).comp he, fun T hT => ?_⟩
    obtain ⟨a, ha⟩ := h_mem_hyp_2074 (toA T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨a, show h_eq_hyp_5606 (e a) = T by rw [ha, h_step_hyp_46182]⟩
  obtain ⟨K₀, A, hfd, IsPolyCoeffNatDegLePred6, hA, hact⟩ := h_step_hyp_12804 F W p e₀ hp val_prod_le_lem_4 h_eq_hyp_6070
  let L : IntermediateField F Algebraic2 := K₀.map (τ : AlgebraicClosure F →ₐ[F] Algebraic2)
  have hLK : finrank F L = finrank F K₀ :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] Algebraic2)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional F L :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] Algebraic2)).toLinearEquiv.finiteDimensional
  obtain ⟨h_step_hyp_33664, hrk⟩ := finrank_eq_lem_184 L
  have hmem : ∀ x ∈ K₀, τ x ∈ L.restrictScalars ℚ := fun x hx =>
    (IntermediateField.mem_restrictScalars ℚ).mpr ⟨x, hx, rfl⟩
  have hι : ∀ t, ι t ∈ L.restrictScalars ℚ := fun t => by
    have h := hmem _ (K₀.algebraMap_mem t)
    rwa [AlgEquiv.commutes] at h
  refine ⟨L.restrictScalars ℚ, A, hι, h_step_hyp_33664, ?_, hA, fun σ hσ => ?_⟩
  · rw [hrk, hLK, mul_comm]
    exact Nat.mul_le_mul_right _ IsPolyCoeffNatDegLePred6
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  let h_step_hyp_36522 : Algebraic2 ≃ₐ[F] Algebraic2 :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun t => hσ _ (hι t)
  let σ₀ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := (τ.trans h_step_hyp_36522).trans τ.symm
  have h_step_hyp_41162 : σ₀ ∈ K₀.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have : h_step_hyp_36522 (τ x) = τ x := hσ _ (hmem x hx)
    simp [σ₀, this]
  obtain ⟨g, hgA, hgu, hg⟩ := hact σ₀ h_step_hyp_41162
  refine ⟨g, hgA, hgu, fun a => ?_⟩
  have h1 : toA (schemesCurvesDef_452 W σ₀ (h_eq_hyp_5606 (e a))) = e (a ᵥ* g) := by
    rw [show schemesCurvesDef_452 W σ₀ (h_eq_hyp_5606 (e a)) = e₀ (a ᵥ* g) from hg a]
    exact hto _
  have hcomp : ((τ : AlgebraicClosure F →ₐ[F] Algebraic2).comp
      (σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)).comp (τ.symm : Algebraic2 →ₐ[F] AlgebraicClosure F) =
        (h_step_hyp_36522 : Algebraic2 →ₐ[F] Algebraic2) := AlgHom.ext fun x => by simp [σ₀]
  have h2 : toA (schemesCurvesDef_452 W σ₀ (h_eq_hyp_5606 (e a))) =
      Affine.Point.map (W' := W) (h_step_hyp_36522 : Algebraic2 →ₐ[F] Algebraic2) (e a) :=
    artin_galois_prop_lem_1494 W τ σ₀ h_step_hyp_36522 hcomp (e a)
  rw [← h1, h2]
  exact artin_galois_prop_lem_2052 W σ h_step_hyp_36522 (fun _ => rfl) (e a)

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

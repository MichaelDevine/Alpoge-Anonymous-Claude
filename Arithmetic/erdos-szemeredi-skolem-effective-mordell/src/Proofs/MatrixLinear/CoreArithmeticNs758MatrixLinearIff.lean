module
public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearStruct308

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  {π : ConvexMeasureNs1584 F B} {𝒟 : MatrixLinearStruct340 F B T}

private theorem matrix_linear_iff_lem_1238 (hT : IsMatrixLinearEqPred966 F B T) (h_step_hyp_27998 : π.CombinatoricsGraphNs192 𝒟) {m : ℕ}
    (hm : F.order ≤ m) (z : T ⊗[B] convexMeasureDef_208 B F.coord) :
    z ∈ 𝒟.submoduleDef_2 m ↔ z ∈ LinearMap.range (matrixLinearDef_1342 F B T m) := by
  obtain ⟨-, -, -, h_step_hyp_260, h_step_hyp_59630, -⟩ := h_step_hyp_27998
  change (∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.artin_galois_eq_lem_7100 c) ↔ _
  simp only [h_step_hyp_260, h_step_hyp_59630]
  exact (hT.2.2.2.2 m hm).2 z

private def matrixLinearDef_242 (hT : IsMatrixLinearEqPred966 F B T) (h_step_hyp_27998 : π.CombinatoricsGraphNs192 𝒟) {m : ℕ}
    (hm : F.order ≤ m) : T ⊗[B] abs_exists_lem_108 B F.coord m ≃ₗ[T] 𝒟.submoduleDef_2 m :=
  (LinearEquiv.ofInjective _ (hT.2.2.2.2 m hm).1).trans
    (LinearEquiv.ofEq _ _ (SetLike.ext fun z => (matrix_linear_iff_lem_1238 hT h_step_hyp_27998 hm z).symm))

private theorem prod_mem_lem_160 (hT : IsMatrixLinearEqPred966 F B T) (h_step_hyp_27998 : π.CombinatoricsGraphNs192 𝒟)
    (β : Fin F.order → F.val_fld_466) :
    ∏ i, (matrixLinearDef_360 F B T (β i) : T ⊗[B] convexMeasureDef_208 B F.coord) ∈ 𝒟.submoduleDef_2 F.order := by
  refine (matrix_linear_iff_lem_1238 hT h_step_hyp_27998 le_rfl _).2
    ⟨1 ⊗ₜ ⟨prodDef_62 F.coord β, matrix_linear_mem_lem_1108 _ _ _⟩, ?_⟩
  rw [LinearMap.baseChange_tmul]
  simp only [matrixLinearDef_360, polynomialRingsDef_374, Units.coe_map, ← map_prod]
  congr 1
  ext
  simp [polynomialRingsDef_474, prodDef_62, polynomialRingsDef_612, Finset.prod_div_distrib]

variable (π 𝒟) in
private def matrixLinearDef_250 (E : Fin g → F.val_fld_2828) (j : Fin g) :
    𝒟.forms →ₗ[T] 𝒟.submoduleDef_2 (F.order + 2) :=
  LinearMap.codRestrict _ ((↑(π.val_fld_2844.map (algebraMap B T)).unit⁻¹ : T) •
    ∑ i, algebraMap B T (π.mvpoly_poly_tot_deg_exists_lem E j i) • (LinearMap.proj i ∘ₗ 𝒟.forms.subtype)) fun ω => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (ω.2 i (Set.mem_univ i)))

theorem matrix_linear_eq_lem_10546 : MatrixLinearStruct200 := by
  intro R K _ _ _ g F B T _ _ _ _ _ π 𝒟 hT h_step_hyp_27998
  let e := matrixLinearDef_242 hT h_step_hyp_27998 (Nat.le_add_right F.order 2)
  refine ⟨⟨fun β => ⟨_, prod_mem_lem_160 hT h_step_hyp_27998 β⟩, fun q =>
    polynomialRingsDef_1042 B T (π.form q.2.2) ∘ₗ e.symm.toLinearMap ∘ₗ matrixLinearDef_250 π 𝒟 q.1 q.2.1⟩,
    fun β => rfl, fun E j l ω t ht => ?_⟩
  change polynomialRingsDef_1042 B T (π.form l) (e.symm (matrixLinearDef_250 π 𝒟 E j ω)) = _
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  ext
  change _ = matrixLinearDef_1342 F B T _ t
  simp only [matrixLinearDef_250, LinearMap.codRestrict_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  rw [← ht, smul_smul, IsUnit.val_inv_mul, one_smul]

end Arithmetic2.AbelianHeights.CoreArithmeticNs758

module
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart4
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart9
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart10
public import Proofs.CoreArithmetic.ConvexMeasureNs62FinrankExists36

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem abelian_heights_prop_lem_620 {R S A B : Type} [CommRing R] [CommRing S] [Field A] [Field B]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] {V : WeierstrassCurve R} (f : A →ₐ[S] B)
    (P : (V.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := V) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact (map_one f).symm
  | some h => rfl

private theorem abelian_heights_prop_lem_294 {R S A : Type} [CommRing R] [CommRing S] [Field A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] {V : WeierstrassCurve R}
    (f : A →ₐ[S] A) (hf : ∀ x, f x = x) (P : (V.baseChange A).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := V) f P = P := by
  cases P with
  | zero => rfl
  | some h => simp only [WeierstrassCurve.Affine.Point.map_some, hf]

private theorem abelian_heights_ne_zero_lem_122 (h_step_hyp_10878 : AbelianHeightsStruct228) {L : Type} [Field L]
    {A B : WeierstrassCurve L} {C : WeierstrassCurve.VariableChange L} (h : C • A = B) :
    ∃ ψ : B.toAffine.Point ≃+ A.toAffine.Point, ∀ P, P ≠ 0 →
      (ψ P).xRep 0 = (C.u : L) ^ 2 * P.xRep 0 + C.r := by
  subst h
  exact h_step_hyp_10878 L A C

private theorem abelian_heights_eq_lem_180 {L : Type} [Field L] (E : WeierstrassCurve L) [E.IsElliptic] :
    jInv E = E.j := by
  rw [WeierstrassCurve.j_eq, jInv, div_eq_inv_mul]

private theorem abelian_heights_eq_lem_1272 {L M : Type} [Field L] [Field M] (E : WeierstrassCurve L) (f : L →+* M) :
    jInv (E.map f) = f (jInv E) := by
  simp only [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem zmod_exists_of_prime_lem_8 (h_step_hyp_10878 : AbelianHeightsStruct228) {K F : Type} [Field K]
    [Field F] [CharZero K] [Algebra K F] [FiniteDimensional K F] {p : ℕ} [Fact p.Prime]
    {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (jInv V) = jInv W) (prop_fld_236 : jInv W ≠ 0) (hj₁ : jInv W ≠ 1728)
    {coreArithmeticDef_2818 : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 V} (h_mem_hyp_2844 : IsInjZmodEqZeroPred V p coreArithmeticDef_2818) :
    ∃ (h_step_hyp_40694 : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (h_step_hyp_45142 : IsInjZmodEqZeroPred W p h_step_hyp_40694)
      (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
      ((matrixZmodDef_40 h_mem_hyp_2844).comp ρ).range.relIndex (matrixZmodDef_40 h_mem_hyp_2844).range ≤ finrank K F ∧
        ∀ σ, matrixZmodDef_40 h_mem_hyp_2844 (ρ σ) = matrixZmodDef_40 h_step_hyp_45142 σ ∨ matrixZmodDef_40 h_mem_hyp_2844 (ρ σ) = -matrixZmodDef_40 h_step_hyp_45142 σ := by
  obtain ⟨ι, ρ, h_step_hyp_6338, h_le_hyp_2296, hρ⟩ := finrank_exists_lem_36 K F
  have h_subset_hyp_188 : (V.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure F)).injective).mpr hV
  have h_subset_hyp_130 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hW
  have h_step_hyp_41056 : jInv (V.baseChange (AlgebraicClosure F)) = jInv (W.baseChange (AlgebraicClosure F)) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, abelian_heights_eq_lem_1272, abelian_heights_eq_lem_1272, ← hj,
      ← IsScalarTower.algebraMap_apply]
  have : (V.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h_subset_hyp_188⟩
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h_subset_hyp_130⟩
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (V.baseChange (AlgebraicClosure F))
    (W.baseChange (AlgebraicClosure F)) (by rw [← abelian_heights_eq_lem_180, ← abelian_heights_eq_lem_180, h_step_hyp_41056])
  obtain ⟨ψ, hψ⟩ := abelian_heights_ne_zero_lem_122 h_step_hyp_10878 hC
  let h_step_hyp_16270 : SchemesCurvesStruct92 V →+ (V.baseChange (AlgebraicClosure F)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := V) (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
  have h_card_le_hyp_92 : Function.Injective h_step_hyp_16270 := WeierstrassCurve.Affine.Point.map_injective _
  have h_surj_hyp_54 : Function.Surjective h_step_hyp_16270 := fun Q ↦
    ⟨WeierstrassCurve.Affine.Point.map (W' := V) (ι.symm : AlgebraicClosure F →ₐ[K] AlgebraicClosure K) Q, by
      simp only [h_step_hyp_16270]
      rw [WeierstrassCurve.Affine.Point.map_map]
      exact abelian_heights_prop_lem_294 _ (fun x ↦ by simp) Q⟩
  let h_step_hyp_40694 : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W := ψ.symm.toAddMonoidHom.comp (h_step_hyp_16270.comp coreArithmeticDef_2818)
  have h_step_hyp_45142 : IsInjZmodEqZeroPred W p h_step_hyp_40694 := by
    refine ⟨ψ.symm.injective.comp (h_card_le_hyp_92.comp h_mem_hyp_2844.1), fun T hT ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := h_surj_hyp_54 (ψ T)
    have hQp : p • Q = 0 := h_card_le_hyp_92 (by rw [map_nsmul, hQ, ← map_nsmul, hT, map_zero, map_zero])
    obtain ⟨v, rfl⟩ := h_mem_hyp_2844.2 Q hQp
    exact ⟨v, by simp [h_step_hyp_40694, hQ]⟩
  refine ⟨h_step_hyp_40694, h_step_hyp_45142, ρ, ?_, fun σ ↦ ?_⟩
  · rw [MonoidHom.range_comp, (matrixZmodDef_40 h_mem_hyp_2844).range_eq_map, Subgroup.relIndex_map_map, top_sup_eq,
      Subgroup.relIndex_top_right]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h_le_hyp_2296) (Subgroup.index_dvd_of_le le_sup_left)).trans hρ
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have h_le_hyp_6852 : jInv (W.baseChange (AlgebraicClosure F)) = algebraMap F (AlgebraicClosure F) (jInv W) :=
    abelian_heights_eq_lem_1272 W _
  have hc₄ : (V.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := fun h ↦ prop_fld_236 <|
    (algebraMap F (AlgebraicClosure F)).injective <| by rw [← h_le_hyp_6852, ← h_step_hyp_41056, jInv, h, map_zero]; simp
  have h_ne_zero_hyp_1800 : (V.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := fun h ↦ hj₁ <|
    (algebraMap F (AlgebraicClosure F)).injective <| by
      have hrel := (V.baseChange (AlgebraicClosure F)).c_relation
      rw [h] at hrel
      rw [← h_le_hyp_6852, ← h_step_hyp_41056, jInv, map_ofNat, div_eq_iff h_subset_hyp_188]
      linear_combination -hrel
  have h_step_hyp_63108 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (C.u : AlgebraicClosure F) ^ 2 = (C.u : AlgebraicClosure F) ^ 2 ∧ σ C.r = C.r := by
    intro σ
    have h_le_hyp_2960 : (V.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        V.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp [IsScalarTower.algebraMap_apply K F (AlgebraicClosure F)]
    have h_step_hyp_30960 : (W.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp
    have hC' : C.map (σ : AlgebraicClosure F →+* AlgebraicClosure F) • V.baseChange (AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [← h_le_hyp_2960, WeierstrassCurve.map_variableChange, hC, h_step_hyp_30960]
    exact abelian_heights_eq_lem_1608 hc₄ h_ne_zero_hyp_1800 hC hC'
  let h_step_hyp_17352 : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → (AlgebraicClosure F →ₐ[K] AlgebraicClosure F) :=
    fun σ ↦ (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).restrictScalars K
  have hA : ∀ σ Q, h_step_hyp_16270 (schemesCurvesDef_452 V (ρ σ) Q) = WeierstrassCurve.Affine.Point.map (W' := V) (h_step_hyp_17352 σ) (h_step_hyp_16270 Q) := by
    intro σ Q
    have h : (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F).comp
        ((ρ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) =
        (h_step_hyp_17352 σ).comp (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :=
      AlgHom.ext (h_step_hyp_6338 σ)
    simp only [h_step_hyp_16270, schemesCurvesDef_452, WeierstrassCurve.Affine.Point.map_map, h]
  have hB : ∀ σ R, schemesCurvesDef_452 W σ (ψ.symm R) = ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_step_hyp_17352 σ) R) ∨
      schemesCurvesDef_452 W σ (ψ.symm R) = -ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_step_hyp_17352 σ) R) := by
    intro σ R
    obtain ⟨hu, hr⟩ := h_step_hyp_63108 σ
    rcases eq_or_ne R 0 with rfl | hR
    · left
      simp only [map_zero]
    have hS : ψ.symm R ≠ 0 := (map_ne_zero_iff _ ψ.symm.injective).mpr hR
    have hT : ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_step_hyp_17352 σ) R) ≠ 0 :=
      (map_ne_zero_iff _ ψ.symm.injective).mpr
        ((map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hR)
    have h_step_hyp_2866 : schemesCurvesDef_452 W σ (ψ.symm R) ≠ 0 :=
      (map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hS
    refine abelian_heights_eq_lem_1184 h_step_hyp_2866 hT ?_
    have h1 := hψ _ hT
    have h2 := hψ _ hS
    rw [ψ.apply_symm_apply, abelian_heights_prop_lem_620] at h1
    rw [ψ.apply_symm_apply] at h2
    rw [h2] at h1
    have h_ne_zero_hyp_810 : (C.u : AlgebraicClosure F) ^ 2 ≠ 0 := pow_ne_zero _ C.u.ne_zero
    show (WeierstrassCurve.Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
      (ψ.symm R)).xRep 0 = _
    rw [abelian_heights_prop_lem_620]
    refine mul_left_cancel₀ h_ne_zero_hyp_810 ?_
    simp only [h_step_hyp_17352, AlgHom.coe_restrictScalars', map_add, map_mul, map_pow, AlgEquiv.coe_toAlgHom] at h1 ⊢
    linear_combination h1 - (σ ((ψ.symm R).xRep 0)) * hu - hr
  have key : ∀ v, schemesCurvesDef_452 W σ (h_step_hyp_40694 v) = h_step_hyp_40694 ((matrixZmodDef_40 h_mem_hyp_2844 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) ∨
      schemesCurvesDef_452 W σ (h_step_hyp_40694 v) = -h_step_hyp_40694 ((matrixZmodDef_40 h_mem_hyp_2844 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) := by
    intro v
    have h : h_step_hyp_40694 ((matrixZmodDef_40 h_mem_hyp_2844 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) =
        ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_step_hyp_17352 σ) (h_step_hyp_16270 (coreArithmeticDef_2818 v))) := by
      simp only [h_step_hyp_40694, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        ← matrix_zmod_eq_lem_22, hA]
    rw [h]
    exact hB σ (h_step_hyp_16270 (coreArithmeticDef_2818 v))
  rcases abelian_heights_eq_of_zmod_lem_22 ((schemesCurvesDef_452 W σ).comp h_step_hyp_40694)
      (h_step_hyp_40694.comp (Matrix.mulVecLin (matrixZmodDef_40 h_mem_hyp_2844 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p))).toAddMonoidHom)
      key with h | h
  · left
    exact (abelian_heights_eq_of_matrix_zmod_lem_16 h_step_hyp_45142 fun v ↦ DFunLike.congr_fun h v).symm
  · right
    rw [abelian_heights_eq_of_matrix_zmod_lem_16 h_step_hyp_45142 (g := -matrixZmodDef_40 h_mem_hyp_2844 (ρ σ)) fun v ↦ ?_, neg_neg]
    rw [Units.val_neg, Matrix.neg_mulVec, map_neg]
    exact DFunLike.congr_fun h v

end Corollaries.ConvexMeasureNs62

import Mathlib
import Proofs.ArtinGalois.CoreArithmeticNs2568MatrixLinearNs932

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix PureShimura.L LieModule LieAlgebra

section SchemeSetting
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

def MatrixLinearDecompNs4 (_L : MatrixMatrixSumStruct n) : Type := Fin n → ℂ
instance MatrixLinearDecompNs4.val_fld_3578 : AddCommGroup (MatrixLinearDecompNs4 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance MatrixLinearDecompNs4.computable_eq_lem_4 : Module ℂ (MatrixLinearDecompNs4 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance MatrixLinearDecompNs4.deriv_eq_lem_6 : FiniteDimensional ℂ (MatrixLinearDecompNs4 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def MatrixLinearDecompNs4.v : MatrixLinearDecompNs4 L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance MatrixLinearDecompNs4.primeDef_224 : LieRing (MatrixLinearDecompNs4 L) :=
  { MatrixLinearDecompNs4.val_fld_3578 L with
    bracket := fun x y => (MatrixLinearDecompNs4.v L).symm (ad L ℂ (MatrixLinearDecompNs4.v L x) *ᵥ MatrixLinearDecompNs4.v L y)
    add_lie := fun x y z => by
      apply (MatrixLinearDecompNs4.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, matrix_linear_eq_lem_7480, add_mulVec]
    lie_add := fun x y z => by
      apply (MatrixLinearDecompNs4.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (MatrixLinearDecompNs4.v L).injective
      simp only [map_zero, matrix_linear_eq_zero_lem_986]
    leibniz_lie := fun x y z => by
      apply (MatrixLinearDecompNs4.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact matrix_linear_eq_lem_128 (L := L) _ _ _ }
instance MatrixLinearDecompNs4.la : LieAlgebra ℂ (MatrixLinearDecompNs4 L) :=
  { MatrixLinearDecompNs4.computable_eq_lem_4 L with
    lie_smul := fun c x y => by
      apply (MatrixLinearDecompNs4.v L).injective
      show MatrixLinearDecompNs4.v L ((MatrixLinearDecompNs4.v L).symm (ad L ℂ (MatrixLinearDecompNs4.v L x) *ᵥ MatrixLinearDecompNs4.v L (c • y))) =
        MatrixLinearDecompNs4.v L (c • (MatrixLinearDecompNs4.v L).symm (ad L ℂ (MatrixLinearDecompNs4.v L x) *ᵥ MatrixLinearDecompNs4.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem MatrixLinearDecompNs4.matrix_linear_le_of_matrix_lem_2 (x y : MatrixLinearDecompNs4 L) : MatrixLinearDecompNs4.v L ⁅x, y⁆ = ad L ℂ (MatrixLinearDecompNs4.v L x) *ᵥ MatrixLinearDecompNs4.v L y :=
  LinearEquiv.apply_symm_apply _ _

theorem MatrixLinearDecompNs4.matrixLinearDef_2 (x y : MatrixLinearDecompNs4 L) : killingForm ℂ (MatrixLinearDecompNs4 L) x y = MatrixLinearDecompNs4.v L x ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ MatrixLinearDecompNs4.v L y := by
  rw [killingForm_apply_apply, matrix_linear_eq_lem_12614]
  have h : (LieAlgebra.ad ℂ (MatrixLinearDecompNs4 L) x ∘ₗ LieAlgebra.ad ℂ (MatrixLinearDecompNs4 L) y) =
      (MatrixLinearDecompNs4.v L).symm.conj (Matrix.toLin' (ad L ℂ (MatrixLinearDecompNs4.v L x) * ad L ℂ (MatrixLinearDecompNs4.v L y))) := by
    apply LinearMap.ext; intro w
    apply (MatrixLinearDecompNs4.v L).injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply, MatrixLinearDecompNs4.matrix_linear_le_of_matrix_lem_2, mulVec_mulVec]
  rw [h, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem MatrixLinearDecompNs4.ideal_eq_zero_of_det_lem (hk : (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0) : LieAlgebra.IsKilling ℂ (MatrixLinearDecompNs4 L) := by
  refine ⟨?_⟩
  ext x
  rw [LieIdeal.mem_killingCompl]
  constructor
  · intro h
    have h1 : matrix_linear_mem_lem_2370 L ℂ *ᵥ MatrixLinearDecompNs4.v L x = 0 := by
      funext i
      have := h ((MatrixLinearDecompNs4.v L).symm (Pi.single i 1)) (LieSubmodule.mem_top _)
      rw [MatrixLinearDecompNs4.matrixLinearDef_2, LinearEquiv.apply_symm_apply] at this
      simpa [dotProduct, Pi.single_apply] using this
    have hu : IsUnit (matrix_linear_mem_lem_2370 L ℂ).det := isUnit_iff_ne_zero.2 hk
    have : MatrixLinearDecompNs4.v L x = 0 := by
      have e : (matrix_linear_mem_lem_2370 L ℂ)⁻¹ *ᵥ (matrix_linear_mem_lem_2370 L ℂ *ᵥ MatrixLinearDecompNs4.v L x) = MatrixLinearDecompNs4.v L x := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rw [← e, h1, mulVec_zero]
    refine (LieSubmodule.mem_bot x).2 ?_
    exact (MatrixLinearDecompNs4.v L).injective (this.trans (map_zero _).symm)
  · intro h y _
    rw [(LieSubmodule.mem_bot x).1 h, map_zero]

end SchemeSetting

section Decomp
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

structure MatrixLinearDecompNs (T : Submodule ℂ (Fin n → ℂ)) (m : ℕ) (z : Fin m → Fin n → ℂ) (α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ) : Prop where
  matrixLinearDef_184 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0
  cen : ∀ y, (∀ s ∈ T, ad L ℂ s *ᵥ y = 0) → y ∈ T
  norm_le_of_matrix_abs_lem_2 : ∀ s ∈ T, ∀ i, ad L ℂ s *ᵥ z i = α i s • z i
  artin_galois_le_of_submodule_sum_lem : ∀ y, ∃ c : Fin m → ℂ, y - ∑ i, c i • z i ∈ T
  ind : ∀ c : Fin m → ℂ, ∑ i, c i • z i ∈ T → c = 0

variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem PolynomialRingsNs2058.sum_zmod_eq_lem (i : Fin m) (a : ℂ) (w : Fin m → Fin n → ℂ) :
    ∑ k, (Pi.single i a : Fin m → ℂ) k • w k = a • w i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem MatrixLinearDecompNs.wittSubspaceDef_564 (hd : MatrixLinearDecompNs L T m z α) (i : Fin m) (a : ℂ) (h : a • z i ∈ T) : a = 0 := by
  have := congrFun (hd.ind (Pi.single i a) (by rwa [PolynomialRingsNs2058.sum_zmod_eq_lem])) i
  simpa using this

theorem MatrixLinearDecompNs.matrix_eq_of_val_lem (hd : MatrixLinearDecompNs L T m z α) {i j : Fin m} (hij : i ≠ j) (a b : ℂ) (h : a • z i + b • z j ∈ T) :
    a = 0 ∧ b = 0 := by
  have e := hd.ind (Pi.single i a + Pi.single j b) (by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, PolynomialRingsNs2058.sum_zmod_eq_lem]; exact h)
  have e1 := congrFun e i
  have e2 := congrFun e j
  simp [hij, Ne.symm hij] at e1 e2
  exact ⟨e1, e2⟩

theorem MatrixLinearDecompNs.prod_ne_zero_lem_6 (hd : MatrixLinearDecompNs L T m z α) (i : Fin m) : z i ≠ 0 := by
  intro h0
  have := hd.wittSubspaceDef_564 i 1 (by rw [one_smul, h0]; exact T.zero_mem)
  exact one_ne_zero this

theorem MatrixLinearDecompNs.nz (hd : MatrixLinearDecompNs L T m z α) (i : Fin m) : ∃ s ∈ T, α i s ≠ 0 := by
  by_contra hc
  push Not at hc
  have hz : z i ∈ T := hd.cen _ fun s hs => by rw [hd.norm_le_of_matrix_abs_lem_2 s hs i, hc s hs, zero_smul]
  exact one_ne_zero (hd.wittSubspaceDef_564 i 1 (by rwa [one_smul]))

def MatrixLinearDecompNs2 (matrixLinearDef_184 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : LieSubalgebra ℂ (MatrixLinearDecompNs4 L) :=
  { T.comap (MatrixLinearDecompNs4.v L).toLinearMap with
    lie_mem' := fun {a b} ha hb => by
      show MatrixLinearDecompNs4.v L ⁅a, b⁆ ∈ T
      rw [MatrixLinearDecompNs4.matrix_linear_le_of_matrix_lem_2, matrixLinearDef_184 (MatrixLinearDecompNs4.v L a) ha (MatrixLinearDecompNs4.v L b) hb]; exact T.zero_mem }

theorem MatrixLinearDecompNs2.convex_measure_mem_lem_12 (matrixLinearDef_184 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) (a : MatrixLinearDecompNs4 L) :
    a ∈ MatrixLinearDecompNs2 (L := L) matrixLinearDef_184 ↔ MatrixLinearDecompNs4.v L a ∈ T := Iff.rfl

instance MatrixLinearDecompNs2.val_fld_4522 (matrixLinearDef_184 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : IsLieAbelian (MatrixLinearDecompNs2 (L := L) matrixLinearDef_184) :=
  ⟨fun a b => by
    apply Subtype.ext
    apply (MatrixLinearDecompNs4.v L).injective
    rw [LieSubalgebra.coe_bracket, MatrixLinearDecompNs4.matrix_linear_le_of_matrix_lem_2, matrixLinearDef_184 (MatrixLinearDecompNs4.v L a) a.2 (MatrixLinearDecompNs4.v L b) b.2]
    simp⟩

theorem MatrixLinearDecompNs.matrix_linear_eq_lem_7380 (hd : MatrixLinearDecompNs L T m z α) : (MatrixLinearDecompNs2 hd.matrixLinearDef_184).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  obtain ⟨c, hc⟩ := hd.artin_galois_le_of_submodule_sum_lem (MatrixLinearDecompNs4.v L x)
  have key : ∀ i, ∀ s ∈ T, c i * α i s = 0 := by
    intro i s hs
    have h1 := hx ((MatrixLinearDecompNs4.v L).symm s) (by rw [MatrixLinearDecompNs2.convex_measure_mem_lem_12, LinearEquiv.apply_symm_apply]; exact hs)
    rw [MatrixLinearDecompNs2.convex_measure_mem_lem_12, MatrixLinearDecompNs4.matrix_linear_le_of_matrix_lem_2, LinearEquiv.apply_symm_apply, matrix_eq_lem_1910] at h1
    have h2 : ad L ℂ s *ᵥ MatrixLinearDecompNs4.v L x ∈ T := by simpa using T.neg_mem h1
    have h3 : ad L ℂ s *ᵥ MatrixLinearDecompNs4.v L x = ∑ i, (c i * α i s) • z i := by
      have : MatrixLinearDecompNs4.v L x = (MatrixLinearDecompNs4.v L x - ∑ i, c i • z i) + ∑ i, c i • z i := by abel
      rw [this, mulVec_add, hd.matrixLinearDef_184 _ hs _ hc, zero_add, mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, hd.norm_le_of_matrix_abs_lem_2 s hs i, smul_smul]
    rw [h3] at h2
    exact congrFun (hd.ind _ h2) i
  have c0 : c = 0 := by
    funext i
    obtain ⟨s, hs, coeff_ne_zero_of_val_lem⟩ := hd.nz i
    exact (mul_eq_zero.1 (key i s hs)).resolve_right coeff_ne_zero_of_val_lem
  rw [MatrixLinearDecompNs2.convex_measure_mem_lem_12]
  simpa [c0] using hc

theorem MatrixLinearDecompNs.convex_measure_mem_lem_12 (hd : MatrixLinearDecompNs L T m z α) (χ : MatrixLinearDecompNs2 hd.matrixLinearDef_184 → ℂ) (i : Fin m) (hχ : ∀ h, χ h = α i (MatrixLinearDecompNs4.v L h)) :
    (MatrixLinearDecompNs4.v L).symm (z i) ∈ genWeightSpace (MatrixLinearDecompNs4 L) χ := by
  rw [mem_genWeightSpace]
  intro h
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply, hχ]
  apply (MatrixLinearDecompNs4.v L).injective
  rw [map_sub, map_smul, LieSubalgebra.coe_bracket_of_module, MatrixLinearDecompNs4.matrix_linear_le_of_matrix_lem_2, LinearEquiv.apply_symm_apply, map_zero,
    hd.norm_le_of_matrix_abs_lem_2 (MatrixLinearDecompNs4.v L h) h.2 i, sub_self]

def MatrixLinearDecompNs.convexMeasureDef_8 (hd : MatrixLinearDecompNs L T m z α) (i : Fin m) : Weight ℂ (MatrixLinearDecompNs2 hd.matrixLinearDef_184) (MatrixLinearDecompNs4 L) where
  toFun h := α i (MatrixLinearDecompNs4.v L h)
  genWeightSpace_ne_bot' := by
    intro h0
    have h1 := hd.convex_measure_mem_lem_12 _ i fun _ => rfl
    rw [h0, LieSubmodule.mem_bot] at h1
    apply hd.prod_ne_zero_lem_6 i
    simpa using congrArg (MatrixLinearDecompNs4.v L) h1

theorem MatrixLinearDecompNs.matrix_linear_eq_lem_7692 (hd : MatrixLinearDecompNs L T m z α) (i : Fin m) (h : MatrixLinearDecompNs2 hd.matrixLinearDef_184) : hd.convexMeasureDef_8 i h = α i (MatrixLinearDecompNs4.v L h) := rfl

theorem MatrixLinearDecompNs.matrix_linear_eq_lem_10326 (hd : MatrixLinearDecompNs L T m z α) (i : Fin m) : (hd.convexMeasureDef_8 i).IsNonZero := by
  intro h0
  obtain ⟨s, hs, coeff_ne_zero_of_val_lem⟩ := hd.nz i
  have := congrFun h0 ⟨(MatrixLinearDecompNs4.v L).symm s, by rw [MatrixLinearDecompNs2.convex_measure_mem_lem_12, LinearEquiv.apply_symm_apply]; exact hs⟩
  apply coeff_ne_zero_of_val_lem
  simpa [MatrixLinearDecompNs.matrix_linear_eq_lem_7692] using this

end Decomp

section Roots
open LieAlgebra.IsKilling

theorem PolynomialRingsNs2058.matrix_linear_le_lem_1662 {K MatrixLinearNs1324 : Type} [Field K] [CharZero K] [LieRing MatrixLinearNs1324] [LieAlgebra K MatrixLinearNs1324] [LieAlgebra.IsKilling K MatrixLinearNs1324]
    [FiniteDimensional K MatrixLinearNs1324] {H : LieSubalgebra K MatrixLinearNs1324} [H.IsCartanSubalgebra] [IsTriangularizable K H MatrixLinearNs1324]
    (α β : Weight K H MatrixLinearNs1324) (hα : α.IsNonZero) : chainLength α β + 1 ≤ Module.finrank K MatrixLinearNs1324 := by
  classical
  let f : Finset.Icc (-(chainBotCoeff α β : ℤ)) (chainTopCoeff α β) → (H → K) := fun k => (k : ℤ) • (α : H → K) + β
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨h, hh⟩ : ∃ h, α h ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hα (funext hc)
    have := congrFun hab h
    simp only [f, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, add_left_inj] at this
    have e : ((a : ℤ) : K) = (b : ℤ) := mul_right_cancel₀ hh this
    exact Subtype.ext (by exact_mod_cast e)
  have hind : iSupIndep fun k => ((genWeightSpace MatrixLinearNs1324 (f k) : LieSubmodule K H MatrixLinearNs1324) : Submodule K MatrixLinearNs1324) :=
    (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace (R := K) (L := H) (M := MatrixLinearNs1324))).comp hf
  have coeff_ne_zero_of_val_lem : ∀ k, ((genWeightSpace MatrixLinearNs1324 (f k) : LieSubmodule K H MatrixLinearNs1324) : Submodule K MatrixLinearNs1324) ≠ ⊥ := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    have := (rootSpace_zsmul_add_ne_bot_iff α β hα k).2 ⟨hk.2, by omega⟩
    rwa [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at this
  have h1 := hind.subtype_ne_bot_le_finrank
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv coeff_ne_zero_of_val_lem), Fintype.card_coe, Int.card_Icc] at h1
  rw [← chainTopCoeff_add_chainBotCoeff]
  omega

variable {n : ℕ} {L : MatrixMatrixSumStruct n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem MatrixLinearDecompNs.inj (hd : MatrixLinearDecompNs L T m z α) (hk : (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0) (i j : Fin m) (h : ∀ s ∈ T, α i s = α j s) :
    i = j := by
  haveI := MatrixLinearDecompNs4.ideal_eq_zero_of_det_lem L hk
  haveI := hd.matrix_linear_eq_lem_7380
  by_contra hij
  have h1 := finrank_rootSpace_eq_one (hd.convexMeasureDef_8 i) (hd.matrix_linear_eq_lem_10326 i)
  have hi : (MatrixLinearDecompNs4.v L).symm (z i) ∈ rootSpace (MatrixLinearDecompNs2 hd.matrixLinearDef_184) (hd.convexMeasureDef_8 i) := hd.convex_measure_mem_lem_12 _ i fun _ => rfl
  have hj : (MatrixLinearDecompNs4.v L).symm (z j) ∈ rootSpace (MatrixLinearDecompNs2 hd.matrixLinearDef_184) (hd.convexMeasureDef_8 i) :=
    hd.convex_measure_mem_lem_12 _ j fun x => by rw [MatrixLinearDecompNs.matrix_linear_eq_lem_7692]; exact h _ x.2
  have matrix_linear_eq_zero_lem_1390 : (⟨_, hi⟩ : rootSpace (MatrixLinearDecompNs2 hd.matrixLinearDef_184) (hd.convexMeasureDef_8 i)) ≠ 0 := by
    intro h0
    apply hd.prod_ne_zero_lem_6 i
    have := congrArg (fun x : rootSpace (MatrixLinearDecompNs2 hd.matrixLinearDef_184) (hd.convexMeasureDef_8 i) => MatrixLinearDecompNs4.v L (x : MatrixLinearDecompNs4 L)) h0
    simpa using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ matrix_linear_eq_zero_lem_1390).1 h1 ⟨_, hj⟩
  have e := congrArg (fun x : rootSpace (MatrixLinearDecompNs2 hd.matrixLinearDef_184) (hd.convexMeasureDef_8 i) => MatrixLinearDecompNs4.v L (x : MatrixLinearDecompNs4 L)) hc
  simp only [LieSubmodule.coe_smul, map_smul, LinearEquiv.apply_symm_apply] at e
  have := hd.matrix_eq_of_val_lem hij c (-1) (by rw [e, neg_one_smul, add_neg_cancel]; exact T.zero_mem)
  exact one_ne_zero (neg_eq_zero.1 this.2)

theorem MatrixLinearDecompNs.abs_le_of_det_lem_2 (hd : MatrixLinearDecompNs L T m z α) (hk : (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0) (i j : Fin m)
    (hneg : ∀ s ∈ T, α j s = -α i s) (hkf : z i ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ z j ≠ 0) :
    α i (ad L ℂ (z i) *ᵥ z j) ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * α k (ad L ℂ (z i) *ᵥ z j) = a * α i (ad L ℂ (z i) *ᵥ z j) ∧
      |a| ≤ n := by
  haveI := MatrixLinearDecompNs4.ideal_eq_zero_of_det_lem L hk
  haveI := hd.matrix_linear_eq_lem_7380
  set H := MatrixLinearDecompNs2 hd.matrixLinearDef_184
  have he : (MatrixLinearDecompNs4.v L).symm (z i) ∈ rootSpace H (hd.convexMeasureDef_8 i) := hd.convex_measure_mem_lem_12 _ i fun _ => rfl
  have hf : (MatrixLinearDecompNs4.v L).symm (z j) ∈ rootSpace H (-(hd.convexMeasureDef_8 i)) :=
    hd.convex_measure_mem_lem_12 _ j fun x => by rw [Pi.neg_apply, MatrixLinearDecompNs.matrix_linear_eq_lem_7692]; exact (hneg _ x.2).symm
  have hl := lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
  obtain ⟨t, ht⟩ : ∃ t : H, t = (cartanEquivDual H).symm (hd.convexMeasureDef_8 i) := ⟨_, rfl⟩
  rw [← ht] at hl
  have hc : ad L ℂ (z i) *ᵥ z j = (z i ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ z j) • MatrixLinearDecompNs4.v L (t : MatrixLinearDecompNs4 L) := by
    have := congrArg (MatrixLinearDecompNs4.v L) hl
    rwa [MatrixLinearDecompNs4.matrix_linear_le_of_matrix_lem_2, map_smul, MatrixLinearDecompNs4.matrixLinearDef_2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  have hti : hd.convexMeasureDef_8 i t ≠ 0 := by rw [ht]; exact root_apply_cartanEquivDual_symm_ne_zero (hd.matrix_linear_eq_lem_10326 i)
  have zmodDef_48 : ∀ k, α k (ad L ℂ (z i) *ᵥ z j) = (z i ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ z j) * hd.convexMeasureDef_8 k t := by
    intro k; rw [hc, map_smul, smul_eq_mul, MatrixLinearDecompNs.matrix_linear_eq_lem_7692]
  refine ⟨by rw [zmodDef_48]; exact mul_ne_zero hkf hti, fun k => ?_⟩
  refine ⟨(chainLength (hd.convexMeasureDef_8 i) (hd.convexMeasureDef_8 k) : ℤ) - 2 * chainTopCoeff (hd.convexMeasureDef_8 i) (hd.convexMeasureDef_8 k), ?_, ?_⟩
  · have matrix_linear_eq_lem_10524 := apply_coroot_eq_cast' (hd.convexMeasureDef_8 i) (hd.convexMeasureDef_8 k)
    have h_finrank_le_hyp_130 : (hd.convexMeasureDef_8 k) (coroot (hd.convexMeasureDef_8 i)) = 2 * (hd.convexMeasureDef_8 i t)⁻¹ * hd.convexMeasureDef_8 k t := by
      have hcd : coroot (hd.convexMeasureDef_8 i) = 2 • ((hd.convexMeasureDef_8 i) t)⁻¹ • t := by rw [ht]; rfl
      have e1 : (hd.convexMeasureDef_8 k) (coroot (hd.convexMeasureDef_8 i)) = Weight.toLinear ℂ H (MatrixLinearDecompNs4 L) (hd.convexMeasureDef_8 k) (coroot (hd.convexMeasureDef_8 i)) := rfl
      have e2 : (hd.convexMeasureDef_8 k) t = Weight.toLinear ℂ H (MatrixLinearDecompNs4 L) (hd.convexMeasureDef_8 k) t := rfl
      rw [e1, e2, hcd, map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    rw [zmodDef_48, zmodDef_48, ← matrix_linear_eq_lem_10524, h_finrank_le_hyp_130]
    field_simp
  · have h1 := PolynomialRingsNs2058.matrix_linear_le_lem_1662 (hd.convexMeasureDef_8 i) (hd.convexMeasureDef_8 k) (hd.matrix_linear_eq_lem_10326 i)
    have h2 := chainTopCoeff_le_chainLength (hd.convexMeasureDef_8 i) (hd.convexMeasureDef_8 k)
    have h3 : Module.finrank ℂ (MatrixLinearDecompNs4 L) = n := by
      show Module.finrank ℂ (Fin n → ℂ) = n
      simp
    rw [h3] at h1
    rw [abs_le]; constructor <;> omega

end Roots

section FinrankLinIndepSubmoduleStruct2
open Polynomial
variable {n : ℕ}

theorem PolynomialRingsNs2058.abs_eq_lem_812 (Δ : CoreArithmeticNs1920 n ℂ) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) (k : ℕ) : (Δ ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_13082 (Δ : CoreArithmeticNs1920 n ℂ) (p : ℂ[X]) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) :
    aeval Δ p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
      PolynomialRingsNs2058.abs_eq_lem_812 Δ h, smul_smul]

def PolynomialRingsNs2058.idealSumDef (Δ : CoreArithmeticNs1920 n ℂ) (S : Finset ℂ) (l : ℂ) : CoreArithmeticNs1920 n ℂ := aeval Δ (Lagrange.basis S id l)

theorem PolynomialRingsNs2058.sum_eq_zero_lem_34 (Δ : CoreArithmeticNs1920 n ℂ) {S : Finset ℂ} (hS : S.Nonempty) : ∑ l ∈ S, PolynomialRingsNs2058.idealSumDef Δ S l = 1 := by
  simp only [PolynomialRingsNs2058.idealSumDef, ← map_sum]
  rw [Lagrange.sum_basis (Set.injOn_id _) hS, map_one]

theorem PolynomialRingsNs2058.matrix_linear_eq_zero_lem_1572 (Δ : CoreArithmeticNs1920 n ℂ) {S : Finset ℂ} (hn : aeval Δ (Lagrange.nodal S id) = 0) {l : ℂ} (hl : l ∈ S) :
    (Δ - l • 1) * PolynomialRingsNs2058.idealSumDef Δ S l = 0 := by
  have e1 : Δ - l • 1 = aeval Δ (X - C l) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have e2 : (X - C l) * Lagrange.basis S id l = C (Lagrange.nodalWeight S id l) * Lagrange.nodal S id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hl, Lagrange.nodal_eq_mul_nodal_erase hl]
    have hx : (X - C l : ℂ[X]) ≠ 0 := X_sub_C_ne_zero l
    simp only [id_eq]
    rw [mul_div_cancel_left₀ _ hx]
    ring
  rw [e1, PolynomialRingsNs2058.idealSumDef, ← map_mul, e2, map_mul, hn, mul_zero]

theorem PolynomialRingsNs2058.core_arithmetic_eq_lem_6962 (Δ : CoreArithmeticNs1920 n ℂ) {S : Finset ℂ} {l μ : ℂ} (hl : l ∈ S) (hμ : μ ∈ S) {v : Fin n → ℂ}
    (h : Δ *ᵥ v = μ • v) : PolynomialRingsNs2058.idealSumDef Δ S l *ᵥ v = if μ = l then v else 0 := by
  rw [PolynomialRingsNs2058.idealSumDef, PolynomialRingsNs2058.matrix_linear_eq_lem_13082 Δ _ h]
  split_ifs with hm
  · subst hm
    have := Lagrange.eval_basis_self (s := S) (v := (id : ℂ → ℂ)) (Set.injOn_id _) hl
    simp only [id_eq] at this
    rw [this, one_smul]
  · have := Lagrange.eval_basis_of_ne (s := S) (v := id) (Ne.symm hm) hμ
    simp only [id] at this
    rw [this, zero_smul]

end FinrankLinIndepSubmoduleStruct2

section Delta
open Polynomial
variable {n : ℕ} (δ : CoreArithmeticNs1920 n ℚ)

def PolynomialRingsNs2058.supp_coeff_eq_lem_16 : CoreArithmeticNs1920 n ℂ := δ.map (Rat.cast : ℚ → ℂ)
def PolynomialRingsNs2058.coreArithmeticDef_62 : Finset ℂ := ((minpoly ℚ δ).aroots ℂ).toFinset
def PolynomialRingsNs2058.E (l : ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ - l • 1).mulVecLin

theorem PolynomialRingsNs2058.combinatorics_graph_iff_lem_114 {l : ℂ} {v : Fin n → ℂ} : v ∈ PolynomialRingsNs2058.E δ l ↔ PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ *ᵥ v = l • v := by
  rw [PolynomialRingsNs2058.E, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_13336 (p : ℚ[X]) : aeval (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) p = (aeval δ p).map (Rat.cast : ℚ → ℂ) := by
  have h := Polynomial.aeval_algHom_apply ((Algebra.ofId ℚ ℂ).mapMatrix (m := Fin n)) δ p
  have e : ∀ M : CoreArithmeticNs1920 n ℚ, (Algebra.ofId ℚ ℂ).mapMatrix M = M.map (Rat.cast : ℚ → ℂ) := fun M => by
    ext i j; simp
  rw [e, e] at h
  exact h

theorem PolynomialRingsNs2058.int : IsIntegral ℚ δ := IsIntegral.of_finite ℚ δ

theorem PolynomialRingsNs2058.separable_eq_lem : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _

theorem PolynomialRingsNs2058.matrix_linear_eq_of_separable_lem (hsep : (minpoly ℚ δ).Separable) :
    Lagrange.nodal (PolynomialRingsNs2058.coreArithmeticDef_62 δ) id = (minpoly ℚ δ).map (algebraMap ℚ ℂ) := by
  classical
  have h_step_hyp_18768 := (minpoly.monic (PolynomialRingsNs2058.int δ)).map (algebraMap ℚ ℂ)
  have hcard := splits_iff_card_roots.1 (PolynomialRingsNs2058.separable_eq_lem δ)
  have mvpoly_poly_tot_deg_le_lem_206 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_hyp_18768 hcard
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots hsep.map
  rw [Lagrange.nodal_eq, PolynomialRingsNs2058.coreArithmeticDef_62, aroots_def, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
  simpa using mvpoly_poly_tot_deg_le_lem_206

theorem PolynomialRingsNs2058.matrix_linear_iff_of_separable_lem (hsep : (minpoly ℚ δ).Separable) : aeval (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (Lagrange.nodal (PolynomialRingsNs2058.coreArithmeticDef_62 δ) id) = 0 := by
  rw [PolynomialRingsNs2058.matrix_linear_eq_of_separable_lem δ hsep, aeval_map_algebraMap, PolynomialRingsNs2058.matrix_linear_eq_lem_13336, minpoly.aeval]
  ext i j; simp

theorem PolynomialRingsNs2058.supp_iff_lem_4 {l : ℂ} : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ ↔ aeval l (minpoly ℚ δ) = 0 := by
  rw [PolynomialRingsNs2058.coreArithmeticDef_62, Multiset.mem_toFinset, mem_aroots]
  exact ⟨fun h => h.2, fun h => ⟨(minpoly.ne_zero (PolynomialRingsNs2058.int δ)), h⟩⟩

theorem PolynomialRingsNs2058.separable_card_nat_deg_lt_lem (hsep : (minpoly ℚ δ).Separable) : (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card = (minpoly ℚ δ).natDegree := by
  classical
  rw [PolynomialRingsNs2058.coreArithmeticDef_62, aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    splits_iff_card_roots.1 (PolynomialRingsNs2058.separable_eq_lem δ), natDegree_map]

theorem PolynomialRingsNs2058.poly_ne_zero_of_mvpoly_lem_4 (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) : (PolynomialRingsNs2058.coreArithmeticDef_62 δ).Nonempty := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Finset.card_pos, PolynomialRingsNs2058.separable_card_nat_deg_lt_lem δ hsep]
  exact minpoly.natDegree_pos (PolynomialRingsNs2058.int δ)

theorem PolynomialRingsNs2058.matrix_linear_exists_lem_936 {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) : ∃ v ≠ 0, PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ *ᵥ v = l • v := by
  have h1 : aeval l δ.charpoly = 0 := by
    obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
    rw [hq, map_mul, (PolynomialRingsNs2058.supp_iff_lem_4 δ).1 hl, zero_mul]
  have h2 : (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ).charpoly.eval l = 0 := by
    have e : PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ = δ.map (Rat.castHom ℂ) := rfl
    have e2 : (Rat.castHom ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [e, Matrix.charpoly_map, eval_map, e2, ← aeval_def]
    exact h1
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h2
  obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := h2
  refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at h
  rw [← h]
  simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem PolynomialRingsNs2058.matrix_linear_mem_of_separable_lem (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) (y : Fin n → ℂ) :
    PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ y ∈ PolynomialRingsNs2058.E δ l := by
  have h := congrArg (· *ᵥ y) (PolynomialRingsNs2058.matrix_linear_eq_zero_lem_1572 (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.matrix_linear_iff_of_separable_lem δ hsep) hl)
  simp only [← mulVec_mulVec, zero_mulVec] at h
  rw [PolynomialRingsNs2058.E, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact h

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_12344 {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) {v : Fin n → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ PolynomialRingsNs2058.E δ l) :
    PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ v = v := by
  rw [PolynomialRingsNs2058.core_arithmetic_eq_lem_6962 _ hl hl ((PolynomialRingsNs2058.combinatorics_graph_iff_lem_114 δ).1 core_arithmetic_eq_lem_15176), if_pos rfl]

theorem PolynomialRingsNs2058.matrix_linear_eq_zero_lem_1184 {l μ : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) (hμ : μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) (coeff_ne_zero_of_val_lem : μ ≠ l) {v : Fin n → ℂ}
    (core_arithmetic_eq_lem_15176 : v ∈ PolynomialRingsNs2058.E δ μ) : PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ v = 0 := by
  rw [PolynomialRingsNs2058.core_arithmetic_eq_lem_6962 _ hl hμ ((PolynomialRingsNs2058.combinatorics_graph_iff_lem_114 δ).1 core_arithmetic_eq_lem_15176), if_neg coeff_ne_zero_of_val_lem]

theorem PolynomialRingsNs2058.finrank_eq_of_separable_lem (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) :
    (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l).trace = (Module.finrank ℂ (PolynomialRingsNs2058.E δ l) : ℂ) := by
  have hp : LinearMap.IsProj (PolynomialRingsNs2058.E δ l) (Matrix.toLin' (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l)) :=
    ⟨fun y => by rw [Matrix.toLin'_apply]; exact PolynomialRingsNs2058.matrix_linear_mem_of_separable_lem δ hsep hl y,
     fun v core_arithmetic_eq_lem_15176 => by rw [Matrix.toLin'_apply]; exact PolynomialRingsNs2058.matrix_linear_eq_lem_12344 δ hl core_arithmetic_eq_lem_15176⟩
  rw [← Matrix.trace_toLin'_eq, hp.trace]

theorem PolynomialRingsNs2058.finrank_sum_mem_of_separable_lem (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) :
    ∑ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, Module.finrank ℂ (PolynomialRingsNs2058.E δ l) = n := by
  have h := congrArg Matrix.trace (PolynomialRingsNs2058.sum_eq_zero_lem_34 (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.poly_ne_zero_of_mvpoly_lem_4 δ hsep hn))
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl fun l hl => PolynomialRingsNs2058.finrank_eq_of_separable_lem δ hsep hl] at h
  exact_mod_cast h

end Delta

section CoreArithmeticNs2664
variable {n : ℕ}

def PolynomialRingsNs2058.coeff_deg_sum_mem_lem (x : Fin n → ℚ) : Fin n → ℂ := fun i => ((x i : ℝ) : ℂ)

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_3370 (x : Fin n → ℚ) (i : Fin n) : PolynomialRingsNs2058.coeff_deg_sum_mem_lem x i = (x i : ℂ) := by
  simp [PolynomialRingsNs2058.coeff_deg_sum_mem_lem]

theorem PolynomialRingsNs2058.submodule_matrix_abs_eq_zero_lem (q : ℚ) (z : ℂ) : (q : ℂ) * z = q • z := by
  rw [Rat.smul_def]

theorem PolynomialRingsNs2058.submodule_abs_eq_zero_of_matrix_lem {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℚ) (v : Fin n → ℂ) (h : M.map (Rat.cast : ℚ → ℂ) *ᵥ v = 0) :
    v ∈ Submodule.span ℂ (PolynomialRingsNs2058.coeff_deg_sum_mem_lem '' {a | M *ᵥ a = 0}) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let F := Finset.univ.biUnion fun i => (b.repr (v i)).support
  let w : _ → Fin n → ℚ := fun k i => b.repr (v i) k
  have hw : ∀ k, M *ᵥ w k = 0 := by
    intro k; funext q
    have := congrArg (fun u => b.repr (u q) k) h
    simp only [Pi.zero_apply, map_zero, Finsupp.coe_zero, Matrix.mulVec, dotProduct, Matrix.map_apply,
      PolynomialRingsNs2058.submodule_matrix_abs_eq_zero_lem, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at this
    exact this
  have core_arithmetic_eq_lem_15176 : v = ∑ k ∈ F, b k • PolynomialRingsNs2058.coeff_deg_sum_mem_lem (w k) := by
    funext i
    have e := b.linearCombination_repr (v i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (v i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (b k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, PolynomialRingsNs2058.matrix_linear_eq_lem_3370, mul_comm, PolynomialRingsNs2058.submodule_matrix_abs_eq_zero_lem]
  rw [core_arithmetic_eq_lem_15176]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w k, hw k, rfl⟩)

theorem PolynomialRingsNs2058.lin_indep_eq_lem_16 {r : ℕ} (u : Fin r → Fin n → ℚ) (hu : LinearIndependent ℚ u) :
    LinearIndependent ℂ fun k => PolynomialRingsNs2058.coeff_deg_sum_mem_lem (u k) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg k
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ (g k)]
  intro φ
  refine hu (fun k => φ (g k)) ?_ k
  funext i
  have := congrArg (fun u => φ (u i)) hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PolynomialRingsNs2058.matrix_linear_eq_lem_3370, Pi.zero_apply, map_zero, map_sum] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (g k), PolynomialRingsNs2058.submodule_matrix_abs_eq_zero_lem, map_smul, smul_eq_mul, mul_comm]

theorem PolynomialRingsNs2058.finrank_submodule_le_lem_22 (W : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ W ≤ Module.finrank ℂ (Submodule.span ℂ (PolynomialRingsNs2058.coeff_deg_sum_mem_lem '' (W : Set (Fin n → ℚ)))) := by
  let combinatoricsGraphDef_180 := Module.finBasis ℚ W
  have hli := PolynomialRingsNs2058.lin_indep_eq_lem_16 (fun k => (combinatoricsGraphDef_180 k : Fin n → ℚ)) (combinatoricsGraphDef_180.linearIndependent.map' W.subtype W.ker_subtype)
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  rw [← h1]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨_, (combinatoricsGraphDef_180 k).2, rfl⟩

end CoreArithmeticNs2664

section Setup
open Polynomial
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (δ : CoreArithmeticNs1920 n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))

structure PolynomialRingsNs2058.AbelianHeightsNs16 : Prop where
  hk : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0
  hδ : ∀ x, δ * ad L ℚ x = ad L ℚ (δ *ᵥ x) * δ
  diff_det_eq_of_matrix_lem_6 : δ.det ≠ 0
  ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  hc : (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) = 𝔱
  hsep : (minpoly ℚ δ).Separable
  hreg : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  hn : 0 < n

variable {L δ 𝔱}

def PolynomialRingsNs2058.T (𝔱 : Submodule ℚ (Fin n → ℚ)) : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (PolynomialRingsNs2058.coeff_deg_sum_mem_lem '' (𝔱 : Set (Fin n → ℚ)))

theorem PolynomialRingsNs2058.core_arithmetic_eq_lem_24296 (x : Fin n → ℚ) : PolynomialRingsNs2058.coeff_deg_sum_mem_lem x = fun i => (x i : ℂ) := funext fun i => PolynomialRingsNs2058.matrix_linear_eq_lem_3370 x i

theorem PolynomialRingsNs2058.matrix_eq_lem_2530 (x : Fin n → ℚ) : ad L ℂ (PolynomialRingsNs2058.coeff_deg_sum_mem_lem x) = (ad L ℚ x).map (Rat.cast : ℚ → ℂ) := by
  ext i j
  simp [ad, PolynomialRingsNs2058.matrix_linear_eq_lem_3370, Matrix.sum_apply]

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_9414 (x : Fin n → ℚ) : PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ *ᵥ PolynomialRingsNs2058.coeff_deg_sum_mem_lem x = PolynomialRingsNs2058.coeff_deg_sum_mem_lem (δ *ᵥ x) := by
  rw [PolynomialRingsNs2058.core_arithmetic_eq_lem_24296, PolynomialRingsNs2058.core_arithmetic_eq_lem_24296]
  funext i
  have h := (Rat.castHom ℂ).map_mulVec δ x i
  simpa [PolynomialRingsNs2058.supp_coeff_eq_lem_16, Function.comp_def] using h.symm

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_10648 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) (v : Fin n → ℂ) : PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ * ad L ℂ v = ad L ℂ (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ *ᵥ v) * PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ := by
  let f : (Fin n → ℂ) →ₗ[ℂ] CoreArithmeticNs1920 n ℂ := (LinearMap.mulLeft ℂ (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ)).comp (matrixDef_478 L ℂ)
  let g : (Fin n → ℂ) →ₗ[ℂ] CoreArithmeticNs1920 n ℂ := (LinearMap.mulRight ℂ (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ)).comp ((matrixDef_478 L ℂ).comp (Matrix.toLin' (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ)))
  have hfg : f = g := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    have e : (Pi.basisFun ℂ (Fin n)) i = PolynomialRingsNs2058.coeff_deg_sum_mem_lem (Pi.single i 1) := by
      funext j; simp only [Pi.basisFun_apply, PolynomialRingsNs2058.matrix_linear_eq_lem_3370, Pi.single_apply]; split_ifs <;> simp
    simp only [f, g, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.toLin'_apply,
      e, ← matrix_linear_eq_lem_13338, PolynomialRingsNs2058.matrix_linear_eq_lem_9414, PolynomialRingsNs2058.matrix_eq_lem_2530]
    have h := congrArg (fun M : CoreArithmeticNs1920 n ℚ => M.map (Rat.castHom ℂ)) (hs.hδ (Pi.single i 1))
    rw [Matrix.map_mul, Matrix.map_mul] at h
    simp only [Rat.coe_castHom] at h
    exact h
  have := LinearMap.congr_fun hfg v
  simpa [f, g, ← matrix_linear_eq_lem_13338] using this

theorem PolynomialRingsNs2058.matrix_linear_mem_lem_1478 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ PolynomialRingsNs2058.E δ a) (hw : w ∈ PolynomialRingsNs2058.E δ b) :
    ad L ℂ u *ᵥ w ∈ PolynomialRingsNs2058.E δ (a * b) := by
  rw [PolynomialRingsNs2058.combinatorics_graph_iff_lem_114] at *
  rw [mulVec_mulVec, PolynomialRingsNs2058.matrix_linear_eq_lem_10648 hs, ← mulVec_mulVec, hw, hu, matrix_linear_eq_zero_lem_1314, mulVec_smul, smul_mulVec, smul_smul, mul_comm]

theorem PolynomialRingsNs2058.polynomial_rings_le_lem_1844 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) : PolynomialRingsNs2058.T 𝔱 ≤ PolynomialRingsNs2058.E δ 1 := by
  rw [PolynomialRingsNs2058.T, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, PolynomialRingsNs2058.combinatorics_graph_iff_lem_114, PolynomialRingsNs2058.matrix_linear_eq_lem_9414, (hs.ht a).1 ha, one_smul]

theorem PolynomialRingsNs2058.submodule_le_lem_128 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) : PolynomialRingsNs2058.E δ 1 ≤ PolynomialRingsNs2058.T 𝔱 := by
  intro v core_arithmetic_eq_lem_15176
  rw [PolynomialRingsNs2058.combinatorics_graph_iff_lem_114, one_smul] at core_arithmetic_eq_lem_15176
  have h : (δ - 1).map (Rat.cast : ℚ → ℂ) *ᵥ v = 0 := by
    have e : (δ - 1).map (Rat.cast : ℚ → ℂ) = PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ - 1 := by
      ext i j; simp [PolynomialRingsNs2058.supp_coeff_eq_lem_16, Matrix.one_apply]; split_ifs <;> simp
    rw [e, sub_mulVec, core_arithmetic_eq_lem_15176, one_mulVec, sub_self]
  have := PolynomialRingsNs2058.submodule_abs_eq_zero_of_matrix_lem (δ - 1) v h
  have e2 : {a | (δ - 1) *ᵥ a = 0} = (𝔱 : Set (Fin n → ℚ)) := by
    ext a; simp [sub_mulVec, sub_eq_zero, hs.ht a]
  rwa [e2] at this

theorem PolynomialRingsNs2058.matrix_linear_ne_zero_lem_482 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) : PolynomialRingsNs2058.E δ 1 = PolynomialRingsNs2058.T 𝔱 := le_antisymm (PolynomialRingsNs2058.submodule_le_lem_128 hs) (PolynomialRingsNs2058.polynomial_rings_le_lem_1844 hs)

theorem PolynomialRingsNs2058.matrix_linear_mem_of_submodule_abs_lem_4 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) {μ : ℂ} {v : Fin n → ℂ} (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ *ᵥ v = μ • v) :
    μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ := by
  have e := PolynomialRingsNs2058.matrix_linear_eq_lem_13082 (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (Lagrange.nodal (PolynomialRingsNs2058.coreArithmeticDef_62 δ) id) h
  rw [PolynomialRingsNs2058.matrix_linear_iff_of_separable_lem δ hs.hsep, zero_mulVec, eq_comm, smul_eq_zero] at e
  rcases e with e | e
  · rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at e
    obtain ⟨l, hl, e⟩ := e
    rw [id, sub_eq_zero] at e
    rwa [e]
  · exact absurd e core_arithmetic_eq_lem_15176

theorem PolynomialRingsNs2058.core_arithmetic_ne_zero_lem_128 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) : 𝔱 ≠ ⊥ := by
  intro h0
  have h1 := hs.hc
  rw [h0] at h1
  have : (⨅ x ∈ (⊥ : Submodule ℚ (Fin n → ℚ)), LinearMap.ker (ad L ℚ x).mulVecLin) = ⊤ := by
    apply eq_top_iff.2
    intro y _
    simp only [Submodule.mem_iInf, Submodule.mem_bot, LinearMap.mem_ker]
    rintro x rfl
    simp [sum_eq_zero_lem_176]
  have e := h1.symm.trans this
  have hn := hs.hn
  have : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℚ) ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := by rw [e]; trivial
  rw [Submodule.mem_bot] at this
  have := congrFun this ⟨0, hn⟩
  simp at this

theorem PolynomialRingsNs2058.matrix_zmod_mem_lem (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) : (1 : ℂ) ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (PolynomialRingsNs2058.core_arithmetic_ne_zero_lem_128 hs)
  refine PolynomialRingsNs2058.matrix_linear_mem_of_submodule_abs_lem_4 hs (v := PolynomialRingsNs2058.coeff_deg_sum_mem_lem a) ?_ ?_
  · intro h0; apply ha0; funext i
    have := congrFun h0 i
    rw [PolynomialRingsNs2058.matrix_linear_eq_lem_3370] at this
    simpa using this
  · rw [PolynomialRingsNs2058.matrix_linear_eq_lem_9414, (hs.ht a).1 ha, one_smul]

theorem PolynomialRingsNs2058.finrank_le_lem_208 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) : 1 ≤ Module.finrank ℂ (PolynomialRingsNs2058.E δ l) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := PolynomialRingsNs2058.matrix_linear_exists_lem_936 δ hl
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h0
  apply core_arithmetic_eq_lem_15176
  have : v ∈ PolynomialRingsNs2058.E δ l := (PolynomialRingsNs2058.combinatorics_graph_iff_lem_114 δ).2 h
  rwa [h0, Submodule.mem_bot] at this

theorem PolynomialRingsNs2058.finrank_eq_lem_262 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) (h1 : l ≠ 1) :
    Module.finrank ℂ (PolynomialRingsNs2058.E δ l) = 1 := by
  classical
  have hsum := PolynomialRingsNs2058.finrank_sum_mem_of_separable_lem δ hs.hsep hs.hn
  rw [← Finset.add_sum_erase _ _ (PolynomialRingsNs2058.matrix_zmod_mem_lem hs)] at hsum
  have hr : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (PolynomialRingsNs2058.E δ 1) := by rw [PolynomialRingsNs2058.matrix_linear_ne_zero_lem_482 hs]; exact PolynomialRingsNs2058.finrank_submodule_le_lem_22 𝔱
  have hcard := PolynomialRingsNs2058.separable_card_nat_deg_lt_lem δ hs.hsep
  have hce : ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase 1).card = (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card - 1 := Finset.card_erase_of_mem (PolynomialRingsNs2058.matrix_zmod_mem_lem hs)
  have hreg := hs.hreg
  have hle : ∑ μ ∈ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase 1, Module.finrank ℂ (PolynomialRingsNs2058.E δ μ) ≤ ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase 1).card := by omega
  by_contra coeff_ne_zero_of_val_lem
  have hlt : ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase 1).card < ∑ μ ∈ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase 1, Module.finrank ℂ (PolynomialRingsNs2058.E δ μ) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_lt_sum (fun μ hμ => PolynomialRingsNs2058.finrank_le_lem_208 hs (Finset.mem_of_mem_erase hμ)) ⟨l, Finset.mem_erase.2 ⟨h1, hl⟩, ?_⟩
    have := PolynomialRingsNs2058.finrank_le_lem_208 hs hl
    omega
  omega

end Setup

section IsPrimeZmodLtPred8
open Polynomial
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem PolynomialRingsNs2058.matrix_linear_ne_zero_lem_394 {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) : PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l ≠ 0 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := PolynomialRingsNs2058.matrix_linear_exists_lem_936 δ hl
  intro h0; apply core_arithmetic_eq_lem_15176
  rw [← PolynomialRingsNs2058.matrix_linear_eq_lem_12344 δ hl ((PolynomialRingsNs2058.combinatorics_graph_iff_lem_114 δ).2 h), h0, zero_mulVec]

def PolynomialRingsNs2058.submoduleDef_176 (δ : CoreArithmeticNs1920 n ℚ) (l : ℂ) : Fin n → ℂ :=
  if h : ∃ j, PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ Pi.single j 1 ≠ 0 then PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ Pi.single h.choose 1
  else 0

theorem PolynomialRingsNs2058.matrix_linear_ne_lem_124 {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) : PolynomialRingsNs2058.submoduleDef_176 δ l ≠ 0 := by
  have h : ∃ j, PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply PolynomialRingsNs2058.matrix_linear_ne_zero_lem_394 hl
    ext i j
    have := congrFun (hc j) i
    simpa [Matrix.mulVec_single_one] using this
  rw [PolynomialRingsNs2058.submoduleDef_176, dif_pos h]
  exact h.choose_spec

theorem PolynomialRingsNs2058.matrix_linear_eq_zero_lem_444 (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) : PolynomialRingsNs2058.submoduleDef_176 δ l ∈ PolynomialRingsNs2058.E δ l := by
  rw [PolynomialRingsNs2058.submoduleDef_176]
  split_ifs with h
  · exact PolynomialRingsNs2058.matrix_linear_mem_of_separable_lem δ hsep hl _
  · exact (PolynomialRingsNs2058.E δ l).zero_mem

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_9240 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) (h1 : l ≠ 1) {w : Fin n → ℂ} (hw : w ∈ PolynomialRingsNs2058.E δ l) :
    ∃ c : ℂ, w = c • PolynomialRingsNs2058.submoduleDef_176 δ l := by
  have hz : (⟨_, PolynomialRingsNs2058.matrix_linear_eq_zero_lem_444 hs.hsep hl⟩ : PolynomialRingsNs2058.E δ l) ≠ 0 := fun h0 => PolynomialRingsNs2058.matrix_linear_ne_lem_124 hl (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hz).1 (PolynomialRingsNs2058.finrank_eq_lem_262 hs hl h1) ⟨w, hw⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

def PolynomialRingsNs2058.polynomial_rings_exists_lem_10 (L : MatrixMatrixSumStruct n) (δ : CoreArithmeticNs1920 n ℚ) (l : ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  if h : ∃ k, PolynomialRingsNs2058.submoduleDef_176 δ l k ≠ 0 then
    { toFun := fun y => (ad L ℂ y *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ l) h.choose / PolynomialRingsNs2058.submoduleDef_176 δ l h.choose
      map_add' := fun y y' => by simp only [matrix_linear_eq_lem_7480, add_mulVec, Pi.add_apply, add_div]
      map_smul' := fun c y => by simp only [matrix_linear_eq_zero_lem_1314, smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  else 0

theorem PolynomialRingsNs2058.mvpoly_poly_iff_lem_172 {l c : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) {y : Fin n → ℂ} (h : ad L ℂ y *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ l = c • PolynomialRingsNs2058.submoduleDef_176 δ l) :
    PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ l y = c := by
  have h0 : ∃ k, PolynomialRingsNs2058.submoduleDef_176 δ l k ≠ 0 := by
    by_contra hc; push Not at hc; exact PolynomialRingsNs2058.matrix_linear_ne_lem_124 hl (funext hc)
  rw [PolynomialRingsNs2058.polynomial_rings_exists_lem_10, dif_pos h0]
  show (ad L ℂ y *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ l) h0.choose / PolynomialRingsNs2058.submoduleDef_176 δ l h0.choose = c
  rw [h, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self h0.choose_spec, mul_one]

theorem PolynomialRingsNs2058.matrix_linear_prop_of_matrix_card_lem_2 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) (h1 : l ≠ 1) {s : Fin n → ℂ} (hs' : s ∈ PolynomialRingsNs2058.T 𝔱) :
    ad L ℂ s *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ l = PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ l s • PolynomialRingsNs2058.submoduleDef_176 δ l := by
  have hm : ad L ℂ s *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ l ∈ PolynomialRingsNs2058.E δ l := by
    have := PolynomialRingsNs2058.matrix_linear_mem_lem_1478 hs (a := 1) (b := l) (by rw [PolynomialRingsNs2058.matrix_linear_ne_zero_lem_482 hs]; exact hs') (PolynomialRingsNs2058.matrix_linear_eq_zero_lem_444 hs.hsep hl)
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := PolynomialRingsNs2058.matrix_linear_eq_lem_9240 hs hl h1 hm
  rw [PolynomialRingsNs2058.mvpoly_poly_iff_lem_172 hl hc, hc]

theorem PolynomialRingsNs2058.matrixLinearDef_184 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) {s s' : Fin n → ℂ} (h : s ∈ PolynomialRingsNs2058.T 𝔱) (h' : s' ∈ PolynomialRingsNs2058.T 𝔱) : ad L ℂ s *ᵥ s' = 0 := by
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0 := by
    intro a ha b hb
    have : b ∈ (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) := by rw [hs.hc]; exact hb
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    exact this a ha
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction h' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [PolynomialRingsNs2058.matrix_eq_lem_2530, PolynomialRingsNs2058.core_arithmetic_eq_lem_24296]
      funext i
      have := (Rat.castHom ℂ).map_mulVec (ad L ℚ a) b i
      rw [base a ha b hb] at this
      simpa [Function.comp_def] using this.symm
    | zero => exact mulVec_zero _
    | add y y' _ _ hy hy' => rw [mulVec_add, hy, hy', add_zero]
    | smul c y _ hy => rw [mulVec_smul, hy, smul_zero]
  | zero => rw [sum_eq_zero_lem_176, zero_mulVec]
  | add x x' _ _ hx hx' => rw [matrix_linear_eq_lem_7480, add_mulVec, hx, hx', add_zero]
  | smul c x _ hx => rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, hx, smul_zero]

end IsPrimeZmodLtPred8

section CoreArithmeticNs518
open Polynomial
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem PolynomialRingsNs2058.cen (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) (y : Fin n → ℂ) (hy : ∀ s ∈ PolynomialRingsNs2058.T 𝔱, ad L ℂ s *ᵥ y = 0) : y ∈ PolynomialRingsNs2058.T 𝔱 := by
  classical
  let mvpolyPolyDef_504 := Module.finBasis ℚ 𝔱
  let M : Matrix (Fin (Module.finrank ℚ 𝔱) × Fin n) (Fin n) ℚ := Matrix.of fun p j => ad L ℚ (mvpolyPolyDef_504 p.1 : Fin n → ℚ) p.2 j
  have h1 : M.map (Rat.cast : ℚ → ℂ) *ᵥ y = 0 := by
    funext p
    have := congrFun (hy (PolynomialRingsNs2058.coeff_deg_sum_mem_lem (mvpolyPolyDef_504 p.1)) (Submodule.subset_span ⟨_, (mvpolyPolyDef_504 p.1).2, rfl⟩)) p.2
    rw [PolynomialRingsNs2058.matrix_eq_lem_2530] at this
    simpa [M, Matrix.mulVec, dotProduct, Matrix.map_apply] using this
  have h2 := PolynomialRingsNs2058.submodule_abs_eq_zero_of_matrix_lem M y h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  have hk : ∀ k, ad L ℚ (mvpolyPolyDef_504 k : Fin n → ℚ) *ᵥ a = 0 := by
    intro k; funext i
    have := congrFun (show M *ᵥ a = 0 from ha) (k, i)
    simpa [M, Matrix.mulVec, dotProduct] using this
  show a ∈ 𝔱
  rw [← hs.hc]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  intro x hx
  have e : x = ∑ k, (mvpolyPolyDef_504.repr ⟨x, hx⟩ k) • (mvpolyPolyDef_504 k : Fin n → ℚ) := by
    have := congrArg Subtype.val (mvpolyPolyDef_504.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  rw [e, sum_mem_lem_2116, sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, hk, smul_zero]

def PolynomialRingsNs2058.ArtinGaloisNs46 (δ : CoreArithmeticNs1920 n ℚ) : Finset ℂ := (PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase 1
def PolynomialRingsNs2058.lam (δ : CoreArithmeticNs1920 n ℚ) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : ℂ := ((PolynomialRingsNs2058.ArtinGaloisNs46 δ).equivFin.symm i : ℂ)

theorem PolynomialRingsNs2058.card_mem_lem_40 (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.lam δ i ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ := ((PolynomialRingsNs2058.ArtinGaloisNs46 δ).equivFin.symm i).2
theorem PolynomialRingsNs2058.card_ne_lem (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.lam δ i ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ := Finset.mem_of_mem_erase (PolynomialRingsNs2058.card_mem_lem_40 i)
theorem PolynomialRingsNs2058.inj_ne_of_card_lem (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.lam δ i ≠ 1 := Finset.ne_of_mem_erase (PolynomialRingsNs2058.card_mem_lem_40 i)
theorem PolynomialRingsNs2058.inj_eq_lem_42 : Function.Injective (PolynomialRingsNs2058.lam δ) := fun i j h =>
  (PolynomialRingsNs2058.ArtinGaloisNs46 δ).equivFin.symm.injective (Subtype.ext h)
theorem PolynomialRingsNs2058.sum_exists_lem_246 {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ) : ∃ i, PolynomialRingsNs2058.lam δ i = l :=
  ⟨(PolynomialRingsNs2058.ArtinGaloisNs46 δ).equivFin ⟨l, hl⟩, by simp [PolynomialRingsNs2058.lam]⟩
theorem PolynomialRingsNs2058.card_sum_mem_lem_52 {V : Type} [AddCommMonoid V] (f : ℂ → V) : ∑ i, f (PolynomialRingsNs2058.lam δ i) = ∑ l ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ, f l := by
  rw [← Finset.sum_coe_sort (PolynomialRingsNs2058.ArtinGaloisNs46 δ)]
  exact Fintype.sum_equiv (PolynomialRingsNs2058.ArtinGaloisNs46 δ).equivFin.symm _ _ (fun i => rfl)

theorem PolynomialRingsNs2058.matrix_linear_eq_of_card_lem_10 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) :
    PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) = PolynomialRingsNs2058.lam δ i • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) :=
  (PolynomialRingsNs2058.combinatorics_graph_iff_lem_114 δ).1 (PolynomialRingsNs2058.matrix_linear_eq_zero_lem_444 hs.hsep (PolynomialRingsNs2058.card_ne_lem i))

theorem PolynomialRingsNs2058.matrix_linear_exists_lem_22 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) : MatrixLinearDecompNs L (PolynomialRingsNs2058.T 𝔱) (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card (fun i => PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i))
    (fun i => PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ i)) where
  matrixLinearDef_184 s h1 s' h2 := PolynomialRingsNs2058.matrixLinearDef_184 hs h1 h2
  cen y hy := PolynomialRingsNs2058.cen hs y hy
  norm_le_of_matrix_abs_lem_2 s h i := PolynomialRingsNs2058.matrix_linear_prop_of_matrix_card_lem_2 hs (PolynomialRingsNs2058.card_ne_lem i) (PolynomialRingsNs2058.inj_ne_of_card_lem i) h
  artin_galois_le_of_submodule_sum_lem y := by
    have hc : ∀ i, ∃ c : ℂ, PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i) *ᵥ y = c • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) := fun i =>
      PolynomialRingsNs2058.matrix_linear_eq_lem_9240 hs (PolynomialRingsNs2058.card_ne_lem i) (PolynomialRingsNs2058.inj_ne_of_card_lem i) (PolynomialRingsNs2058.matrix_linear_mem_of_separable_lem δ hs.hsep (PolynomialRingsNs2058.card_ne_lem i) y)
    choose c hc using hc
    refine ⟨c, ?_⟩
    have h1 : y = PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) 1 *ᵥ y + ∑ l ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ, PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ y := by
      have := congrArg (· *ᵥ y) (PolynomialRingsNs2058.sum_eq_zero_lem_34 (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.poly_ne_zero_of_mvpoly_lem_4 δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      rw [← Finset.add_sum_erase _ _ (PolynomialRingsNs2058.matrix_zmod_mem_lem hs)] at this
      exact this.symm
    have h2 : ∑ i, c i • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) = ∑ l ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ, PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ y := by
      rw [← PolynomialRingsNs2058.card_sum_mem_lem_52]
      exact Finset.sum_congr rfl fun i _ => (hc i).symm
    rw [h2, sub_eq_iff_eq_add.2 h1, ← PolynomialRingsNs2058.matrix_linear_ne_zero_lem_482 hs]
    exact PolynomialRingsNs2058.matrix_linear_mem_of_separable_lem δ hs.hsep (PolynomialRingsNs2058.matrix_zmod_mem_lem hs) y
  ind c hc := by
    funext j
    have e1 : PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ j) *ᵥ ∑ i, c i • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) = c j • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ j) := by
      rw [mulVec_sum, Finset.sum_eq_single j]
      · rw [mulVec_smul, PolynomialRingsNs2058.core_arithmetic_eq_lem_6962 _ (PolynomialRingsNs2058.card_ne_lem j) (PolynomialRingsNs2058.card_ne_lem j) (PolynomialRingsNs2058.matrix_linear_eq_of_card_lem_10 hs j), if_pos rfl]
      · intro i _ hij
        rw [mulVec_smul, PolynomialRingsNs2058.core_arithmetic_eq_lem_6962 _ (PolynomialRingsNs2058.card_ne_lem j) (PolynomialRingsNs2058.card_ne_lem i) (PolynomialRingsNs2058.matrix_linear_eq_of_card_lem_10 hs i),
          if_neg (PolynomialRingsNs2058.inj_eq_lem_42.ne hij), smul_zero]
      · simp
    have e2 := PolynomialRingsNs2058.matrix_linear_eq_zero_lem_1184 δ (PolynomialRingsNs2058.card_ne_lem j) (PolynomialRingsNs2058.matrix_zmod_mem_lem hs) (Ne.symm (PolynomialRingsNs2058.inj_ne_of_card_lem j))
      (by rw [PolynomialRingsNs2058.matrix_linear_ne_zero_lem_482 hs]; exact hc)
    rw [e1, smul_eq_zero] at e2
    exact e2.resolve_right (PolynomialRingsNs2058.matrix_linear_ne_lem_124 (PolynomialRingsNs2058.card_ne_lem j))

end CoreArithmeticNs518

section Pos
open Complex
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_10756 (B : CoreArithmeticNs1920 n ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ B.map ofReal *ᵥ z).re = (fun i => (z i).re) ⬝ᵥ B *ᵥ (fun i => (z i).re) +
      (fun i => (z i).im) ⬝ᵥ B *ᵥ (fun i => (z i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, Matrix.map_apply,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

theorem PolynomialRingsNs2058.core_arithmetic_le_lem_6550 (B : CoreArithmeticNs1920 n ℝ) (hB : B.PosDef) {z : Fin n → ℂ} (hz : z ≠ 0) : 0 < (star z ⬝ᵥ B.map ofReal *ᵥ z).re := by
  rw [PolynomialRingsNs2058.matrix_linear_eq_lem_10756]
  have key : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ B *ᵥ u ∧ (u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u) := by
    intro u
    have hp : u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u := fun hu => by simpa using hB.dotProduct_mulVec_pos hu
    refine ⟨?_, hp⟩
    by_cases hu : u = 0
    · simp [hu]
    · exact (hp hu).le
  by_cases hu : (fun i => (z i).re) = 0
  · have core_arithmetic_eq_lem_15176 : (fun i => (z i).im) ≠ 0 := by
      intro core_arithmetic_eq_lem_15176; apply hz; funext i
      have h1 := congrFun hu i; have h2 := congrFun core_arithmetic_eq_lem_15176 i
      exact Complex.ext h1 h2
    linarith [(key (fun i => (z i).re)).1, (key _).2 core_arithmetic_eq_lem_15176]
  · linarith [(key _).2 hu, (key (fun i => (z i).im)).1]

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_208 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) (x : Fin n → ℝ) (hx : x ∈ matrix_linear_nonempty_lem_12 L) (hfix : PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ *ᵥ mvpoly_poly_eq_lem_10 x = mvpoly_poly_eq_lem_10 x)
    {l : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ *ᵥ z = l • z) : ‖l‖ = 1 := by
  set B : CoreArithmeticNs1920 n ℝ := -(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2))
  set Δ := PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ
  set A := ad L ℂ (mvpoly_poly_eq_lem_10 x)
  have hBc : B.map ofReal = -(matrix_linear_mem_lem_2370 L ℂ * (1 + (2 : ℂ) • A ^ 2)) := by
    have e : B.map ofReal = (Complex.ofRealHom).mapMatrix B := rfl
    rw [e, two_smul]
    simp only [B, two_smul, map_neg, map_mul, map_add, map_one, map_pow, RingHom.mapMatrix_apply]
    rw [matrix_linear_mem_lem_940, show A = (ad L ℝ x).map ofReal from matrix_eq_lem_400 x]
    rfl
  have diff_det_eq_of_matrix_lem_6 : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.diff_det_eq_of_matrix_lem_6
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6)
  have hk : Δᵀ * matrix_linear_mem_lem_2370 L ℂ * Δ = matrix_linear_mem_lem_2370 L ℂ := MatrixLinearNs2814.matrix_linear_mem_lem_2370 (fun v => PolynomialRingsNs2058.matrix_linear_eq_lem_10648 hs v) hinv
  have hA : Δ * A = A * Δ := by rw [PolynomialRingsNs2058.matrix_linear_eq_lem_10648 hs, hfix]
  have hA2 : Δ * (1 + (2 : ℂ) • A ^ 2) = (1 + (2 : ℂ) • A ^ 2) * Δ := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, ← mul_assoc, hA,
      mul_assoc, hA, ← mul_assoc]
  have h_step_hyp_58870 : Δᵀ * B.map ofReal * Δ = B.map ofReal := by
    rw [hBc, Matrix.mul_neg, Matrix.neg_mul]
    simp only [mul_assoc]
    rw [← hA2]
    simp only [← mul_assoc]
    rw [hk]
  set Q : (Fin n → ℂ) → ℂ := fun w => star w ⬝ᵥ B.map ofReal *ᵥ w
  have h_eq_hyp_2502 : ∀ w, star (Δ *ᵥ w) = Δ *ᵥ star w := by
    intro w; funext i
    simp [Δ, PolynomialRingsNs2058.supp_coeff_eq_lem_16, mulVec, dotProduct, Matrix.map_apply]
  have hQ : Q (Δ *ᵥ z) = Q z := by
    simp only [Q]
    rw [h_eq_hyp_2502, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h_step_hyp_58870]
  have hQl : Q (Δ *ᵥ z) = (starRingEnd ℂ l * l) * Q z := by
    simp only [Q]
    rw [h, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc]
    rfl
  have hpos := PolynomialRingsNs2058.core_arithmetic_le_lem_6550 B hx.2 hz
  have h_ne_zero_hyp_604 : Q z ≠ 0 := fun h0 => by simp only [Q] at h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have e : starRingEnd ℂ l * l = 1 := by
    have := hQ.symm.trans hQl
    have := mul_right_cancel₀ h_ne_zero_hyp_604 (this.symm.trans (one_mul (Q z)).symm)
    exact this
  have e2 : Complex.normSq l = 1 := by
    have := congrArg Complex.re e
    rw [mul_comm, Complex.mul_conj] at this
    exact_mod_cast this
  rw [← Real.sqrt_one, ← e2, Complex.norm_def]

end Pos



section Pair
open PureShimura
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem PolynomialRingsNs2058.artin_galois_mem_lem_1242 (σ : ℂ →+* ℂ) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) : σ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ := by
  rw [PolynomialRingsNs2058.supp_iff_lem_4] at hl ⊢
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom l (minpoly ℚ δ)
  rw [hl, map_zero] at this
  exact this

theorem PolynomialRingsNs2058.artin_galois_exists_lem_382 {l : ℂ} (h : ‖l‖ = 1) : l ≠ 0 := by rintro rfl; simp at h

theorem PolynomialRingsNs2058.submodule_eq_of_norm_lem {l : ℂ} (h : ‖l‖ = 1) : star l = l⁻¹ := by
  refine (inv_eq_of_mul_eq_one_left ?_).symm
  rw [show star l = (starRingEnd ℂ) l from rfl, Complex.conj_mul', h]; norm_num

structure PolynomialRingsNs2058.PolynomialRingsNs2228 (L : MatrixMatrixSumStruct n) (δ : CoreArithmeticNs1920 n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ)) : Prop where
  hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱
  det_ne_zero_fld : (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0
  hu : ∀ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, ‖l‖ = 1

theorem PolynomialRingsNs2058.matrix_linear_mem_of_card_lem_10 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : star (PolynomialRingsNs2058.lam δ i) ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ := by
  refine Finset.mem_erase.2 ⟨fun h => PolynomialRingsNs2058.inj_ne_of_card_lem i ?_, PolynomialRingsNs2058.artin_galois_mem_lem_1242 (starRingEnd ℂ) (PolynomialRingsNs2058.card_ne_lem i)⟩
  have := congrArg star h; rwa [star_star, star_one] at this

def PolynomialRingsNs2058.matrix_linear_eq_lem_8260 (δ : CoreArithmeticNs1920 n ℚ) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card :=
  if h : star (PolynomialRingsNs2058.lam δ i) ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ then (PolynomialRingsNs2058.sum_exists_lem_246 h).choose else i

theorem PolynomialRingsNs2058.card_eq_lem_46 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) = star (PolynomialRingsNs2058.lam δ i) := by
  rw [PolynomialRingsNs2058.matrix_linear_eq_lem_8260, dif_pos (PolynomialRingsNs2058.matrix_linear_mem_of_card_lem_10 hy i)]; exact (PolynomialRingsNs2058.sum_exists_lem_246 (PolynomialRingsNs2058.matrix_linear_mem_of_card_lem_10 hy i)).choose_spec

theorem PolynomialRingsNs2058.card_eq_lem_408 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) = i :=
  PolynomialRingsNs2058.inj_eq_lem_42 (by rw [PolynomialRingsNs2058.card_eq_lem_46 hy, PolynomialRingsNs2058.card_eq_lem_46 hy, star_star])

theorem PolynomialRingsNs2058.matrix_linear_eq_of_card_lem_6 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.lam δ i * PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) = 1 := by
  have h := hy.hu _ (PolynomialRingsNs2058.card_ne_lem i)
  rw [PolynomialRingsNs2058.card_eq_lem_46 hy, PolynomialRingsNs2058.submodule_eq_of_norm_lem h, mul_inv_cancel₀ (PolynomialRingsNs2058.artin_galois_exists_lem_382 h)]

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_24 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) {i j : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card} (h : PolynomialRingsNs2058.lam δ i * PolynomialRingsNs2058.lam δ j = 1) : j = PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i :=
  PolynomialRingsNs2058.inj_eq_lem_42 (by rw [PolynomialRingsNs2058.card_eq_lem_46 hy, PolynomialRingsNs2058.submodule_eq_of_norm_lem (hy.hu _ (PolynomialRingsNs2058.card_ne_lem i))]; exact eq_inv_of_mul_eq_one_right h)

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_9668 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ PolynomialRingsNs2058.E δ a) (hw : w ∈ PolynomialRingsNs2058.E δ b) :
    (a * b) * (u ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w) = u ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w := by
  set Δ := PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ
  have diff_det_eq_of_matrix_lem_6 : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.diff_det_eq_of_matrix_lem_6
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6)
  have hk : Δᵀ * matrix_linear_mem_lem_2370 L ℂ * Δ = matrix_linear_mem_lem_2370 L ℂ := MatrixLinearNs2814.matrix_linear_mem_lem_2370 (fun v => PolynomialRingsNs2058.matrix_linear_eq_lem_10648 hs v) hinv
  rw [PolynomialRingsNs2058.combinatorics_graph_iff_lem_114] at hu hw
  calc (a * b) * (u ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w) = (Δ *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ (Δ *ᵥ w) := by
        rw [hu, hw]; simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    _ = u ⬝ᵥ (Δᵀ * matrix_linear_mem_lem_2370 L ℂ * Δ) *ᵥ w := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
    _ = _ := by rw [hk]

theorem PolynomialRingsNs2058.matrix_linear_eq_zero_lem_520 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ PolynomialRingsNs2058.E δ a) (hw : w ∈ PolynomialRingsNs2058.E δ b)
    (h : a * b ≠ 1) : u ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ w = 0 := by
  have := PolynomialRingsNs2058.matrix_linear_eq_lem_9668 hs hu hw
  by_contra h0
  exact h (mul_right_cancel₀ h0 (this.trans (one_mul _).symm))

theorem PolynomialRingsNs2058.matrixLinearDef_2 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) :
    PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i)) ≠ 0 := by
  intro h0
  have hd := PolynomialRingsNs2058.matrix_linear_exists_lem_22 hy.hs
  have core_arithmetic_eq_lem_7230 : ∀ y, PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ y = 0 := by
    intro y
    obtain ⟨c, hc⟩ := hd.artin_galois_le_of_submodule_sum_lem y
    have ht : PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ (y - ∑ j, c j • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ j)) = 0 := by
      apply PolynomialRingsNs2058.matrix_linear_eq_zero_lem_520 hy.hs (a := PolynomialRingsNs2058.lam δ i) (b := 1) (PolynomialRingsNs2058.matrix_linear_eq_zero_lem_444 hy.hs.hsep (PolynomialRingsNs2058.card_ne_lem i))
      · rw [PolynomialRingsNs2058.matrix_linear_ne_zero_lem_482 hy.hs]; exact hc
      · rw [mul_one]; exact PolynomialRingsNs2058.inj_ne_of_card_lem i
    have hz : ∀ j, PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ j) = 0 := by
      intro j
      by_cases hj : j = PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i
      · subst hj; exact h0
      · exact PolynomialRingsNs2058.matrix_linear_eq_zero_lem_520 hy.hs (PolynomialRingsNs2058.matrix_linear_eq_zero_lem_444 hy.hs.hsep (PolynomialRingsNs2058.card_ne_lem i)) (PolynomialRingsNs2058.matrix_linear_eq_zero_lem_444 hy.hs.hsep (PolynomialRingsNs2058.card_ne_lem j))
          (fun e => hj (PolynomialRingsNs2058.matrix_linear_eq_lem_24 hy e))
    have e : y = (y - ∑ j, c j • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ j)) + ∑ j, c j • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ j) := by abel
    rw [e, mulVec_add, dotProduct_add, ht, zero_add, Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mulVec_smul, dotProduct_smul, hz, smul_zero]
  have core_arithmetic_eq_lem_15176 : PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) ᵥ* matrix_linear_mem_lem_2370 L ℂ = 0 := by
    funext k; have := core_arithmetic_eq_lem_7230 (Pi.single k 1); rw [dotProduct_mulVec, dotProduct_single, mul_one] at this; exact this
  exact PolynomialRingsNs2058.matrix_linear_ne_lem_124 (PolynomialRingsNs2058.card_ne_lem i) (Matrix.eq_zero_of_vecMul_eq_zero hy.det_ne_zero_fld core_arithmetic_eq_lem_15176)

theorem PolynomialRingsNs2058.mvpoly_poly_eq_lem_14 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) :
    ∀ s ∈ PolynomialRingsNs2058.T 𝔱, PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i)) s = -PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ i) s := by
  intro s hs'
  have e := matrix_eq_lem_1636 (L := L) s (PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i)) (PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i)))
  rw [PolynomialRingsNs2058.matrix_linear_prop_of_matrix_card_lem_2 hy.hs (PolynomialRingsNs2058.card_ne_lem i) (PolynomialRingsNs2058.inj_ne_of_card_lem i) hs', PolynomialRingsNs2058.matrix_linear_prop_of_matrix_card_lem_2 hy.hs (PolynomialRingsNs2058.card_ne_lem _) (PolynomialRingsNs2058.inj_ne_of_card_lem _) hs',
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
  have linear_recurrence_eq_lem_476 := PolynomialRingsNs2058.matrixLinearDef_2 hy i
  have : (PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i)) s + PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ i) s) *
      (PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i))) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · linear_combination h
  · exact absurd h linear_recurrence_eq_lem_476

end Pair

section CoreArithmeticNs3330
open PureShimura
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem PolynomialRingsNs2058.matrix_linear_ne_of_card_lem_2 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i ≠ i := by
  intro h
  obtain ⟨s, hs', coeff_ne_zero_of_val_lem⟩ := (PolynomialRingsNs2058.matrix_linear_exists_lem_22 hy.hs).nz i
  have hne' : PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ i) s ≠ 0 := coeff_ne_zero_of_val_lem
  have := PolynomialRingsNs2058.mvpoly_poly_eq_lem_14 hy i s hs'
  rw [h] at this
  exact hne' (by linear_combination this / 2)

def PolynomialRingsNs2058.coeff_eq_lem_2 (L : MatrixMatrixSumStruct n) (δ : CoreArithmeticNs1920 n ℚ) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : Fin n → ℂ :=
  ad L ℂ (PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i)) *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i))
def PolynomialRingsNs2058.absDef_20 (L : MatrixMatrixSumStruct n) (δ : CoreArithmeticNs1920 n ℚ) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : ℂ := PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ i) (PolynomialRingsNs2058.coeff_eq_lem_2 L δ i)

theorem PolynomialRingsNs2058.torusFourierDef (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) :
    PolynomialRingsNs2058.absDef_20 L δ i ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ k) (PolynomialRingsNs2058.coeff_eq_lem_2 L δ i) = a * PolynomialRingsNs2058.absDef_20 L δ i ∧ |a| ≤ n :=
  (PolynomialRingsNs2058.matrix_linear_exists_lem_22 hy.hs).abs_le_of_det_lem_2 hy.det_ne_zero_fld i (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) (PolynomialRingsNs2058.mvpoly_poly_eq_lem_14 hy i) (PolynomialRingsNs2058.matrixLinearDef_2 hy i)

theorem PolynomialRingsNs2058.matrix_linear_mem_of_card_lem (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.coeff_eq_lem_2 L δ i ∈ PolynomialRingsNs2058.T 𝔱 := by
  have := PolynomialRingsNs2058.matrix_linear_mem_lem_1478 hy.hs (PolynomialRingsNs2058.matrix_linear_eq_zero_lem_444 hy.hs.hsep (PolynomialRingsNs2058.card_ne_lem i)) (PolynomialRingsNs2058.matrix_linear_eq_zero_lem_444 hy.hs.hsep (PolynomialRingsNs2058.card_ne_lem (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i)))
  rw [PolynomialRingsNs2058.matrix_linear_eq_of_card_lem_6 hy, PolynomialRingsNs2058.matrix_linear_ne_zero_lem_482 hy.hs] at this; exact this

theorem PolynomialRingsNs2058.matrix_linear_eq_of_card_lem_2 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.absDef_20 L δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) = PolynomialRingsNs2058.absDef_20 L δ i := by
  have e : PolynomialRingsNs2058.coeff_eq_lem_2 L δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) = -PolynomialRingsNs2058.coeff_eq_lem_2 L δ i := by
    simp only [PolynomialRingsNs2058.coeff_eq_lem_2]; rw [PolynomialRingsNs2058.card_eq_lem_408 hy, matrix_eq_lem_1910]
  simp only [PolynomialRingsNs2058.absDef_20]; rw [e, map_neg, PolynomialRingsNs2058.mvpoly_poly_eq_lem_14 hy i _ (PolynomialRingsNs2058.matrix_linear_mem_of_card_lem hy i), neg_neg]

def PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 (L : MatrixMatrixSumStruct n) (δ : CoreArithmeticNs1920 n ℚ) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : ℂ :=
  if i < PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i then 2 / PolynomialRingsNs2058.absDef_20 L δ i else 1

theorem PolynomialRingsNs2058.combinatorics_graph_eq_lem_692 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) :
    PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 L δ i * PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 L δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) * PolynomialRingsNs2058.absDef_20 L δ i = 2 := by
  have h0 := (PolynomialRingsNs2058.torusFourierDef hy i).1
  by_cases h : i < PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i
  · have h' : ¬ PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i < PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) := by rw [PolynomialRingsNs2058.card_eq_lem_408 hy]; exact lt_asymm h
    rw [PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4, if_pos h, PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4, if_neg h']; field_simp
  · have h' : PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i < PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) := by
      rw [PolynomialRingsNs2058.card_eq_lem_408 hy]; exact lt_of_le_of_ne (not_lt.1 h) (PolynomialRingsNs2058.matrix_linear_ne_of_card_lem_2 hy i)
    rw [PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4, if_neg h, PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4, if_pos h', PolynomialRingsNs2058.matrix_linear_eq_of_card_lem_2 hy]; field_simp

theorem PolynomialRingsNs2058.matrix_linear_ne_zero_of_card_lem_2 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 L δ i ≠ 0 := by
  intro h; have := PolynomialRingsNs2058.combinatorics_graph_eq_lem_692 hy i; rw [h] at this; simp at this

def PolynomialRingsNs2058.z (L : MatrixMatrixSumStruct n) (δ : CoreArithmeticNs1920 n ℚ) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : Fin n → ℂ := PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 L δ i • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i)

theorem PolynomialRingsNs2058.core_arithmetic_mem_lem_880 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.z L δ i ∈ PolynomialRingsNs2058.E δ (PolynomialRingsNs2058.lam δ i) :=
  Submodule.smul_mem _ _ (PolynomialRingsNs2058.matrix_linear_eq_zero_lem_444 hy.hs.hsep (PolynomialRingsNs2058.card_ne_lem i))

theorem PolynomialRingsNs2058.mvpoly_poly_sum_mem_lem_30 (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) :
    ad L ℂ (PolynomialRingsNs2058.z L δ i) *ᵥ PolynomialRingsNs2058.z L δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) = (PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 L δ i * PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 L δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i)) • PolynomialRingsNs2058.coeff_eq_lem_2 L δ i := by
  simp only [PolynomialRingsNs2058.z, PolynomialRingsNs2058.coeff_eq_lem_2, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul]; rw [mul_comm]

def PolynomialRingsNs2058.A (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i j : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : ℤ := Classical.choose ((PolynomialRingsNs2058.torusFourierDef hy i).2 j)

theorem PolynomialRingsNs2058.abs_le_of_card_lem_2 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i j : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) :
    PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ j) (ad L ℂ (PolynomialRingsNs2058.z L δ i) *ᵥ PolynomialRingsNs2058.z L δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i)) = PolynomialRingsNs2058.A hy i j ∧ |PolynomialRingsNs2058.A hy i j| ≤ n := by
  obtain ⟨e, hb⟩ := Classical.choose_spec ((PolynomialRingsNs2058.torusFourierDef hy i).2 j)
  refine ⟨?_, hb⟩
  rw [PolynomialRingsNs2058.mvpoly_poly_sum_mem_lem_30, map_smul, smul_eq_mul]
  have hm := PolynomialRingsNs2058.combinatorics_graph_eq_lem_692 hy i
  have h0 := (PolynomialRingsNs2058.torusFourierDef hy i).1
  have e' : 2 * PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ j) (PolynomialRingsNs2058.coeff_eq_lem_2 L δ i) = (PolynomialRingsNs2058.A hy i j : ℂ) * PolynomialRingsNs2058.absDef_20 L δ i := e
  linear_combination (PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 L δ i * PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 L δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i) / 2) * e' + ((PolynomialRingsNs2058.A hy i j : ℂ) / 2) * hm

theorem PolynomialRingsNs2058.matrix_linear_eq_of_card_lem_4 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.A hy i i = 2 := by
  obtain ⟨e, -⟩ := Classical.choose_spec ((PolynomialRingsNs2058.torusFourierDef hy i).2 i)
  have h0 := (PolynomialRingsNs2058.torusFourierDef hy i).1
  have : ((PolynomialRingsNs2058.A hy i i : ℤ) : ℂ) = 2 := by
    rw [PolynomialRingsNs2058.A]; apply mul_right_cancel₀ h0; rw [← e]; rfl
  exact_mod_cast this

def PolynomialRingsNs2058.R (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) : MatrixLinearNs932 L (K := ℂ) (PolynomialRingsNs2058.T 𝔱) where
  m := (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card
  z := PolynomialRingsNs2058.z L δ
  π i := PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)
  α i := PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ (PolynomialRingsNs2058.lam δ i)
  matrix_linear_eq_lem_8260 := PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ
  A := PolynomialRingsNs2058.A hy
  dec y := by
    have hs := hy.hs
    refine ⟨?_, fun i => ?_⟩
    · have h1 : y = PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) 1 *ᵥ y + ∑ l ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ, PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ y := by
        have := congrArg (· *ᵥ y) (PolynomialRingsNs2058.sum_eq_zero_lem_34 (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.poly_ne_zero_of_mvpoly_lem_4 δ hs.hsep hs.hn))
        simp only [one_mulVec, sum_mulVec] at this
        rw [← Finset.add_sum_erase _ _ (PolynomialRingsNs2058.matrix_zmod_mem_lem hs)] at this
        exact this.symm
      have h2 : ∑ i, PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i) *ᵥ y = ∑ l ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ, PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ y :=
        PolynomialRingsNs2058.card_sum_mem_lem_52 (fun l => PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ y)
      rw [h2]
      have e : y - ∑ l ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ, PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ y = PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) 1 *ᵥ y := by
        rw [sub_eq_iff_eq_add]; exact h1
      rw [e, ← PolynomialRingsNs2058.matrix_linear_ne_zero_lem_482 hs]; exact PolynomialRingsNs2058.matrix_linear_mem_of_separable_lem δ hs.hsep (PolynomialRingsNs2058.matrix_zmod_mem_lem hs) y
    · obtain ⟨c, hc⟩ := PolynomialRingsNs2058.matrix_linear_eq_lem_9240 hs (PolynomialRingsNs2058.card_ne_lem i) (PolynomialRingsNs2058.inj_ne_of_card_lem i) (PolynomialRingsNs2058.matrix_linear_mem_of_separable_lem δ hs.hsep (PolynomialRingsNs2058.card_ne_lem i) y)
      rw [hc, show PolynomialRingsNs2058.z L δ i = PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 L δ i • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) from rfl,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (PolynomialRingsNs2058.matrix_linear_ne_zero_of_card_lem_2 hy i))]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  matrix_linear_iff_of_submodule_lem_24 i := by
    have hs := hy.hs
    refine ⟨smul_ne_zero (PolynomialRingsNs2058.matrix_linear_ne_zero_of_card_lem_2 hy i) (PolynomialRingsNs2058.matrix_linear_ne_lem_124 (PolynomialRingsNs2058.card_ne_lem i)), PolynomialRingsNs2058.matrix_linear_eq_lem_12344 δ (PolynomialRingsNs2058.card_ne_lem i) (PolynomialRingsNs2058.core_arithmetic_mem_lem_880 hy i),
      fun j hj => PolynomialRingsNs2058.matrix_linear_eq_zero_lem_1184 δ (PolynomialRingsNs2058.card_ne_lem j) (PolynomialRingsNs2058.card_ne_lem i) (fun e => hj (PolynomialRingsNs2058.inj_eq_lem_42 e.symm)) (PolynomialRingsNs2058.core_arithmetic_mem_lem_880 hy i),
      fun s h => PolynomialRingsNs2058.matrix_linear_eq_zero_lem_1184 δ (PolynomialRingsNs2058.card_ne_lem i) (PolynomialRingsNs2058.matrix_zmod_mem_lem hs) (PolynomialRingsNs2058.inj_ne_of_card_lem i).symm (by rw [PolynomialRingsNs2058.matrix_linear_ne_zero_lem_482 hs]; exact h)⟩
  norm_le_of_matrix_abs_lem_2 s h := by
    refine ⟨fun s' h' => PolynomialRingsNs2058.matrixLinearDef_184 hy.hs h h', fun i => ⟨?_, PolynomialRingsNs2058.mvpoly_poly_eq_lem_14 hy i s h⟩⟩
    simp only [PolynomialRingsNs2058.z, mulVec_smul]
    rw [PolynomialRingsNs2058.matrix_linear_prop_of_matrix_card_lem_2 hy.hs (PolynomialRingsNs2058.card_ne_lem i) (PolynomialRingsNs2058.inj_ne_of_card_lem i) h, smul_comm]
  inj i j h := (PolynomialRingsNs2058.matrix_linear_exists_lem_22 hy.hs).inj hy.det_ne_zero_fld i j h
  co i := ⟨by rw [PolynomialRingsNs2058.mvpoly_poly_sum_mem_lem_30]; exact Submodule.smul_mem _ _ (PolynomialRingsNs2058.matrix_linear_mem_of_card_lem hy i), PolynomialRingsNs2058.matrix_linear_eq_of_card_lem_4 hy i,
    fun j => PolynomialRingsNs2058.abs_le_of_card_lem_2 hy i j⟩

end CoreArithmeticNs3330

section Maps
open PureShimura Polynomial
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem PolynomialRingsNs2058.poly_mem_lem_8 (l : ℂ) : PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l ∈ Algebra.adjoin ℂ {CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 δ} :=
  Polynomial.aeval_mem_adjoin_singleton ℂ (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ)

theorem PolynomialRingsNs2058.linear_recurrence_eq_lem_50 (σ : ℂ →+* ℂ) (M : CoreArithmeticNs1920 n ℂ) (w : Fin n → ℂ) : M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec σ M w i).symm

theorem PolynomialRingsNs2058.matrix_linear_mem_lem_174 (σ : ℂ →+* ℂ) : (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ).map σ = PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ := by
  ext i j; simp [PolynomialRingsNs2058.supp_coeff_eq_lem_16]

theorem PolynomialRingsNs2058.matrix_linear_mem_lem_2764 (σ : ℂ →+* ℂ) {l : ℂ} {w : Fin n → ℂ} (hw : w ∈ PolynomialRingsNs2058.E δ l) : σ ∘ w ∈ PolynomialRingsNs2058.E δ (σ l) := by
  rw [PolynomialRingsNs2058.combinatorics_graph_iff_lem_114] at hw ⊢
  rw [← PolynomialRingsNs2058.matrix_linear_mem_lem_174 (δ := δ) σ, PolynomialRingsNs2058.linear_recurrence_eq_lem_50, hw]
  funext i; simp

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_6212 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) (M : CoreArithmeticNs1920 n ℂ) (h1 : ∀ v ∈ PolynomialRingsNs2058.E δ l, M *ᵥ v = v)
    (h0 : ∀ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, μ ≠ l → ∀ v ∈ PolynomialRingsNs2058.E δ μ, M *ᵥ v = 0) : M = PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l := by
  have key : ∀ N : CoreArithmeticNs1920 n ℂ, (∀ v ∈ PolynomialRingsNs2058.E δ l, N *ᵥ v = v) → (∀ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, μ ≠ l → ∀ v ∈ PolynomialRingsNs2058.E δ μ, N *ᵥ v = 0) →
      ∀ y, N *ᵥ y = PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l *ᵥ y := by
    intro N g1 matrixLinearDef_936 y
    have hy : y = ∑ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) μ *ᵥ y := by
      have := congrArg (· *ᵥ y) (PolynomialRingsNs2058.sum_eq_zero_lem_34 (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.poly_ne_zero_of_mvpoly_lem_4 δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      exact this.symm
    conv_lhs => rw [hy]
    rw [Matrix.mulVec_sum, ← Finset.add_sum_erase _ _ hl, g1 _ (PolynomialRingsNs2058.matrix_linear_mem_of_separable_lem δ hs.hsep hl y)]
    rw [Finset.sum_eq_zero fun μ hμ => matrixLinearDef_936 μ (Finset.mem_of_mem_erase hμ) (Finset.ne_of_mem_erase hμ) _
      (PolynomialRingsNs2058.matrix_linear_mem_of_separable_lem δ hs.hsep (Finset.mem_of_mem_erase hμ) y), add_zero]
  have e := key M h1 h0
  ext i j
  have := congrFun (e (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_310 (hs : PolynomialRingsNs2058.AbelianHeightsNs16 L δ 𝔱) (σ : ℂ ≃+* ℂ) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) :
    (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l).map σ = PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (σ l) := by
  have polynomial_rings_eq_lem_5442 : σ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ := PolynomialRingsNs2058.artin_galois_mem_lem_1242 σ.toRingHom hl
  have back : ∀ {μ : ℂ} {v : Fin n → ℂ}, v ∈ PolynomialRingsNs2058.E δ μ → σ.symm ∘ v ∈ PolynomialRingsNs2058.E δ (σ.symm μ) ∧ v = σ ∘ (σ.symm ∘ v) :=
    fun core_arithmetic_eq_lem_15176 => ⟨PolynomialRingsNs2058.matrix_linear_mem_lem_2764 σ.symm.toRingHom core_arithmetic_eq_lem_15176, by funext i; simp⟩
  apply PolynomialRingsNs2058.matrix_linear_eq_lem_6212 hs polynomial_rings_eq_lem_5442
  · intro v core_arithmetic_eq_lem_15176
    obtain ⟨hw, e⟩ := back core_arithmetic_eq_lem_15176
    rw [σ.symm_apply_apply] at hw
    have h := PolynomialRingsNs2058.linear_recurrence_eq_lem_50 σ.toRingHom (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l) (σ.symm ∘ v)
    rw [PolynomialRingsNs2058.matrix_linear_eq_lem_12344 δ hl hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    rw [e2] at h; exact h
  · intro μ hμ coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176
    obtain ⟨hw, e⟩ := back core_arithmetic_eq_lem_15176
    have h2 : σ.symm μ ≠ l := fun h => coeff_ne_zero_of_val_lem (by rw [← h, σ.apply_symm_apply])
    have h := PolynomialRingsNs2058.linear_recurrence_eq_lem_50 σ.toRingHom (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l) (σ.symm ∘ v)
    rw [PolynomialRingsNs2058.matrix_linear_eq_zero_lem_1184 δ hl (PolynomialRingsNs2058.artin_galois_mem_lem_1242 σ.symm.toRingHom hμ) h2 hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    have matrix_linear_eq_lem_9940 : (σ.toRingHom : ℂ → ℂ) ∘ (0 : Fin n → ℂ) = 0 := by funext i; simp
    rw [e2, matrix_linear_eq_lem_9940] at h; exact h

end Maps

section ArtinGaloisNs2148
open PureShimura Polynomial
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem PolynomialRingsNs2058.artin_galois_mem_of_mvpoly_poly_lem_90 (S : Subring ℂ) (M : CoreArithmeticNs1920 n ℂ) (hM : ∀ k i j, (M ^ k) i j ∈ S) (p : ℂ[X])
    (hp : ∀ k, p.coeff k ∈ S) (i j : Fin n) : aeval M p i j ∈ S := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact S.sum_mem fun k _ => by rw [Matrix.smul_apply, smul_eq_mul]; exact S.mul_mem (hp k) (hM k i j)

theorem PolynomialRingsNs2058.matrix_coeff_mem_lem (k : ℕ) (i j : Fin n) : (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ ^ k) i j = ((δ ^ k) i j : ℂ) := by
  rw [show PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← map_pow]; rfl

theorem PolynomialRingsNs2058.coeff_mem_lem_122 (K : Subfield ℂ) {S : Finset ℂ} (hS : ∀ μ ∈ S, μ ∈ K) (l : ℂ) (hl : l ∈ K) (k : ℕ) :
    (Lagrange.basis S id l).coeff k ∈ K := by
  have hC : ∀ c ∈ K, C c ∈ liftsRing K.subtype := fun c hc => by
    rw [← lifts_iff_liftsRing]; exact ⟨C ⟨c, hc⟩, by simp⟩
  have hX : (X : ℂ[X]) ∈ liftsRing K.subtype := by rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
  have : Lagrange.basis S id l ∈ liftsRing K.subtype := by
    unfold Lagrange.basis
    refine Subring.prod_mem _ fun μ hμ => ?_
    have hμ' := hS μ (Finset.mem_of_mem_erase hμ)
    unfold Lagrange.basisDivisor
    exact Subring.mul_mem _ (hC _ (K.inv_mem (K.sub_mem hl hμ'))) (Subring.sub_mem _ hX (hC _ hμ'))
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem PolynomialRingsNs2058.matrix_linear_mem_lem_2088 (K : Subfield ℂ) (hK : ∀ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, μ ∈ K) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) (i j : Fin n) :
    PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l i j ∈ K :=
  PolynomialRingsNs2058.artin_galois_mem_of_mvpoly_poly_lem_90 K.toSubring _ (fun k i j => by rw [PolynomialRingsNs2058.matrix_coeff_mem_lem]; exact SubfieldClass.ratCast_mem K _) _
    (PolynomialRingsNs2058.coeff_mem_lem_122 K hK l (hK l hl)) i j

theorem PolynomialRingsNs2058.matrix_linear_mem_lem_2722 (K : Subfield ℂ) {M : CoreArithmeticNs1920 n ℂ} {v : Fin n → ℂ} (hM : ∀ i j, M i j ∈ K) (core_arithmetic_eq_lem_15176 : ∀ j, v j ∈ K)
    (i : Fin n) : (M *ᵥ v) i ∈ K := by
  simp only [mulVec, dotProduct]; exact K.sum_mem fun j _ => K.mul_mem (hM i j) (core_arithmetic_eq_lem_15176 j)

theorem PolynomialRingsNs2058.matrix_linear_mem_lem_30 (K : Subfield ℂ) (hK : ∀ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, μ ∈ K) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) (k : Fin n) :
    PolynomialRingsNs2058.submoduleDef_176 δ l k ∈ K := by
  unfold PolynomialRingsNs2058.submoduleDef_176; split_ifs with h
  · exact PolynomialRingsNs2058.matrix_linear_mem_lem_2722 K (PolynomialRingsNs2058.matrix_linear_mem_lem_2088 K hK hl) (fun j => by rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]) k
  · exact K.zero_mem

theorem PolynomialRingsNs2058.matrix_mem_lem_232 (K : Subfield ℂ) {v : Fin n → ℂ} (core_arithmetic_eq_lem_15176 : ∀ j, v j ∈ K) (i j : Fin n) : ad L ℂ v i j ∈ K := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact K.sum_mem fun k _ => K.mul_mem (core_arithmetic_eq_lem_15176 k) (intCast_mem K _)

theorem PolynomialRingsNs2058.matrix_linear_mem_lem_998 (K : Subfield ℂ) (hK : ∀ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, μ ∈ K) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) {y : Fin n → ℂ}
    (hy : ∀ j, y j ∈ K) : PolynomialRingsNs2058.polynomial_rings_exists_lem_10 L δ l y ∈ K := by
  unfold PolynomialRingsNs2058.polynomial_rings_exists_lem_10; split_ifs with h
  · show (ad L ℂ y *ᵥ PolynomialRingsNs2058.submoduleDef_176 δ l) h.choose / PolynomialRingsNs2058.submoduleDef_176 δ l h.choose ∈ K
    exact K.div_mem (PolynomialRingsNs2058.matrix_linear_mem_lem_2722 K (PolynomialRingsNs2058.matrix_mem_lem_232 K hy) (PolynomialRingsNs2058.matrix_linear_mem_lem_30 K hK hl) _) (PolynomialRingsNs2058.matrix_linear_mem_lem_30 K hK hl _)
  · simp only [LinearMap.zero_apply]; exact K.zero_mem

theorem PolynomialRingsNs2058.matrix_linear_mem_of_card_lem_2 (K : Subfield ℂ) (hK : ∀ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, μ ∈ K) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) (k : Fin n) :
    PolynomialRingsNs2058.z L δ i k ∈ K := by
  have hz := fun j => PolynomialRingsNs2058.matrix_linear_mem_lem_30 K hK (PolynomialRingsNs2058.card_ne_lem (δ := δ) j)
  have mvpoly_poly_supp_mem_lem_114 : PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4 L δ i ∈ K := by
    unfold PolynomialRingsNs2058.matrix_linear_eq_of_mvpoly_poly_lem_4; split_ifs
    · have h2 : (2 : ℂ) ∈ K := by simpa [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
      exact K.div_mem h2 (PolynomialRingsNs2058.matrix_linear_mem_lem_998 K hK (PolynomialRingsNs2058.card_ne_lem i) (PolynomialRingsNs2058.matrix_linear_mem_lem_2722 K (PolynomialRingsNs2058.matrix_mem_lem_232 K (hz i)) (hz (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i))))
    · exact K.one_mem
  simp only [PolynomialRingsNs2058.z, Pi.smul_apply, smul_eq_mul]
  exact K.mul_mem mvpoly_poly_supp_mem_lem_114 (hz i k)

theorem PolynomialRingsNs2058.poly_coeff_prod_mem_lem_2 (μ : ℂ) (h : μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) : μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
  IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).2 ⟨minpoly.ne_zero (PolynomialRingsNs2058.int δ), (PolynomialRingsNs2058.supp_iff_lem_4 δ).1 h⟩)

end ArtinGaloisNs2148

section h_step_hyp_14944
open PureShimura Polynomial
variable {n : ℕ} {δ : CoreArithmeticNs1920 n ℚ} {N : ℕ} {A : CoreArithmeticNs1920 n ℤ}

theorem PolynomialRingsNs2058.coeff_prod_mem_lem_2 {s : Finset ℂ} {r : ℂ → ℂ} (h : ∀ l ∈ s, IsIntegral ℤ (r l)) (k : ℕ) :
    IsIntegral ℤ ((∏ l ∈ s, (X - C (r l))).coeff k) := by
  have : (∏ l ∈ s, (X - C (r l))) ∈ liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
    refine Subring.prod_mem _ fun l hl => Subring.sub_mem _ ?_ ?_
    · rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
    · rw [← lifts_iff_liftsRing]; exact ⟨C ⟨r l, h l hl⟩, by simp only [coe_mapRingHom, map_C]; rfl⟩
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem PolynomialRingsNs2058.MatrixLinearNs2194 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) : A.map (Int.cast : ℤ → ℂ) = (N : ℂ) • PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [PolynomialRingsNs2058.supp_coeff_eq_lem_16, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact_mod_cast this

theorem PolynomialRingsNs2058.matrix_linear_prop_lem_1838 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) :
    IsIntegral ℤ ((N : ℂ) * l) := by
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := PolynomialRingsNs2058.matrix_linear_exists_lem_936 δ hl
  have hAv : A.map (Int.castRingHom ℂ) *ᵥ v = ((N : ℂ) * l) • v := by
    rw [show A.map (Int.castRingHom ℂ) = A.map (Int.cast : ℤ → ℂ) from rfl, PolynomialRingsNs2058.MatrixLinearNs2194 hA, smul_mulVec, core_arithmetic_eq_lem_15176, smul_smul]
  have h1 := Matrix.aeval_self_charpoly (A.map (Int.castRingHom ℂ))
  rw [Matrix.charpoly_map] at h1
  have h2 := PolynomialRingsNs2058.matrix_linear_eq_lem_13082 _ (A.charpoly.map (Int.castRingHom ℂ)) hAv
  rw [h1, zero_mulVec] at h2
  have h3 : aeval ((N : ℂ) * l) (A.charpoly.map (Int.castRingHom ℂ)) = 0 := by
    rcases smul_eq_zero.1 h2.symm with h | h
    · exact h
    · exact absurd h abs_sum_le_lem_246
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  rw [aeval_def, eval₂_map] at h3
  rw [← h3]; congr 1

theorem PolynomialRingsNs2058.sum_prod_mem_lem_116 (hsep : (minpoly ℚ δ).Separable) :
    (minpoly ℚ δ).map (algebraMap ℚ ℂ) = ∏ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C l) := by
  have hm : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Monic := (minpoly.monic (PolynomialRingsNs2058.int δ)).map _
  have hc := (splits_iff_card_roots).1 (PolynomialRingsNs2058.separable_eq_lem δ)
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots (hsep.map)
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc]
  rw [Finset.prod_eq_multiset_prod]
  congr 2
  rw [PolynomialRingsNs2058.coreArithmeticDef_62, aroots, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]

theorem PolynomialRingsNs2058.combinatorics_graph_le_lem_808 (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∏ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * l)) =
      (C ((N : ℚ) ^ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card) * (minpoly ℚ δ).comp (C ((N : ℚ)⁻¹) * X)).map (algebraMap ℚ ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Polynomial.map_mul, map_C, Polynomial.map_comp, PolynomialRingsNs2058.sum_prod_mem_lem_116 hsep, prod_comp, Polynomial.map_mul, map_C, map_X]
  simp only [sub_comp, X_comp, C_comp, map_pow, map_natCast, map_inv₀, C_pow]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [show ((N : ℂ[X])) = C (N : ℂ) from (map_natCast C N).symm, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hN', C_1, one_mul, ← C_mul]

theorem PolynomialRingsNs2058.coeff_prod_mem_of_separable_lem (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) (k : ℕ) :
    ∃ z : ℤ, (∏ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * l))).coeff k = (z : ℂ) := by
  have hi := PolynomialRingsNs2058.coeff_prod_mem_lem_2 (r := fun l => (N : ℂ) * l) (fun l hl => PolynomialRingsNs2058.matrix_linear_prop_lem_1838 hA hl) k
  rw [PolynomialRingsNs2058.combinatorics_graph_le_lem_808 hN hsep, coeff_map] at hi ⊢
  have hq := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).1 hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨z, by rw [← hz]; simp⟩

theorem PolynomialRingsNs2058.card_nat_deg_mem_of_separable_lem (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∃ G : ℤ[X], G.map (Int.castRingHom ℂ) = ∏ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * l)) ∧
      G.natDegree = (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card := by
  have hl : (∏ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * l))) ∈ lifts (Int.castRingHom ℂ) := by
    rw [lifts_iff_coeff_lifts]; intro k
    obtain ⟨z, hz⟩ := PolynomialRingsNs2058.coeff_prod_mem_of_separable_lem hA hN hsep k
    exact ⟨z, by rw [hz]; simp⟩
  have hm : (∏ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * l))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  obtain ⟨G, hG, hd, -⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨G, hG, ?_⟩
  rw [hd, natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

end h_step_hyp_14944

section Res
open PureShimura Polynomial
variable {n : ℕ} {δ : CoreArithmeticNs1920 n ℚ} {N : ℕ} {A : CoreArithmeticNs1920 n ℤ}

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_4508 (δ : CoreArithmeticNs1920 n ℚ) (N : ℕ) : ∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ)) =
    (((PolynomialRingsNs2058.coreArithmeticDef_62 δ).val.map (fun μ => (N : ℂ) * μ)).map (fun a => X - C a)).prod := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

theorem PolynomialRingsNs2058.deriv_prod_mem_lem (hN : 0 < N) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ)))) =
      ∏ μ ∈ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase l, ((N : ℂ) * l - N * μ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hinj : Function.Injective (fun μ : ℂ => (N : ℂ) * μ) := mul_right_injective₀ hN'
  rw [PolynomialRingsNs2058.matrix_linear_eq_lem_4508, eval_multiset_prod_X_sub_C_derivative (Multiset.mem_map_of_mem _ hl),
    ← Multiset.map_erase _ hinj, Multiset.map_map, Finset.prod_eq_multiset_prod, Finset.erase_val]
  rfl

theorem PolynomialRingsNs2058.deriv_prod_ne_zero_lem {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) : eval ((N : ℂ) * l) (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ))) = 0 := by
  rw [eval_prod]; exact Finset.prod_eq_zero hl (by simp)

theorem PolynomialRingsNs2058.schemes_curves_ne_zero_lem_158 (hN : 0 < N) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ)))) ≠ 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [PolynomialRingsNs2058.deriv_prod_mem_lem hN hl, Finset.prod_ne_zero_iff]
  intro μ hμ
  rw [sub_ne_zero]
  exact fun e => Finset.ne_of_mem_erase hμ (mul_left_cancel₀ hN' e).symm

theorem PolynomialRingsNs2058.schemes_curves_le_lem_428 (hu : ∀ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, ‖l‖ = 1) (hN : 0 < N) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) :
    ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ))))‖ ≤ (2 * N : ℝ) ^ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card := by
  rw [PolynomialRingsNs2058.deriv_prod_mem_lem hN hl, norm_prod]
  have h1 : (1 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc ∏ μ ∈ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase l, ‖(N : ℂ) * l - N * μ‖ ≤ ∏ _μ ∈ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase l, (2 * N : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun μ hμ => ?_
        calc ‖(N : ℂ) * l - N * μ‖ ≤ ‖(N : ℂ) * l‖ + ‖(N : ℂ) * μ‖ := norm_sub_le _ _
          _ = 2 * N := by
            rw [norm_mul, norm_mul, hu l hl, hu μ (Finset.mem_of_mem_erase hμ), Complex.norm_natCast]; ring
    _ = (2 * N : ℝ) ^ ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase l).card := Finset.prod_const _
    _ ≤ (2 * N : ℝ) ^ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card := pow_le_pow_right₀ h1 (Finset.card_erase_le)

theorem PolynomialRingsNs2058.deriv_prod_mem_lem_14 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) {l : ℂ} (hl : l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ) :
    PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l = (eval ((N : ℂ) * l) (derivative (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ)))))⁻¹ •
      aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase l, (X - C ((N : ℂ) * μ))) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S := (PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase l
  have hb : Lagrange.basis (PolynomialRingsNs2058.coreArithmeticDef_62 δ) id l = C (∏ μ ∈ S, (l - μ))⁻¹ * ∏ μ ∈ S, (X - C μ) := by
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_inv_distrib]; rfl
  have hc : (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) = C ((N : ℂ) ^ S.card) * ∏ μ ∈ S, (X - C μ) := by
    rw [prod_comp]; simp only [sub_comp, X_comp, C_comp]
    rw [C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [mul_sub, ← C_mul]
  have hd : eval ((N : ℂ) * l) (derivative (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ)))) = (N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ) := by
    rw [PolynomialRingsNs2058.deriv_prod_mem_lem hN hl, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun μ _ => by ring
  have hP : ∏ μ ∈ S, (l - μ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun μ hμ => sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
  have hq : aeval (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (C (N : ℂ) * X) = A.map (Int.cast : ℤ → ℂ) := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, PolynomialRingsNs2058.MatrixLinearNs2194 hA]
  have hbasis : Lagrange.basis (PolynomialRingsNs2058.coreArithmeticDef_62 δ) id l = C ((N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ))⁻¹ *
      (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) := by
    rw [hb, hc, ← mul_assoc, ← C_mul]
    congr 2
    rw [mul_inv, mul_comm ((N : ℂ) ^ S.card)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN'), mul_one]
  rw [PolynomialRingsNs2058.idealSumDef, hbasis, map_mul, aeval_C, aeval_comp, hq, hd, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem PolynomialRingsNs2058.prod_mem_lem_354 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (i j : Fin n) :
    IsIntegral ℤ (aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).erase l, (X - C ((N : ℂ) * μ))) i j) :=
  PolynomialRingsNs2058.artin_galois_mem_of_mvpoly_poly_lem_90 (integralClosure ℤ ℂ).toSubring _
    (fun k i j => by
      rw [show A.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix A from rfl, ← map_pow]
      exact isIntegral_algebraMap)
    _ (PolynomialRingsNs2058.coeff_prod_mem_lem_2 (r := fun μ => (N : ℂ) * μ) fun μ hμ => PolynomialRingsNs2058.matrix_linear_prop_lem_1838 hA (Finset.mem_of_mem_erase hμ)) i j

end Res

section h_step_hyp_63152
open PureShimura Polynomial
variable {n : ℕ} {δ : CoreArithmeticNs1920 n ℚ} {N : ℕ} {A : CoreArithmeticNs1920 n ℤ}

theorem PolynomialRingsNs2058.tensor_liouville_le_lem_2 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable)
    (hn : 0 < n) (hu : ∀ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, ‖l‖ = 1) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ (2 * N : ℝ) ^ ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card * (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card) ∧
      ∀ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, ∀ i j, IsIntegral ℤ ((r : ℂ) * PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l i j) := by
  obtain ⟨G, hG, h_eq_hyp_7670⟩ := PolynomialRingsNs2058.card_nat_deg_mem_of_separable_lem hA hN hsep
  have core_arithmetic_exists_lem_828 : (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card ≠ 0 := (Finset.card_pos.2 (PolynomialRingsNs2058.poly_ne_zero_of_mvpoly_lem_4 δ hsep hn)).ne'
  have hG' : (derivative G).natDegree ≤ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card - 1 := by rw [← h_eq_hyp_7670]; exact natDegree_derivative_le G
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) h_eq_hyp_7670.le hG' (Or.inl core_arithmetic_exists_lem_828)
  have mvpoly_poly_coeff_eq_lem_106 := congrArg (Polynomial.map (Int.castRingHom ℂ)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map, hG] at mvpoly_poly_coeff_eq_lem_106
  have h_eq_hyp_322 : ∀ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, ((G.resultant (derivative G) (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card - 1) : ℤ) : ℂ) =
      eval ((N : ℂ) * l) (derivative (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ)))) *
        eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ)) := by
    intro l hl
    have := congrArg (eval ((N : ℂ) * l)) mvpoly_poly_coeff_eq_lem_106
    rw [eval_add, eval_mul, eval_mul, PolynomialRingsNs2058.deriv_prod_ne_zero_lem hl, zero_mul, zero_add, eval_C] at this
    rw [this, eq_intCast]
  have h_step_hyp_18768 : (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hgd : (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ))).natDegree = (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card := by
    rw [natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have mvpoly_poly_tot_deg_le_lem_206 : ((G.resultant (derivative G) (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card - 1) : ℤ) : ℂ) =
      ∏ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, eval ((N : ℂ) * l) (derivative (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ)))) := by
    have e1 := resultant_map_map G (derivative G) (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card - 1) (Int.castRingHom ℂ)
    rw [← derivative_map, hG, eq_intCast] at e1
    have e2 := resultant_eq_prod_eval (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ)))
      (derivative (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ)))) ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card - 1)
      (by have := natDegree_derivative_le (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ))); rwa [hgd] at this)
      (IsAlgClosed.splits _)
    rw [hgd, h_step_hyp_18768.leadingCoeff, one_pow, one_mul] at e2
    rw [← e1, e2]
    have hroots : (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ))).roots = (PolynomialRingsNs2058.coreArithmeticDef_62 δ).val.map (fun μ => (N : ℂ) * μ) := by
      rw [PolynomialRingsNs2058.matrix_linear_eq_lem_4508, roots_multiset_prod_X_sub_C]
    rw [hroots, Multiset.map_map]
    exact Finset.prod_map_val _ _
  set Res := G.resultant (derivative G) (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card - 1)
  have h_step_hyp_14068 : (Res : ℂ) ≠ 0 := by
    rw [mvpoly_poly_tot_deg_le_lem_206, Finset.prod_ne_zero_iff]; exact fun l hl => PolynomialRingsNs2058.schemes_curves_ne_zero_lem_158 hN hl
  refine ⟨Res.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h_step_hyp_14068), ?_, ?_⟩
  · have e : (Res.natAbs : ℝ) = ‖(Res : ℂ)‖ := by rw [Complex.norm_intCast]; push_cast [Nat.cast_natAbs]; rfl
    rw [e, mvpoly_poly_tot_deg_le_lem_206, norm_prod, pow_mul]
    calc ∏ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (X - C ((N : ℂ) * μ))))‖
        ≤ ∏ _l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, (2 * N : ℝ) ^ (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l hl => PolynomialRingsNs2058.schemes_curves_le_lem_428 hu hN hl
      _ = _ := Finset.prod_const _
  · intro l hl i j
    have hQ : IsIntegral ℤ (eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ))) := by
      have h : IsIntegral ℤ ((integralClosure ℤ ℂ).val (aeval (⟨_, PolynomialRingsNs2058.matrix_linear_prop_lem_1838 hA hl⟩ : integralClosure ℤ ℂ) q)) :=
        (aeval (⟨_, PolynomialRingsNs2058.matrix_linear_prop_lem_1838 hA hl⟩ : integralClosure ℤ ℂ) q).2
      rw [← algebraMap_int_eq, eval_map_algebraMap]
      have e := Polynomial.aeval_algHom_apply (integralClosure ℤ ℂ).val (⟨_, PolynomialRingsNs2058.matrix_linear_prop_lem_1838 hA hl⟩ : integralClosure ℤ ℂ) q
      rw [← e] at h
      exact h
    have h_eq_hyp_1326 : IsIntegral ℤ ((Res : ℂ) * PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) l i j) := by
      have key : ∀ a b c : ℂ, a ≠ 0 → a * b * (a⁻¹ * c) = b * c := fun a b c ha => by field_simp
      rw [PolynomialRingsNs2058.deriv_prod_mem_lem_14 hA hN hl, Matrix.smul_apply, smul_eq_mul, h_eq_hyp_322 l hl, key _ _ _ (PolynomialRingsNs2058.schemes_curves_ne_zero_lem_158 hN hl)]
      exact hQ.mul (PolynomialRingsNs2058.prod_mem_lem_354 hA i j)
    have e : ((Res.natAbs : ℕ) : ℂ) = ((|Res| : ℤ) : ℂ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
    rcases abs_choice Res with h | h
    · rw [e, h]; exact h_eq_hyp_1326
    · rw [e, h, Int.cast_neg, neg_mul]; exact h_eq_hyp_1326.neg

end h_step_hyp_63152

section PolynomialRingsNs712
open PureShimura
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_6410 (R : MatrixLinearNs932 L (K := ℂ) (PolynomialRingsNs2058.T 𝔱)) {c : ℕ} {a : Fin n → ℂ} (ha : a ∈ PolynomialRingsNs2058.T 𝔱) (hz : MatrixLinearNs2588 L c a)
    (i : Fin R.m) : ∃ k : ℤ, R.α i a = k := by
  by_contra h
  push_neg at h
  have core_arithmetic_eq_lem_15176 : R.z i ∈ Module.End.eigenspace (ad L ℂ a).mulVecLin (R.α i a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]; exact ((R.norm_le_of_matrix_abs_lem_2 a ha).2 i).1
  have htop : R.z i ∈ ⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k := by rw [hz]; exact Submodule.mem_top
  have hle : (⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k) ≤
      ⨆ μ, ⨆ (_ : μ ≠ R.α i a), Module.End.eigenspace (ad L ℂ a).mulVecLin μ :=
    iSup₂_le fun k _ => le_iSup₂_of_le (k : ℂ) (fun e => h k e.symm) le_rfl
  have hdis := Module.End.eigenspaces_iSupIndep (ad L ℂ a).mulVecLin (R.α i a)
  exact (R.matrix_linear_iff_of_submodule_lem_24 i).1 (Submodule.disjoint_def.1 hdis _ core_arithmetic_eq_lem_15176 (hle htop))

theorem PolynomialRingsNs2058.matrix_linear_eq_lem_11628 (R : MatrixLinearNs932 L (K := ℂ) (PolynomialRingsNs2058.T 𝔱)) {a : Fin n → ℂ} (ha : a ∈ PolynomialRingsNs2058.T 𝔱) :
    ad L ℂ a = ∑ i, R.α i a • R.π i := by
  have key : ∀ y, ad L ℂ a *ᵥ y = (∑ i, R.α i a • R.π i) *ᵥ y := by
    intro y
    obtain ⟨ht, hs⟩ := R.dec y
    have e : y = (y - ∑ i, R.π i *ᵥ y) + ∑ i, R.π i *ᵥ y := by abel
    rw [sum_mulVec]
    conv_lhs => rw [e]
    rw [mulVec_add, (R.norm_le_of_matrix_abs_lem_2 a ha).1 _ ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hs i)
    rw [smul_mulVec, ← hb, mulVec_smul, ((R.norm_le_of_matrix_abs_lem_2 a ha).2 i).1, smul_comm]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem PolynomialRingsNs2058.matrix_exists_lem_82 (a : Fin n → ℂ) : ad L ℂ (star a) = (ad L ℂ a).map star := by
  ext i j
  simp [ad, Matrix.sum_apply]

theorem PolynomialRingsNs2058.matrix_mem_of_det_lem (hp : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) : (matrix_linear_mem_lem_2370 L ℂ)⁻¹ = ((matrix_linear_mem_lem_2370 L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) := by
  apply Matrix.inv_eq_right_inv
  have hk : matrix_linear_mem_lem_2370 L ℂ = (Rat.castHom ℂ).mapMatrix (matrix_linear_mem_lem_2370 L ℚ) := by ext i j; simp [matrix_linear_mem_lem_2370]
  rw [hk, show ((matrix_linear_mem_lem_2370 L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) = (Rat.castHom ℂ).mapMatrix (matrix_linear_mem_lem_2370 L ℚ)⁻¹ from rfl, ← map_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hp), map_one]

theorem PolynomialRingsNs2058.matrixLinearDef_1292 (R : MatrixLinearNs932 L (K := ℂ) (PolynomialRingsNs2058.T 𝔱)) {J : Fin n → ℝ} (hp : J ∈ matrix_linear_nonempty_lem_12 L) (hinv : Function.Involutive R.matrix_linear_eq_lem_8260)
    (hst : ∀ i, (R.π i).map star = R.π (R.matrix_linear_eq_lem_8260 i)) (K : Subfield ℂ) (hK : ∀ i j k, R.π i j k ∈ K)
    (c : ℕ) (a : Fin n → ℂ) (ha : a ∈ PolynomialRingsNs2058.T 𝔱) (hz : MatrixLinearNs2588 L c a) : star a = -a ∧ ∀ j, a j ∈ K := by
  choose k hk using PolynomialRingsNs2058.matrix_linear_eq_lem_6410 R ha hz
  have h_mem_hyp_3914 : ∀ p r, ad L ℂ a p r ∈ K := by
    intro p r
    rw [PolynomialRingsNs2058.matrix_linear_eq_lem_11628 R ha, Matrix.sum_apply]
    exact K.sum_mem fun i _ => by rw [Matrix.smul_apply, smul_eq_mul, hk]; exact K.mul_mem (intCast_mem K _) (hK i p r)
  refine ⟨?_, ?_⟩
  · apply matrix_inj_exists_lem hp
    rw [PolynomialRingsNs2058.matrix_exists_lem_82, matrix_linear_eq_lem_11984, PolynomialRingsNs2058.matrix_linear_eq_lem_11628 R ha]
    have e2 : ∀ i, ((k (R.matrix_linear_eq_lem_8260 i) : ℤ) : ℂ) = -(k i : ℂ) := fun i => by
      rw [← hk, ← hk, ((R.norm_le_of_matrix_abs_lem_2 a ha).2 i).2]
    have term : ∀ i, (starRingEnd ℂ).mapMatrix (R.α i a • R.π i) = ((k i : ℤ) : ℂ) • R.π (R.matrix_linear_eq_lem_8260 i) := by
      intro i; rw [← hst i, hk i]; ext p r
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        smul_eq_mul, map_mul, map_intCast]; rfl
    have rhs : -(∑ i, R.α i a • R.π i) = ∑ i, ((k i : ℤ) : ℂ) • R.π (R.matrix_linear_eq_lem_8260 i) := by
      simp_rw [hk]
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.Involutive.coe_toPerm, e2, neg_smul, neg_neg]
    rw [rhs, show (∑ i, R.α i a • R.π i).map star = (starRingEnd ℂ).mapMatrix (∑ i, R.α i a • R.π i) from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ => term i
  · have diff_det_eq_of_matrix_lem_6 : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0 := det_ne_zero_lem_14 hp
    have hC : (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0 := det_ne_zero_lem_14 hp
    have e : a = (matrix_linear_mem_lem_2370 L ℂ)⁻¹ *ᵥ (matrix_linear_mem_lem_2370 L ℂ *ᵥ a) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hC), one_mulVec]
    have core_arithmetic_eq_lem_15176 : ∀ q, (matrix_linear_mem_lem_2370 L ℂ *ᵥ a) q ∈ K := by
      intro q
      have h1 : (matrix_linear_mem_lem_2370 L ℂ *ᵥ a) q = Pi.single q 1 ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ a := by rw [single_dotProduct, one_mul]
      rw [h1, matrix_linear_eq_lem_12614, Matrix.trace]
      refine K.sum_mem fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine K.sum_mem fun k _ => K.mul_mem (PolynomialRingsNs2058.matrix_mem_lem_232 K (fun m => ?_) j k) (h_mem_hyp_3914 k j)
      rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]
    intro j
    rw [e]
    refine PolynomialRingsNs2058.matrix_linear_mem_lem_2722 K (fun p r => ?_) core_arithmetic_eq_lem_15176 j
    rw [PolynomialRingsNs2058.matrix_mem_of_det_lem diff_det_eq_of_matrix_lem_6, Matrix.map_apply]; exact SubfieldClass.ratCast_mem K _

end PolynomialRingsNs712

section CombinatoricsGraphNs366
open PureShimura Polynomial
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem PolynomialRingsNs2058.card_lt_lem_46 (δ : CoreArithmeticNs1920 n ℚ) : (minpoly ℚ δ).rootSet ℂ = ↑(PolynomialRingsNs2058.coreArithmeticDef_62 δ) := by
  ext l; rw [Finset.mem_coe, PolynomialRingsNs2058.supp_iff_lem_4, mem_rootSet]
  exact ⟨fun h => h.2, fun h => ⟨minpoly.ne_zero (PolynomialRingsNs2058.int δ), h⟩⟩

theorem PolynomialRingsNs2058.matrix_linear_lt_lem_4 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ matrix_linear_nonempty_lem_12 L) : 0 < (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card := by
  by_contra h0
  have hm : (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card = 0 := by omega
  have hd := PolynomialRingsNs2058.matrix_linear_exists_lem_22 hy.hs
  have core_arithmetic_eq_lem_7230 : ∀ y, y ∈ PolynomialRingsNs2058.T 𝔱 := by
    intro y
    obtain ⟨c, hc⟩ := hd.artin_galois_le_of_submodule_sum_lem y
    have : ∑ i, c i • PolynomialRingsNs2058.submoduleDef_176 δ (PolynomialRingsNs2058.lam δ i) = 0 := by
      apply Finset.sum_eq_zero; intro i _; exact absurd i.2 (by omega)
    rwa [this, sub_zero] at hc
  have hn := hy.hs.hn
  have h1 : ad L ℂ (Pi.single ⟨0, hn⟩ 1) = 0 := by
    ext i j
    have := congrFun (PolynomialRingsNs2058.matrixLinearDef_184 hy.hs (core_arithmetic_eq_lem_7230 (Pi.single ⟨0, hn⟩ 1)) (core_arithmetic_eq_lem_7230 (Pi.single j 1))) i
    simpa [mulVec_single] using this
  have := congrFun (matrix_linear_eq_zero_lem_210 hp h1) ⟨0, hn⟩
  simp at this

theorem PolynomialRingsNs2058.card_ne_zero_lem_30 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : PolynomialRingsNs2058.lam δ i ≠ -1 := by
  intro h
  apply PolynomialRingsNs2058.matrix_linear_ne_of_card_lem_2 hy i
  apply PolynomialRingsNs2058.inj_eq_lem_42
  rw [PolynomialRingsNs2058.card_eq_lem_46 hy, h, star_neg, star_one]

theorem PolynomialRingsNs2058.matrix_linear_ne_zero_lem_224 (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) (i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card) : (PolynomialRingsNs2058.lam δ i).im ≠ 0 := by
  intro h0
  have hn := hy.hu _ (PolynomialRingsNs2058.card_ne_lem i)
  have h2 := Complex.normSq_eq_norm_sq (PolynomialRingsNs2058.lam δ i)
  rw [hn, Complex.normSq_apply, h0, mul_zero, add_zero, one_pow] at h2
  have : (PolynomialRingsNs2058.lam δ i).re = 1 ∨ (PolynomialRingsNs2058.lam δ i).re = -1 := by
    have : ((PolynomialRingsNs2058.lam δ i).re - 1) * ((PolynomialRingsNs2058.lam δ i).re + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · exact PolynomialRingsNs2058.inj_ne_of_card_lem i (Complex.ext (by simpa using h) (by simpa using h0))
  · exact PolynomialRingsNs2058.card_ne_zero_lem_30 hy i (Complex.ext (by simpa using h) (by simpa using h0))

theorem PolynomialRingsNs2058.sum_iff_lem (hy : PolynomialRingsNs2058.PolynomialRingsNs2228 L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ matrix_linear_nonempty_lem_12 L) :
    Lie.CombinatoricsGraphNs366 (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rw [mem_rootSet] at hx
    exact ⟨minpoly ℚ δ, minpoly.monic (PolynomialRingsNs2058.int δ), by rw [← aeval_def]; exact hx.2⟩
  · obtain i : Fin (PolynomialRingsNs2058.ArtinGaloisNs46 δ).card := ⟨0, PolynomialRingsNs2058.matrix_linear_lt_lem_4 hy hp⟩
    exact ⟨PolynomialRingsNs2058.lam δ i, PolynomialRingsNs2058.poly_coeff_prod_mem_lem_2 _ (PolynomialRingsNs2058.card_ne_lem i), PolynomialRingsNs2058.matrix_linear_ne_zero_lem_224 hy i⟩
  · intro σ a ha
    refine ⟨?_, ?_⟩
    · have hle : IntermediateField.map σ.toRingHom.toRatAlgHom (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) ≤
          IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) := by
        rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        rintro _ ⟨l, hl, rfl⟩
        apply IntermediateField.subset_adjoin
        rw [PolynomialRingsNs2058.card_lt_lem_46] at hl ⊢
        exact PolynomialRingsNs2058.artin_galois_mem_lem_1242 σ.toRingHom hl
      exact hle ((IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩)
    · let E : Subfield ℂ := (σ.toRingHom.comp (starRingEnd ℂ)).eqLocusField ((starRingEnd ℂ).comp σ.toRingHom)
      have hE : IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ E.toIntermediateField (fun q => by
          show σ (star (q : ℂ)) = star (σ (q : ℂ)); simp) := by
        rw [IntermediateField.adjoin_le_iff]
        intro l hl
        rw [PolynomialRingsNs2058.card_lt_lem_46] at hl
        have h1 := hy.hu l hl
        have h2 := hy.hu _ (PolynomialRingsNs2058.artin_galois_mem_lem_1242 σ.toRingHom hl)
        show σ (star l) = star (σ l)
        rw [PolynomialRingsNs2058.submodule_eq_of_norm_lem h1, map_inv₀]
        exact (PolynomialRingsNs2058.submodule_eq_of_norm_lem h2).symm
      exact hE ha

end CombinatoricsGraphNs366

section Main
open PureShimura Polynomial

theorem PolynomialRingsNs2058.core_arithmetic_eq_lem_14982 {n : ℕ} (u v : Fin n → ℝ) : mvpoly_poly_eq_lem_10 (u + v) = mvpoly_poly_eq_lem_10 u + mvpoly_poly_eq_lem_10 v := by funext i; simp [mvpoly_poly_eq_lem_10]
theorem PolynomialRingsNs2058.submodule_iff_lem_148 {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : mvpoly_poly_eq_lem_10 (a • v) = (a : ℂ) • mvpoly_poly_eq_lem_10 v := by funext i; simp [mvpoly_poly_eq_lem_10]

theorem PolynomialRingsNs2058.polynomial_rings_exists_lem {n : ℕ} {δ : CoreArithmeticNs1920 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)} (ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a)
    {x : Fin n → ℝ} (hx : x ∈ matrixLinearDef_666 𝔱) : PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ *ᵥ mvpoly_poly_eq_lem_10 x = mvpoly_poly_eq_lem_10 x := by
  induction hx using Submodule.span_induction with
  | mem v core_arithmetic_eq_lem_15176 =>
    obtain ⟨a, ha, rfl⟩ := core_arithmetic_eq_lem_15176
    have e : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) = PolynomialRingsNs2058.coeff_deg_sum_mem_lem a := rfl
    rw [e, PolynomialRingsNs2058.matrix_linear_eq_lem_9414, (ht a).1 ha]
  | zero =>
    have e : mvpoly_poly_eq_lem_10 (0 : Fin n → ℝ) = 0 := by funext i; simp [mvpoly_poly_eq_lem_10]
    rw [e, mulVec_zero]
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [PolynomialRingsNs2058.core_arithmetic_eq_lem_14982, mulVec_add, hu, core_arithmetic_eq_lem_15176]
  | smul a v _ core_arithmetic_eq_lem_15176 => rw [PolynomialRingsNs2058.submodule_iff_lem_148, mulVec_smul, core_arithmetic_eq_lem_15176]

theorem matrix_linear_eq_lem_6658 : IsPolyLogSuppNeZeroPred := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, prop_fld_860, h_step_hyp_54376⟩, ⟨hhom, ⟨N, h_step_hyp_62672, h_exists_hyp_264⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (matrix_linear_mem_lem_2370 D.L ℚ).det ≠ 0 := det_ne_zero_lem_14 D.mem
  have det_ne_zero_fld : (matrix_linear_mem_lem_2370 D.L ℂ).det ≠ 0 := det_ne_zero_lem_14 D.mem
  obtain ⟨val_fld_4070, diff_det_eq_of_matrix_lem_6, A, -, hA, -⟩ := h_exists_hyp_264
  have hs : PolynomialRingsNs2058.AbelianHeightsNs16 D.L δ 𝔱 := ⟨hk, hhom.1, diff_det_eq_of_matrix_lem_6, h_step_hyp_54376, prop_fld_860, hsep, hreg, hn⟩
  have hxp : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := PolynomialRingsNs2058.polynomial_rings_exists_lem h_step_hyp_54376 hadm.2.2
  have hu : ∀ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := PolynomialRingsNs2058.matrix_linear_exists_lem_936 δ hl
    exact PolynomialRingsNs2058.matrix_linear_eq_lem_208 hs x hxp hfix abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
  have hy : PolynomialRingsNs2058.PolynomialRingsNs2228 D.L δ 𝔱 := ⟨hs, det_ne_zero_fld, hu⟩
  obtain ⟨r, hr0, h_card_le_hyp_374, h_step_hyp_2084⟩ := PolynomialRingsNs2058.tensor_liouville_le_lem_2 hA val_fld_4070 hsep hn hu
  have IsPolyCoeffNatDegLePred6 : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => PolynomialRingsNs2058.poly_coeff_prod_mem_lem_2 μ h
  have hst : ∀ i, (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map star =
      PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i)) := by
    intro i
    rw [show (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map star =
      (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, PolynomialRingsNs2058.matrix_linear_eq_lem_310 hs _ (PolynomialRingsNs2058.card_ne_lem i),
      PolynomialRingsNs2058.card_eq_lem_46 hy]
    rfl
  refine ⟨PolynomialRingsNs2058.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos val_fld_4070 hr0, PolynomialRingsNs2058.sum_iff_lem hy D.mem⟩, fun i => ?_, ?_⟩, IsPolyCoeffNatDegLePred6, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card * (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card) := by exact_mod_cast h_card_le_hyp_374
    have hd : (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card ≤ D.n := by rw [PolynomialRingsNs2058.separable_card_nat_deg_lt_lem δ hsep]; exact     IsPolyCoeffNatDegLePred6
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card * (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨PolynomialRingsNs2058.poly_mem_lem_8 _, fun p j => ?_, fun p j => PolynomialRingsNs2058.matrix_linear_mem_lem_2088 _ hK (PolynomialRingsNs2058.card_ne_lem i) p j, fun j => PolynomialRingsNs2058.matrix_linear_mem_of_card_lem_2 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_step_hyp_28792 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_step_hyp_28792.mul (h_step_hyp_2084 _ (PolynomialRingsNs2058.card_ne_lem i) p j)
    · have hσ : σ (PolynomialRingsNs2058.lam δ i) ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ := by
        refine Finset.mem_erase.2 ⟨fun h => PolynomialRingsNs2058.inj_ne_of_card_lem i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact PolynomialRingsNs2058.artin_galois_mem_lem_1242 σ.toRingHom (PolynomialRingsNs2058.card_ne_lem i)
      obtain ⟨j, hj⟩ := PolynomialRingsNs2058.sum_exists_lem_246 hσ
      refine ⟨j, ?_⟩
      show (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map σ = PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ j)
      rw [PolynomialRingsNs2058.matrix_linear_eq_lem_310 hs σ (PolynomialRingsNs2058.card_ne_lem i), ← hj]
  · intro c a ha hz
    exact PolynomialRingsNs2058.matrixLinearDef_1292 (PolynomialRingsNs2058.R hy) D.mem (fun i => PolynomialRingsNs2058.card_eq_lem_408 hy i) hst _ (fun i p j => PolynomialRingsNs2058.matrix_linear_mem_lem_2088 _ hK (PolynomialRingsNs2058.card_ne_lem i) p j) c a ha hz
  · intro χ hχ
    rw [PolynomialRingsNs2058.card_lt_lem_46, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (PolynomialRingsNs2058.matrix_linear_prop_lem_1838 hA hχ)

end Main

end PureShimura.CoreArithmeticNs2568

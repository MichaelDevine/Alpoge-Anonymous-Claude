module
public import Proofs.SchemesCurves.SchemeSettingBombieriLang
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open Module

variable {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]

private theorem schemes_curves_eq_zero_lem_48 (d : Derivation ℚ K K) (a : k) :
    d (algebraMap k K a) = 0 := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hsep : (minpoly ℚ a).Separable := (minpoly.irreducible hint).separable
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval (algebraMap k K a) (minpoly ℚ a) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h := d.map_aeval (minpoly ℚ a) (algebraMap k K a)
  rw [witt_subspace_prop_of_mvpoly_poly_lem_138, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero witt_subspace_prop_of_mvpoly_poly_lem_138)

private noncomputable def matrixLinearDef_1460 (d : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, d.leibniz, schemes_curves_eq_zero_lem_48, smul_zero, add_zero,
          RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    (fun a b => d.leibniz a b)

private theorem matrix_linear_prop_lem_2010 (d : Derivation ℚ K K) (x : K) :
    matrixLinearDef_1460 (k := k) d x = d x := rfl

private noncomputable def matrixLinearDef_308 (d : Derivation k K K) : Derivation ℚ K K :=
  Derivation.mk' (d : K →ₗ[k] K).toAddMonoidHom.toRatLinearMap (fun a b => d.leibniz a b)

variable (k) in
private noncomputable def mvpolyPolySumDef_66 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K) (j : Fin n) :
    Ω[K⁄k] →ₗ[K] K :=
  (matrixLinearDef_1460 (deriv_sum_eq_of_coeff_lem j)).liftKaehlerDifferential

private theorem matrix_linear_eq_lem_8104 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K) (j : Fin n) (z : K) :
    mvpolyPolySumDef_66 k deriv_sum_eq_of_coeff_lem j (KaehlerDifferential.D k K z) = deriv_sum_eq_of_coeff_lem j z := by
  simp [mvpolyPolySumDef_66, matrix_linear_prop_lem_2010]

private theorem sum_eq_lem_1162 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Dual K (Ω[K⁄k])) : φ = ∑ j, deriv_sum_eq_of_coeff_lem.repr
      (matrixLinearDef_308 (φ.compDer (KaehlerDifferential.D k K))) j • mvpolyPolySumDef_66 k deriv_sum_eq_of_coeff_lem j := by
  apply Derivation.liftKaehlerDifferential_unique
  ext z
  set d := matrixLinearDef_308 (φ.compDer (KaehlerDifferential.D k K))
  have h : d z = ∑ j, deriv_sum_eq_of_coeff_lem.repr d j * deriv_sum_eq_of_coeff_lem j z := by
    calc d z = (∑ j, deriv_sum_eq_of_coeff_lem.repr d j • deriv_sum_eq_of_coeff_lem j) z := by rw [deriv_sum_eq_of_coeff_lem.sum_repr]
      _ = ∑ j, deriv_sum_eq_of_coeff_lem.repr d j * deriv_sum_eq_of_coeff_lem j z := by
        rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
        simp
  show φ (KaehlerDifferential.D k K z) =
    (∑ j, deriv_sum_eq_of_coeff_lem.repr d j • mvpolyPolySumDef_66 k deriv_sum_eq_of_coeff_lem j) (KaehlerDifferential.D k K z)
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, matrix_linear_eq_lem_8104, smul_eq_mul]
  exact h

private theorem lin_indep_prop_lem_18 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) :
    LinearIndependent K (mvpolyPolySumDef_66 k deriv_sum_eq_of_coeff_lem) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hd : ∑ j, g j • deriv_sum_eq_of_coeff_lem j = 0 := by
    ext z
    have := LinearMap.congr_fun hg (KaehlerDifferential.D k K z)
    simpa [matrix_linear_eq_lem_8104] using this
  exact Fintype.linearIndependent_iff.mp deriv_sum_eq_of_coeff_lem.linearIndependent g hd

variable (k) in
private noncomputable def matrixLinearDef_220 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K) :
    Ω[K⁄k] →ₗ[K] (Fin n → K) :=
  LinearMap.pi (mvpolyPolySumDef_66 k deriv_sum_eq_of_coeff_lem)

private theorem matrix_linear_eq_lem_10428 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K) (z : K) :
    matrixLinearDef_220 k deriv_sum_eq_of_coeff_lem (KaehlerDifferential.D k K z) = fun j => deriv_sum_eq_of_coeff_lem j z := by
  ext j
  simp [matrixLinearDef_220, matrix_linear_eq_lem_8104]

private theorem inj_prop_lem_138 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (matrixLinearDef_220 k deriv_sum_eq_of_coeff_lem) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine (forall_dual_apply_eq_zero_iff K w).mp fun φ => ?_
  rw [sum_eq_lem_1162 deriv_sum_eq_of_coeff_lem φ]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congr_fun hw j
  simp only [matrixLinearDef_220, LinearMap.pi_apply, Pi.zero_apply] at this
  rw [this, mul_zero]

private theorem bij_prop_lem_32 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (matrixLinearDef_220 k deriv_sum_eq_of_coeff_lem) := by
  have hinj := inj_prop_lem_138 (k := k) deriv_sum_eq_of_coeff_lem
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  have hle : finrank K (Ω[K⁄k]) ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have IsSumExistsPred28 : n ≤ finrank K (Ω[K⁄k]) := by
    have := (lin_indep_prop_lem_18 (k := k) deriv_sum_eq_of_coeff_lem).fintype_card_le_finrank
    rwa [Fintype.card_fin, Subspace.dual_finrank_eq] at this
  refine ⟨hinj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  simp only [finrank_fin_fun]
  omega

variable (k) in
private noncomputable def matrixLinearDef_1402 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K) :
    ⋀[K]^n (Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap (matrixLinearDef_220 k deriv_sum_eq_of_coeff_lem))

private theorem matrix_det_eq_lem_56 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K) (z : Fin n → K) :
    matrixLinearDef_1402 k deriv_sum_eq_of_coeff_lem (wedgeD k n z) = (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (z i)).det := by
  rw [matrixLinearDef_1402, wedgeD, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  simp only [matrix_linear_eq_lem_10428]
  rfl

private theorem bij_prop_lem_4 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (matrixLinearDef_1402 k deriv_sum_eq_of_coeff_lem) := by
  obtain ⟨hinj, hsurj⟩ := bij_prop_lem_32 (k := k) deriv_sum_eq_of_coeff_lem
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  let e := LinearEquiv.ofBijective (matrixLinearDef_220 k deriv_sum_eq_of_coeff_lem) ⟨hinj, hsurj⟩
  have hrank : finrank K (Ω[K⁄k]) = n := by simpa using e.finrank_eq
  have matrix_linear_le_lem_796 : matrixLinearDef_1402 k deriv_sum_eq_of_coeff_lem (exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1)) = 1 := by
    rw [matrixLinearDef_1402, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.compLinearMap_apply]
    have : (fun i => matrixLinearDef_220 k deriv_sum_eq_of_coeff_lem (e.symm (Pi.single i 1))) = (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      change e (e.symm (Pi.single i 1)) j = _
      rw [e.apply_symm_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, Ne.symm hij]
    rw [this]
    exact Matrix.det_one
  have hs : Function.Surjective (matrixLinearDef_1402 k deriv_sum_eq_of_coeff_lem) := fun y =>
    ⟨y • exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1), by
      rw [map_smul, matrix_linear_le_lem_796, smul_eq_mul, mul_one]⟩
  refine ⟨?_, hs⟩
  rwa [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [exteriorPower.finrank_eq, hrank, Nat.choose_self, finrank_self]

theorem matrix_linear_eq_lem_9578 : MatrixDetInjStruct2 := by
  intro k K _ _ _ _ _ n m deriv_sum_eq_of_coeff_lem
  let φ := LinearEquiv.ofBijective (matrixLinearDef_1402 k deriv_sum_eq_of_coeff_lem) (bij_prop_lem_4 deriv_sum_eq_of_coeff_lem)
  let ev : PluriForm k K n m ≃ₗ[K] K :=
    (PiTensorProduct.congr fun _ => φ).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin m) K).toLinearEquiv
  refine ⟨ev.toLinearMap, ev.injective, fun z => ?_⟩
  simp only [ev, LinearEquiv.coe_coe, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    AlgEquiv.toLinearEquiv_apply, PiTensorProduct.constantBaseRingEquiv_tprod]
  exact Finset.prod_congr rfl fun e _ => matrix_det_eq_lem_56 deriv_sum_eq_of_coeff_lem (z e)

end Arithmetic2.V.SchemeSetting

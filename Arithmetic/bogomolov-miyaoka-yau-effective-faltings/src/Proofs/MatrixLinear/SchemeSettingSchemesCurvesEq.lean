module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open Module Polynomial

variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K]

private theorem schemes_curves_eq_zero_lem_48 (δ : Derivation ℚ K K) (c : k) :
    δ (algebraMap k K c) = 0 := by
  have hsep : (minpoly ℚ c).Separable := Algebra.IsSeparable.isSeparable ℚ c
  have h0 : aeval (algebraMap k K c) (minpoly ℚ c) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h1 := congrArg δ h0
  rw [Derivation.map_aeval, map_zero] at h1
  have h2 : aeval (algebraMap k K c) (derivative (minpoly ℚ c)) ≠ 0 := by
    rw [Polynomial.aeval_algebraMap_apply]
    exact (_root_.map_ne_zero _).2 (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ c))
  exact (smul_eq_zero.1 h1).resolve_left h2

private noncomputable def matrixLinearDef_98 (δ : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun c x => by
        simp [Algebra.smul_def, schemes_curves_eq_zero_lem_48] }
    fun a b => δ.leibniz a b

private noncomputable def matrixLinearDef_1584 (δ : Derivation ℚ K K) : Ω[K⁄k] →ₗ[K] K :=
  (matrixLinearDef_98 δ).liftKaehlerDifferential

private theorem matrix_linear_prop_lem_1006 (δ : Derivation ℚ K K) (v : K) :
    matrixLinearDef_1584 (k := k) δ (KaehlerDifferential.D k K v) = δ v := by
  simp [matrixLinearDef_1584, matrixLinearDef_98]

private theorem sum_eq_lem_342 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Ω[K⁄k] →ₗ[K] K) :
    φ = ∑ j, deriv_sum_eq_of_coeff_lem.repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ) j •
      matrixLinearDef_1584 (deriv_sum_eq_of_coeff_lem j) := by
  apply Derivation.liftKaehlerDifferential_unique
  ext v
  have h := congrArg (fun d : Derivation ℚ K K => Derivation.coeFnAddMonoidHom d v)
    (deriv_sum_eq_of_coeff_lem.sum_repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ))
  simp only [map_sum, Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  simp only [Derivation.coe_comp, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Derivation.coeFn_coe, Function.comp_apply, LinearMap.coe_sum, LinearMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, matrix_linear_prop_lem_1006, smul_eq_mul]
  rw [h]
  rfl

private theorem inj_eq_lem_308 {n : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (LinearMap.pi fun j => matrixLinearDef_1584 (k := k) (deriv_sum_eq_of_coeff_lem j)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ω hω
  rw [LinearMap.mem_ker] at hω
  refine (Module.forall_dual_apply_eq_zero_iff K ω).1 fun φ => ?_
  have hj : ∀ j, matrixLinearDef_1584 (deriv_sum_eq_of_coeff_lem j) ω = 0 := fun j => by simpa using congrFun hω j
  rw [sum_eq_lem_342 deriv_sum_eq_of_coeff_lem φ]
  simp [hj]

private noncomputable def matrixLinearDef_420 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) :
    Ω[K⁄k] [⋀^Fin n]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).compLinearMap
    (LinearMap.pi fun j => matrixLinearDef_1584 (deriv_sum_eq_of_coeff_lem j))

private theorem matrix_det_eq_lem_328 {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K))
    (ω : Fin n → Ω[K⁄k]) :
    matrixLinearDef_420 deriv_sum_eq_of_coeff_lem ω = (Matrix.of fun i j => matrixLinearDef_1584 (deriv_sum_eq_of_coeff_lem j) (ω i)).det :=
  rfl

theorem matrix_linear_eq_lem_948 : InjStruct16 := by
  intro k K _ _ _ _ _ n hn deriv_sum_eq_of_coeff_lem
  refine ⟨exteriorPower.alternatingMapLinearEquiv (matrixLinearDef_420 deriv_sum_eq_of_coeff_lem), ?_, ?_⟩
  · intro v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, matrix_det_eq_lem_328]
    congr 1
    ext i j
    simp [matrix_linear_prop_lem_1006]
  · have hfin : FiniteDimensional K Ω[K⁄k] := Module.finite_of_rank_eq_nat hn
    have hrank : finrank K Ω[K⁄k] = n := Module.finrank_eq_of_rank_eq hn
    have hsurj : Function.Surjective
        (LinearMap.pi fun j => matrixLinearDef_1584 (k := k) (deriv_sum_eq_of_coeff_lem j)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hrank, Module.finrank_fin_fun])).1 (inj_eq_lem_308 deriv_sum_eq_of_coeff_lem)
    choose e he using fun i : Fin n => hsurj (Pi.single i 1)
    set E := exteriorPower.alternatingMapLinearEquiv (matrixLinearDef_420 (k := k) deriv_sum_eq_of_coeff_lem)
    have hE : E (exteriorPower.ιMulti K n e) = 1 := by
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, matrix_det_eq_lem_328]
      have hm : (Matrix.of fun i j => matrixLinearDef_1584 (deriv_sum_eq_of_coeff_lem j) (e i)) = 1 := by
        ext i j
        have := congrFun (he i) j
        simp only [LinearMap.pi_apply] at this
        simp [this, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hm, Matrix.det_one]
    have hw : exteriorPower.ιMulti K n e ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hE
      exact zero_ne_one hE
    have h_step_hyp_45128 : finrank K (⋀[K]^n Ω[K⁄k]) = 1 := by
      rw [exteriorPower.finrank_eq, hrank, Nat.choose_self]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hw).1 h_step_hyp_45128 x
    rw [map_smul, hE, smul_eq_mul, mul_one] at hx
    rw [hx, zero_smul]

end Arithmetic2.V.SchemeSetting

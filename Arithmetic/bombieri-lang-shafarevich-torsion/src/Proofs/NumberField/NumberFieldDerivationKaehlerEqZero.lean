module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open Module Polynomial

variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K]

private theorem alg_hom_eq_zero_of_derivation_lem_3 (δ : Derivation ℚ K K) (c : k) :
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

private noncomputable def derivationDef_9 (δ : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun c x => by
        simp [Algebra.smul_def, alg_hom_eq_zero_of_derivation_lem_3] }
    fun a b => δ.leibniz a b

private noncomputable def derivationLinearMapDef_12 (δ : Derivation ℚ K K) : Ω[K⁄k] →ₗ[K] K :=
  (derivationDef_9 δ).liftKaehlerDifferential

private theorem kaehler_eq_of_derivation_lem (δ : Derivation ℚ K K) (v : K) :
    derivationLinearMapDef_12 (k := k) δ (KaehlerDifferential.D k K v) = δ v := by
  simp [derivationLinearMapDef_12, derivationDef_9]

private theorem kaehler_sum_eq_of_derivation_lem {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Ω[K⁄k] →ₗ[K] K) :
    φ = ∑ j, aux_sym_1508.repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ) j •
      derivationLinearMapDef_12 (aux_sym_1508 j) := by
  apply Derivation.liftKaehlerDifferential_unique
  ext v
  have h := congrArg (fun d : Derivation ℚ K K => Derivation.coeFnAddMonoidHom d v)
    (aux_sym_1508.sum_repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ))
  simp only [map_sum, Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  simp only [Derivation.coe_comp, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Derivation.coeFn_coe, Function.comp_apply, LinearMap.coe_sum, LinearMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, kaehler_eq_of_derivation_lem, smul_eq_mul]
  rw [h]
  rfl

private theorem linear_map_injective_of_derivation_lem {n : ℕ}
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (LinearMap.pi fun j => derivationLinearMapDef_12 (k := k) (aux_sym_1508 j)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ω hω
  rw [LinearMap.mem_ker] at hω
  refine (Module.forall_dual_apply_eq_zero_iff K ω).1 fun φ => ?_
  have hj : ∀ j, derivationLinearMapDef_12 (aux_sym_1508 j) ω = 0 := fun j => by simpa using congrFun hω j
  rw [kaehler_sum_eq_of_derivation_lem aux_sym_1508 φ]
  simp [hj]

private noncomputable def derivationMatrixLinearMapDef_2 {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) :
    Ω[K⁄k] [⋀^Fin n]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).compLinearMap
    (LinearMap.pi fun j => derivationLinearMapDef_12 (aux_sym_1508 j))

private theorem matrix_det_eq_of_derivation_lem_20 {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K))
    (ω : Fin n → Ω[K⁄k]) :
    derivationMatrixLinearMapDef_2 aux_sym_1508 ω = (Matrix.of fun i j => derivationLinearMapDef_12 (aux_sym_1508 j) (ω i)).det :=
  rfl

theorem aux_lem_2308 : numberFieldDerivationLinearMapDef := by
  intro k K _ _ _ _ _ n hn aux_sym_1508
  refine ⟨exteriorPower.alternatingMapLinearEquiv (derivationMatrixLinearMapDef_2 aux_sym_1508), ?_, ?_⟩
  · intro v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, matrix_det_eq_of_derivation_lem_20]
    congr 1
    ext i j
    simp [kaehler_eq_of_derivation_lem]
  · have hfin : FiniteDimensional K Ω[K⁄k] := Module.finite_of_rank_eq_nat hn
    have hrank : finrank K Ω[K⁄k] = n := Module.finrank_eq_of_rank_eq hn
    have hsurj : Function.Surjective
        (LinearMap.pi fun j => derivationLinearMapDef_12 (k := k) (aux_sym_1508 j)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hrank, Module.finrank_fin_fun])).1 (linear_map_injective_of_derivation_lem aux_sym_1508)
    choose e he using fun i : Fin n => hsurj (Pi.single i 1)
    set E := exteriorPower.alternatingMapLinearEquiv (derivationMatrixLinearMapDef_2 (k := k) aux_sym_1508)
    have hE : E (exteriorPower.ιMulti K n e) = 1 := by
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, matrix_det_eq_of_derivation_lem_20]
      have hm : (Matrix.of fun i j => derivationLinearMapDef_12 (aux_sym_1508 j) (e i)) = 1 := by
        ext i j
        have := congrFun (he i) j
        simp only [LinearMap.pi_apply] at this
        simp [this, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hm, Matrix.det_one]
    have hw : exteriorPower.ιMulti K n e ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hE
      exact zero_ne_one hE
    have h_step_39849 : finrank K (⋀[K]^n Ω[K⁄k]) = 1 := by
      rw [exteriorPower.finrank_eq, hrank, Nat.choose_self]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hw).1 h_step_39849 x
    rw [map_smul, hE, smul_eq_mul, mul_one] at hx
    rw [hx, zero_smul]

end aux_sym_5167.V.aux_sym_956

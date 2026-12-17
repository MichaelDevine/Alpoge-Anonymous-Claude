module
public import Proofs.NumberField.NumberFieldDerivationKaehler
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open Module

variable {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]

private theorem alg_hom_eq_zero_of_derivation_lem_3 (d : Derivation ℚ K K) (a : k) :
    d (algebraMap k K a) = 0 := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hsep : (minpoly ℚ a).Separable := (minpoly.irreducible hint).separable
  have aux_sym_5102 : Polynomial.aeval (algebraMap k K a) (minpoly ℚ a) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h := d.map_aeval (minpoly ℚ a) (algebraMap k K a)
  rw [aux_sym_5102, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero aux_sym_5102)

private noncomputable def derivationDef_124 (d : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, d.leibniz, alg_hom_eq_zero_of_derivation_lem_3, smul_zero, add_zero,
          RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    (fun a b => d.leibniz a b)

private theorem eq_of_derivation_lem_623 (d : Derivation ℚ K K) (x : K) :
    derivationDef_124 (k := k) d x = d x := rfl

private noncomputable def derivationLinearMapDef_6 (d : Derivation k K K) : Derivation ℚ K K :=
  Derivation.mk' (d : K →ₗ[k] K).toAddMonoidHom.toRatLinearMap (fun a b => d.leibniz a b)

variable (k) in
private noncomputable def aux_decl_791 {n : ℕ} (aux_sym_1508 : Fin n → Derivation ℚ K K) (j : Fin n) :
    Ω[K⁄k] →ₗ[K] K :=
  (derivationDef_124 (aux_sym_1508 j)).liftKaehlerDifferential

private theorem kaehler_eq_of_derivation_lem_3 {n : ℕ} (aux_sym_1508 : Fin n → Derivation ℚ K K) (j : Fin n) (z : K) :
    aux_decl_791 k aux_sym_1508 j (KaehlerDifferential.D k K z) = aux_sym_1508 j z := by
  simp [aux_decl_791, eq_of_derivation_lem_623]

private theorem sum_eq_lem_400 {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Dual K (Ω[K⁄k])) : φ = ∑ j, aux_sym_1508.repr
      (derivationLinearMapDef_6 (φ.compDer (KaehlerDifferential.D k K))) j • aux_decl_791 k aux_sym_1508 j := by
  apply Derivation.liftKaehlerDifferential_unique
  ext z
  set d := derivationLinearMapDef_6 (φ.compDer (KaehlerDifferential.D k K))
  have h : d z = ∑ j, aux_sym_1508.repr d j * aux_sym_1508 j z := by
    calc d z = (∑ j, aux_sym_1508.repr d j • aux_sym_1508 j) z := by rw [aux_sym_1508.sum_repr]
      _ = ∑ j, aux_sym_1508.repr d j * aux_sym_1508 j z := by
        rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
        simp
  show φ (KaehlerDifferential.D k K z) =
    (∑ j, aux_sym_1508.repr d j • aux_decl_791 k aux_sym_1508 j) (KaehlerDifferential.D k K z)
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, kaehler_eq_of_derivation_lem_3, smul_eq_mul]
  exact h

private theorem lin_indep_of_derivation_lem_3 {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) :
    LinearIndependent K (aux_decl_791 k aux_sym_1508) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hd : ∑ j, g j • aux_sym_1508 j = 0 := by
    ext z
    have := LinearMap.congr_fun hg (KaehlerDifferential.D k K z)
    simpa [kaehler_eq_of_derivation_lem_3] using this
  exact Fintype.linearIndependent_iff.mp aux_sym_1508.linearIndependent g hd

variable (k) in
private noncomputable def aux_decl_522 {n : ℕ} (aux_sym_1508 : Fin n → Derivation ℚ K K) :
    Ω[K⁄k] →ₗ[K] (Fin n → K) :=
  LinearMap.pi (aux_decl_791 k aux_sym_1508)

private theorem kaehler_eq_of_derivation_lem_4 {n : ℕ} (aux_sym_1508 : Fin n → Derivation ℚ K K) (z : K) :
    aux_decl_522 k aux_sym_1508 (KaehlerDifferential.D k K z) = fun j => aux_sym_1508 j z := by
  ext j
  simp [aux_decl_522, kaehler_eq_of_derivation_lem_3]

private theorem injective_of_derivation_lem {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (aux_decl_522 k aux_sym_1508) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine (forall_dual_apply_eq_zero_iff K w).mp fun φ => ?_
  rw [sum_eq_lem_400 aux_sym_1508 φ]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congr_fun hw j
  simp only [aux_decl_522, LinearMap.pi_apply, Pi.zero_apply] at this
  rw [this, mul_zero]

private theorem bijective_of_derivation_lem_2 {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (aux_decl_522 k aux_sym_1508) := by
  have hinj := injective_of_derivation_lem (k := k) aux_sym_1508
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  have hle : finrank K (Ω[K⁄k]) ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have aux_sym_1561 : n ≤ finrank K (Ω[K⁄k]) := by
    have := (lin_indep_of_derivation_lem_3 (k := k) aux_sym_1508).fintype_card_le_finrank
    rwa [Fintype.card_fin, Subspace.dual_finrank_eq] at this
  refine ⟨hinj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  simp only [finrank_fin_fun]
  omega

variable (k) in
private noncomputable def auxDef_12187 {n : ℕ} (aux_sym_1508 : Fin n → Derivation ℚ K K) :
    ⋀[K]^n (Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap (aux_decl_522 k aux_sym_1508))

private theorem matrix_det_eq_of_derivation_lem_5 {n : ℕ} (aux_sym_1508 : Fin n → Derivation ℚ K K) (z : Fin n → K) :
    auxDef_12187 k aux_sym_1508 (wedgeD_2 k n z) = (Matrix.of fun i j => aux_sym_1508 j (z i)).det := by
  rw [auxDef_12187, wedgeD_2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  simp only [kaehler_eq_of_derivation_lem_4]
  rfl

private theorem bijective_of_derivation_lem {n : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (auxDef_12187 k aux_sym_1508) := by
  obtain ⟨hinj, hsurj⟩ := bijective_of_derivation_lem_2 (k := k) aux_sym_1508
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  let e := LinearEquiv.ofBijective (aux_decl_522 k aux_sym_1508) ⟨hinj, hsurj⟩
  have hrank : finrank K (Ω[K⁄k]) = n := by simpa using e.finrank_eq
  have aux_sym_3753 : auxDef_12187 k aux_sym_1508 (exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1)) = 1 := by
    rw [auxDef_12187, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.compLinearMap_apply]
    have : (fun i => aux_decl_522 k aux_sym_1508 (e.symm (Pi.single i 1))) = (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      change e (e.symm (Pi.single i 1)) j = _
      rw [e.apply_symm_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, Ne.symm hij]
    rw [this]
    exact Matrix.det_one
  have hs : Function.Surjective (auxDef_12187 k aux_sym_1508) := fun y =>
    ⟨y • exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1), by
      rw [map_smul, aux_sym_3753, smul_eq_mul, mul_one]⟩
  refine ⟨?_, hs⟩
  rwa [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [exteriorPower.finrank_eq, hrank, Nat.choose_self, finrank_self]

theorem aux_lem_22658 : numberFieldDerivationMatrixDef_2 := by
  intro k K _ _ _ _ _ n m aux_sym_1508
  let φ := LinearEquiv.ofBijective (auxDef_12187 k aux_sym_1508) (bijective_of_derivation_lem aux_sym_1508)
  let ev : PluriFormInternal k K n m ≃ₗ[K] K :=
    (PiTensorProduct.congr fun _ => φ).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin m) K).toLinearEquiv
  refine ⟨ev.toLinearMap, ev.injective, fun z => ?_⟩
  simp only [ev, LinearEquiv.coe_coe, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    AlgEquiv.toLinearEquiv_apply, PiTensorProduct.constantBaseRingEquiv_tprod]
  exact Finset.prod_congr rfl fun e _ => matrix_det_eq_of_derivation_lem_5 aux_sym_1508 (z e)

end aux_sym_5167.V.aux_sym_956

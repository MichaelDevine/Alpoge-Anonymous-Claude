import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs2898MatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties

theorem PolynomialRingsNs938 : CoreArithmeticNs14 → MatrixLinearStruct176 := by
  intro o k E _ _ _ _ _ p τ δ hb
  have _i : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨L, _, _, _, _, j, top, ht⟩ := UniformBounds.CoreArithmeticNs3646.PolynomialRingsStruct354 hb.basis ℂ
  have polynomial_rings_eq_lem_3548 := UniformBounds.CoreArithmeticNs3646.polynomial_rings_prop_lem_1586 j hb.basis top ht
  obtain ⟨δ', hδ⟩ := (o.val_fld_4424 ℂ L).2.1 p _ polynomial_rings_eq_lem_3548
  refine ⟨L, inferInstance, inferInstance, j.toRingHom, δ',
    ⟨MatrixLinearNs2898.artin_galois_prop_of_abs_lem j hb.fg top, polynomial_rings_eq_lem_3548.isTranscendenceBasis_iff_isAlgebraic.2 (UniformBounds.CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem j hb.basis top), hδ⟩,
    fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c), fun a x => ?_, top,
    fun x hx => MatrixLinearNs2898.mvpoly_poly_abs_eq_lem j hb.fg hb.basis polynomial_rings_eq_lem_3548 top x hx, fun O hO => ?_⟩
  · let _i : Algebra E L := j.toRingHom.toAlgebra
    have _i : IsScalarTower k E L := .of_algebraMap_eq fun c => (j.commutes c).symm
    have h := ((o.val_fld_4424 k L).2.2 E).2 p τ δ hb.basis hb.dual ((δ' a).restrictScalars k) x
    have h' : δ' a (j x) = ∑ b, j (δ b x) * δ' a ((j ∘ τ) b) := h
    simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
    exact h'
  · obtain ⟨O', h1, h2, h3⟩ := MatrixLinearNs2898.matrix_linear_dvd_of_ideal_prime_lem j (UniformBounds.CoreArithmeticNs3646.inj_mem_lem_10 (F := ℂ) MatrixLinearNs2898.matrix_linear_mem_lem_2216 j hb.basis polynomial_rings_eq_lem_3548) O hO
    refine ⟨O', h1, SetLike.ext fun x => ⟨fun hx => ?_, h2 x⟩, h3⟩
    refine h3 1 (fun _ => 1) (fun _ => x) (linearIndependent_unique_iff.2 one_ne_zero) ?_ 0
    rw [Fin.sum_univ_one, one_smul]
    exact hx

end ProjectiveVarieties

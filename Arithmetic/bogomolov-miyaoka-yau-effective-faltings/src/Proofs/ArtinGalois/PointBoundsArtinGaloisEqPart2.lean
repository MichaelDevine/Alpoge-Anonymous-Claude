import Proofs.MatrixLinear.PointBoundsFinrankStruct68

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds

open Module IntermediateField ArtinGaloisNs2148
open scoped Classical

private theorem artin_galois_eq_zero_lem_122 {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    (D : Derivation ℤ Ω Ω) (h : ∀ c, D (algebraMap K Ω c) = 0) {x : Ω} (hx : IsAlgebraic K x) :
    D x = 0 := by
  let D' : Derivation K Ω Ω :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c y => by simp [Algebra.smul_def, h]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have e := D'.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_mul, mul_eq_zero] at e
  exact e.resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x))

theorem artin_galois_eq_lem_5042 : IsMatrixLinearEqPred468 := by
  intro matrix_linear_eq_lem_7804 g hg Ω F _ _ _ _ hG Ω' F' _ _ _ _ _ i j hj X'
  have := hG.polynomial_rings_mem_of_has_deriv_deriv_lem
  have := hG.alg
  obtain ⟨h_step_hyp_33160, h_step_hyp_46490, -⟩ := matrix_linear_eq_lem_7804.ext.1 Ω F Ω' F' i.toRingHom j hj
  have : MatrixLinearNs232 Ω' F' := h_step_hyp_33160
  have hgg : genus Ω' F' = g := by rw [h_step_hyp_46490, hG.finrank_mem_lem_8]
  have : FaithfulSMul ℂ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hc := hy.cardinalMk_eq_trdeg
  rw [hG.dim, Cardinal.mk_eq_nat_iff] at hc
  obtain ⟨e⟩ := hc
  letI : Fintype ι := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card ι = 3 * g - 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
  choose d core_arithmetic_exists_lem_828 hdy using fun l : ι =>
    ((matrix_linear_eq_lem_7804.derive ℂ Ω).1 ι y hy 0 (fun m => if m = l then 1 else 0)).exists
  letI : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have : CharZero Ω := charZero_of_injective_ringHom (algebraMap ℂ Ω).injective
  have : FaithfulSMul Ω Ω' := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨κ, z, hz⟩ := exists_isTranscendenceBasis' Ω Ω'
  choose d' h_step_hyp_26938 h_step_hyp_32126 using fun l : ι =>
    ((matrix_linear_eq_lem_7804.derive Ω Ω').1 κ z hz ((Algebra.linearMap Ω Ω').compDer (d l)) 0).exists
  have h_step_hyp_54998 : ∀ l c, d' l (i c) = i (d l c) := fun l c => h_step_hyp_26938 l c
  have h_step_hyp_9506 : ∀ l, PolynomialRingsChainNs4 (d' l) := by
    intro l w
    have h1 : algebraMap ℂ Ω' w = i (algebraMap ℂ Ω w) := (i.commutes w).symm
    rw [h1, h_step_hyp_54998 l, core_arithmetic_exists_lem_828 l w]
    simp
  have submodule_le_lem_172 : ∀ c : ι → Ω', Flat F' (∑ l, c l • d' l) → c = 0 := by
    intro c hc
    have h_cont_hyp_126 := matrix_linear_eq_lem_7804.core_arithmetic_exists_lem_1016 Ω' F' (by omega) _ (by
      intro w
      simp [fun l => h_step_hyp_9506 l w]) hc
    letI : Algebra (absDef_170 Ω F) Ω' := (i.toRingHom.comp (algebraMap (absDef_170 Ω F) Ω)).toAlgebra
    have : CharZero (absDef_170 Ω F) := charZero_of_injective_ringHom (algebraMap ℂ _).injective
    let ι₀ : Ω →ₐ[absDef_170 Ω F] Ω' := { i.toRingHom with commutes' := fun μ => rfl }
    have h_step_hyp_14332 : ∀ x : Ω, (∑ l, c l • d' l) (i x) = 0 := by
      intro x
      exact artin_galois_eq_zero_lem_122 (K := absDef_170 Ω F) _
        (fun μ => h_cont_hyp_126 _ (matrix_linear_eq_lem_7804.val_fld_2188 Ω F Ω' F' i j hj μ.1 μ.2 1).1)
        ((Algebra.IsAlgebraic.isAlgebraic x).algHom ι₀)
    funext m
    have h1 := h_step_hyp_14332 (y m)
    simp [h_step_hyp_54998, hdy] at h1
    simpa using h1
  intro q hq h
  choose a ha using fun l => ((matrix_linear_eq_lem_7804.pairing Ω' F' X').1 (d' l) 0).exists
  exact (matrix_linear_eq_lem_7804.square Ω' F' X' ι d' a (by omega) (by rw [hcard, hgg]; omega)
    (fun l => (ha l).1)).1 submodule_le_lem_172 q hq (fun l => h _ _ (ha l).1)

end Arithmetic2.CoreArithmeticNs3662.PointBounds

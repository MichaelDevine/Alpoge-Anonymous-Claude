import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule10

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs395

open Module IntermediateField AuxNs4657
open scoped Classical

private theorem eq_zero_of_derivation_alg_hom_lem_2 {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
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

theorem aux_lem_16330 : auxDef_3809 := by
  intro aux_sym_6199 g hg Ω F _ _ _ _ hG Ω' F' _ _ _ _ _ i j hj X'
  have := hG.aux_sym_5632
  have := hG.alg
  obtain ⟨h_step_29219, h_step_41060, -⟩ := aux_sym_6199.ext.1 Ω F Ω' F' i.toRingHom j hj
  have : AuxNs699 Ω' F' := h_step_29219
  have hgg : aux_sym_2928 Ω' F' = g := by rw [h_step_41060, hG.aux_sym_9579]
  have : FaithfulSMul ℂ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hc := hy.cardinalMk_eq_trdeg
  rw [hG.dim, Cardinal.mk_eq_nat_iff] at hc
  obtain ⟨e⟩ := hc
  letI : Fintype ι := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card ι = 3 * g - 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
  choose d aux_sym_6653 hdy using fun l : ι =>
    ((aux_sym_6199.derive ℂ Ω).1 ι y hy 0 (fun m => if m = l then 1 else 0)).exists
  letI : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have : CharZero Ω := charZero_of_injective_ringHom (algebraMap ℂ Ω).injective
  have : FaithfulSMul Ω Ω' := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨κ, z, hz⟩ := exists_isTranscendenceBasis' Ω Ω'
  choose d' h_step_23819 h_step_28331 using fun l : ι =>
    ((aux_sym_6199.derive Ω Ω').1 κ z hz ((Algebra.linearMap Ω Ω').compDer (d l)) 0).exists
  have h_step_48685 : ∀ l c, d' l (i c) = i (d l c) := fun l c => h_step_23819 l c
  have h_step_8352 : ∀ l, aux_sym_9993 (d' l) := by
    intro l w
    have h1 : algebraMap ℂ Ω' w = i (algebraMap ℂ Ω w) := (i.commutes w).symm
    rw [h1, h_step_48685 l, aux_sym_6653 l w]
    simp
  have aux_sym_6672 : ∀ c : ι → Ω', Flat F' (∑ l, c l • d' l) → c = 0 := by
    intro c hc
    have h_step_27897 := aux_sym_6199.aux_sym_8187 Ω' F' (by omega) _ (by
      intro w
      simp [fun l => h_step_8352 l w]) hc
    letI : Algebra (aux_sym_3255 Ω F) Ω' := (i.toRingHom.comp (algebraMap (aux_sym_3255 Ω F) Ω)).toAlgebra
    have : CharZero (aux_sym_3255 Ω F) := charZero_of_injective_ringHom (algebraMap ℂ _).injective
    let ι₀ : Ω →ₐ[aux_sym_3255 Ω F] Ω' := { i.toRingHom with commutes' := fun μ => rfl }
    have h_step_12634 : ∀ x : Ω, (∑ l, c l • d' l) (i x) = 0 := by
      intro x
      exact eq_zero_of_derivation_alg_hom_lem_2 (K := aux_sym_3255 Ω F) _
        (fun μ => h_step_27897 _ (aux_sym_6199.fld_971 Ω F Ω' F' i j hj μ.1 μ.2 1).1)
        ((Algebra.IsAlgebraic.isAlgebraic x).algHom ι₀)
    funext m
    have h1 := h_step_12634 (y m)
    simp [h_step_48685, hdy] at h1
    simpa using h1
  intro q hq h
  choose a ha using fun l => ((aux_sym_6199.pairing Ω' F' X').1 (d' l) 0).exists
  exact (aux_sym_6199.square Ω' F' X' ι d' a (by omega) (by rw [hcard, hgg]; omega)
    (fun l => (ha l).1)).1 aux_sym_6672 q hq (fun l => h _ _ (ha l).1)

end aux_sym_5167.AuxNs6291.AuxNs395

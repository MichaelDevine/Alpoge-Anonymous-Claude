import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly2
import Proofs.Kaehler.KaehlerLinearMapLocalizationEq

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open MvPolynomial

namespace AuxNs1477

theorem of_weierstrass_lem_3 {F : Type*} [Field F] (W : WeierstrassCurve.Projective F)
    (hΔ : W.Δ ≠ 0) {P : Fin 3 → F} (hP : P ≠ 0) (h : W.Equation P) : W.Nonsingular P := by
  by_cases hz : P 2 = 0
  · have hx : P 0 = 0 := by
      have h' := (WeierstrassCurve.Projective.equation_iff P).mp h
      simp only [hz, mul_zero, add_zero, zero_pow (two_ne_zero), pow_two] at h'
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination -h')
    have hy : P 1 ≠ 0 := fun hy ↦ hP (funext fun i ↦ by fin_cases i <;> simp [hx, hy, hz])
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz]
    refine ⟨h, Or.inr ?_⟩
    simpa [hx] using hy
  · rw [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz]
    exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp h)

theorem eq_of_weierstrass_mvpoly_lem {O : Type*} [CommRing O] (W : WeierstrassCurve.Projective O)
    (hΔ : IsUnit W.Δ) (k : Fin 3) (J : Ideal (MvPolynomial (Fin 3) O)) (hF : W.polynomial ∈ J)
    (hk : X k - 1 ∈ J) (hj : ∀ j, j ≠ k → pderiv j W.polynomial ∈ J) : J = ⊤ := by
  by_contra aux_sym_5952
  obtain ⟨m, hm, h_step_45809⟩ := Ideal.exists_le_maximal J aux_sym_5952
  letI := Ideal.Quotient.field m
  set g := Ideal.Quotient.mk m
  set π : O →+* MvPolynomial (Fin 3) O ⧸ m := g.comp C
  set y : Fin 3 → MvPolynomial (Fin 3) O ⧸ m := fun i ↦ g (X i)
  have hg : ∀ p : MvPolynomial (Fin 3) O, eval y (p.map π) = g p := by
    intro p
    rw [eval_map]
    induction p using MvPolynomial.induction_on with
    | C a => simp [π]
    | add p q hp hq => simp [eval₂_add, hp, hq]
    | mul_X p i hp => simp [eval₂_mul, hp, y]
  have h0 : ∀ p ∈ J, g p = 0 := fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (h_step_45809 hp)
  have hyk : y k = 1 := by
    have := h0 _ hk
    rwa [map_sub, map_one, sub_eq_zero] at this
  set W' := W.map π
  have h_step_49070 : W'.Δ ≠ 0 := by
    have e : W'.Δ = π W.Δ := WeierstrassCurve.map_Δ _ _
    rw [e]
    exact (hΔ.map π).ne_zero
  have hE : eval y W'.polynomial = 0 := by
    rw [WeierstrassCurve.Projective.map_polynomial, hg]
    exact h0 _ hF
  have hj' : ∀ j, j ≠ k → eval y (pderiv j W'.polynomial) = 0 := fun j hjk ↦ by
    rw [WeierstrassCurve.Projective.map_polynomial, pderiv_map, hg]
    exact h0 _ (hj j hjk)
  have h_step_3248 : eval y (pderiv k W'.polynomial) = 0 := by
    have hrel := W'.polynomial_relation y
    have hsum : ∑ i, y i * eval y (pderiv i W'.polynomial) = 0 := by
      rw [Fin.sum_univ_three]
      exact (hrel.symm.trans (by rw [hE, mul_zero]) : _)
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hj' j hjk, mul_zero]) (by simp), hyk,
      one_mul] at hsum
    exact hsum
  have aux_sym_5649 : ∀ j, eval y (pderiv j W'.polynomial) = 0 := fun j ↦ by
    by_cases hjk : j = k
    · exact hjk ▸ h_step_3248
    · exact hj' j hjk
  have hy0 : y ≠ 0 := fun h ↦ by
    have := congrFun h k
    rw [hyk] at this
    exact one_ne_zero this
  have hns := of_weierstrass_lem_3 W' h_step_49070 hy0 hE
  unfold WeierstrassCurve.Projective.Nonsingular at hns
  rcases hns.2 with h | h | h
  · exact h (aux_sym_5649 0)
  · exact h (aux_sym_5649 1)
  · exact h (aux_sym_5649 2)

theorem aux_sym_10421 {O : Type*} [CommRing O] (F : MvPolynomial (Fin 3) O)
    {j k : Fin 3} (hjk : j ≠ k) :
    pderiv j F ∈ AuxNs5190.derivationIdealDef O (Ideal.span {F, X k - 1}) := by
  set I : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {F, X k - 1}
  have hFI : F ∈ I := Ideal.subset_span (by simp)
  have h_step_37741 : X k - 1 ∈ I := Ideal.subset_span (by simp)
  set u : I.Cotangent := I.toCotangent ⟨F, hFI⟩
  set v : I.Cotangent := I.toCotangent ⟨X k - 1, h_step_37741⟩
  let δ : Derivation O (MvPolynomial (Fin 3) O) I.Cotangent :=
    (LinearMap.toSpanSingleton _ _ (u - pderiv k F • v)).compDer (pderiv j) +
      (LinearMap.toSpanSingleton _ _ (pderiv j F • v)).compDer (pderiv k)
  have hδ : ∀ p, δ p = pderiv j p • (u - pderiv k F • v) + pderiv k p • (pderiv j F • v) := by
    intro p
    simp [δ, Derivation.coe_comp, LinearMap.toSpanSingleton_apply]
  have h_step_44505 : δ F = pderiv j F • u := by
    rw [hδ, smul_sub, smul_smul, smul_smul, mul_comm (pderiv k F)]
    abel
  have h_step_2080 : δ (X k - 1) = pderiv j F • v := by
    rw [hδ]
    simp [pderiv_X, Pi.single_apply, hjk]
  refine ⟨δ, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
  have e : I.toCotangent ⟨a * F + b * (X k - 1), hf⟩ = a • u + b • v := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]))
  change δ (a * F + b * (X k - 1)) = _
  rw [e, map_add, Derivation.leibniz, Derivation.leibniz, h_step_44505, h_step_2080,
    Ideal.Cotangent.smul_eq_zero_of_mem hFI, Ideal.Cotangent.smul_eq_zero_of_mem h_step_37741]
  simp only [add_zero, smul_add, smul_smul, mul_comm a, mul_comm b]

end AuxNs1477

open AuxNs1477 in
theorem aux_lem_22522 : AuxNs1477 := by
  intro O B _ _ _ W k φ hΔ hφ aux_sym_5181
  let : Algebra (MvPolynomial (Fin 3) O) B := φ.toRingHom.toAlgebra
  have : IsScalarTower O (MvPolynomial (Fin 3) O) B :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have h_step_42838 : RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B) =
      Ideal.span {W.polynomial, X k - 1} := aux_sym_5181
  have hfp : Algebra.FinitePresentation O B :=
    Algebra.FinitePresentation.of_surjective (f := φ) hφ (by
      change (RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B)).FG
      rw [h_step_42838]
      exact Submodule.fg_span (Set.toFinite _))
  have h1 : (1 : MvPolynomial (Fin 3) O) ∈
      AuxNs5190.derivationIdealDef O (RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B)) := by
    rw [h_step_42838, eq_of_weierstrass_mvpoly_lem W hΔ k _
      (AuxNs5190.le_of_ideal_lem_77 (P := O) _ (Ideal.subset_span (by simp)))
      (AuxNs5190.le_of_ideal_lem_77 (P := O) _ (Ideal.subset_span (by simp)))
      (fun j hj ↦ aux_sym_10421 _ hj)]
    exact Submodule.mem_top
  exact ⟨AuxNs5190.of_ring_hom_alg_hom_lem_44 hφ h1, hfp⟩

end aux_sym_5167.aux_sym_6953.Dual

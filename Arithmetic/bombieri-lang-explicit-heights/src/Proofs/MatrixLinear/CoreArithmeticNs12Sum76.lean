import Proofs.AbelianHeights.CoreArithmeticNs12ZmodZmod22

namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12

open MvPolynomial Module

namespace MatrixLinearNs518

variable {F : Type} [Field F]

def sumDef_76 (g : Fin 3 → F) : (Fin 3 → F) →ₗ[F] F :=
  ∑ l, g l • LinearMap.proj l

theorem finrank_sum_ne_zero_lem (g v : Fin 3 → F) : sumDef_76 g v = ∑ l, g l * v l := by
  simp [sumDef_76, LinearMap.sum_apply]

theorem finrank_le_lem_278 {g : Fin 3 → F} (hg : g ≠ 0) : finrank F (LinearMap.ker (sumDef_76 g)) ≤ 2 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (sumDef_76 g)
  rw [Module.finrank_fin_fun] at hsum
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hg
  have coeff_ne_zero_of_val_lem : LinearMap.range (sumDef_76 g) ≠ ⊥ := by
    intro h
    have hmem : sumDef_76 g (Pi.single c 1) ∈ LinearMap.range (sumDef_76 g) := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, finrank_sum_ne_zero_lem] at hmem
    simp [Pi.single_apply] at hmem
    exact hc hmem
  have hpos : 0 < finrank F (LinearMap.range (sumDef_76 g)) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact coeff_ne_zero_of_val_lem (Submodule.finrank_eq_zero.mp h0)
  omega

theorem deriv_ne_zero_of_mvpoly_poly_lem_28 {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : IsDerivMvpolyPolyExistsPred Λ G) (hz : z ≠ 0) (h0 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have key : ∀ p : MvPolynomial (Fin 3) F,
      aeval (algebraMap F (AlgebraicClosure F) ∘ z) p = algebraMap F (AlgebraicClosure F) (eval z p) := by
    intro p
    rw [aeval_def, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  have hP : algebraMap F (AlgebraicClosure F) ∘ z ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congrFun h i
    simpa using this
  obtain ⟨c, hc, -⟩ := hG _ hP (by rw [key, h0, map_zero])
  intro h
  apply hc
  rw [key, congrFun h c, Pi.zero_apply, map_zero]

end MatrixLinearNs518

open MatrixLinearNs518 in
theorem matrix_linear_ne_zero_lem_846 : MatrixLinearNs518 := by
  intro N F _ Λ G z q y hhom hG h0 htan hli
  have hz : z ≠ 0 := by
    have := hli.ne_zero 0
    simpa using this
  set g : Fin 3 → F := fun i => eval z (pderiv i G) with hg
  have hgne : g ≠ 0 := deriv_ne_zero_of_mvpoly_poly_lem_28 hG hz h0
  have hmem : ∀ i, (Fin.cons z y : Fin (q + 1) → Fin 3 → F) i ∈ LinearMap.ker (sumDef_76 g) := by
    intro i
    rw [LinearMap.mem_ker, finrank_sum_ne_zero_lem]
    refine Fin.cases ?_ (fun j => ?_) i
    · have h_deriv_eq_hyp_12 := congrArg (eval z) hhom.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, map_nsmul, h0, smul_zero] at h_deriv_eq_hyp_12
      simpa [hg, mul_comm] using h_deriv_eq_hyp_12
    · have := htan j ()
      simpa [hg, mul_comm, coe_aeval_eq_eval] using this
  let v : Fin (q + 1) → LinearMap.ker (sumDef_76 g) := fun i => ⟨_, hmem i⟩
  have core_arithmetic_eq_lem_15176 : LinearIndependent F v := by
    apply LinearIndependent.of_comp (LinearMap.ker (sumDef_76 g)).subtype
    exact hli
  have hcard := core_arithmetic_eq_lem_15176.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have := finrank_le_lem_278 hgne
  omega

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12

import Proofs.MatrixLinear.PolynomialRingsNs1370MvpolyPolyLin
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial IntermediateField PolynomialRingsNs
open ArtinGaloisNs3042 (linear_recurrence_le_lem)
variable {κ : Type} [Field κ]

theorem artin_galois_eq_lem_5644 (artin_galois_eq_lem_3340 : ∀ {κ : Type} [Field κ] {f : ArtinGaloisNs82 κ 2} {Y : Set (MatrixLinearNs848 → κ)}, MatrixLinearNs278 f → LinearRecurrenceNs12 Y → FinrankStruct108 f Y → False) : IsArtinGaloisEqPred816 := fun matrix_linear_le_lem_170 mem h_step_hyp_42990 h_step_hyp_54180 h_step_hyp_32832 κ Ω _ _ _ _ _ _ f d2 P p φ e N Z₂ O kt Y nu matrix_linear_le_lem_2338 cl deriv_norm_integral_le_lem_2 tt fx => by
  have polynomial_rings_exists_of_coeff_lem_6 := fun h => artin_galois_eq_lem_3340 h deriv_norm_integral_le_lem_2 fx
  have mvpolyPolySumDef_62 := fun h => (h_step_hyp_32832 κ f d2 kt Y cl h deriv_norm_integral_le_lem_2 tt).resolve_right polynomial_rings_exists_of_coeff_lem_6
  have fj := (PolynomialRingsNs232.tot_deg_eq_lem_24 f.matrix_det_deriv_eq_lem_26 f.matrix_linear_ne_zero_lem_274).1
  by_cases h : MatrixLinearNs1334 f f.matrix_linear_eq_lem_128
  · exact mvpolyPolySumDef_62 ((matrix_linear_le_lem_170 κ f d2 h).resolve_right polynomial_rings_exists_of_coeff_lem_6)
  obtain ⟨E, hE, IsConvexMeasureEqPred148, coreArithmeticDef_1968⟩ : ∃ E, Prime E ∧ E ∣ f.matrix_linear_eq_lem_128 ∧ ¬ MatrixLinearNs1334 f E := by
    by_contra! c
    exact h ⟨fj, fun E a b => (c E a b).2 E a dvd_rfl⟩
  by_cases v : ∀ j, N j {a | aeval (p j a) E = 0}
  swap
  · obtain ⟨j, v⟩ := not_forall.1 v
    obtain ⟨b, hb⟩ := h_step_hyp_54180 κ Ω f d2 P p φ e N Z₂ E j nu hE IsConvexMeasureEqPred148 coreArithmeticDef_1968 v
    exact mvpolyPolySumDef_62 ((mem κ f d2 b E hb).resolve_left coreArithmeticDef_1968)
  have k : ∀ i j, N j {a | aeval (p j a) ((f.pow i).pull E) = 0} := fun i => by
    induction i with
    | zero => rwa [ArtinGaloisNs82.matrix_linear_eq_lem_4376, ArtinGaloisNs82.deriv_sum_eq_lem_24]
    | succ i ih =>
      refine fun j => nu.mono j _ _ (fun a ha => ?_) ((nu.pre j _).1 (ih (j + 1)))
      obtain ⟨c, hc⟩ := nu.app j a
      rw [add_comm i 1, mvpoly_poly_lin_indep_le_lem_2, f.matrix_linear_eq_lem_90] at ha
      exact (congrArg (aeval · _) hc).trans ((matrix_linear_eq_lem_5798 ((f.pow i).matrix_linear_eq_lem_4342 (fj.polynomial_rings_eq_lem_88 IsConvexMeasureEqPred148).2) c _).trans
        (mul_eq_zero_of_right _ ((f.matrix_linear_eq_lem_7390 _ _).symm.trans ha)))
  have k' : ∀ u j, N j {a | aeval (p j a) (∏ i ∈ Finset.range u, (f.pow i).pull E) = 0} := fun u j => by
    induction u with
    | zero => exact nu.mono j _ _ (fun a ha => absurd ((map_one _).symm.trans ha) one_ne_zero) (v j)
    | succ u ih =>
      rw [Finset.prod_range_succ]
      exact nu.mono j _ _ (fun a ha => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ha)) (nu.union j _ _ ih (k u j))
  exact (polynomial_rings_exists_of_coeff_lem_6 (h_step_hyp_42990 κ f d2 _ O E matrix_linear_le_lem_2338 hE (fj.polynomial_rings_eq_lem_88 IsConvexMeasureEqPred148) coreArithmeticDef_1968 fun A n u ⟨w, hw⟩ j => nu.mono j _ _ (fun a ha => eq_zero_of_pow_eq_zero
    (n := n) ((map_pow _ _ _).symm.trans ((congrArg _ hw).trans ((map_mul _ _ _).trans (mul_eq_zero_of_left ha _))))) (k' u j))).elim


end ArtinGaloisNs2890.PolynomialRingsNs1370

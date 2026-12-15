import Proofs.PolynomialRings.PolynomialRingsNs2128MvpolyPolySupp

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting PolynomialRingsNs2128

theorem linear_recurrence_eq_lem_190 : PolynomialRingsNs2128 := by
  intro hC hE
  exact {
    comp := fun {_ _ _ _ _ f} ⟨c, hc, core_arithmetic_eq_lem_15176⟩ hf => ⟨fun a => c (f a), hc.comp hf, fun a => core_arithmetic_eq_lem_15176 (f a)⟩
    var := fun {_ _ f} hf => ⟨fun a => [(false, [f a])], by fun_prop, fun a => by simp [SearchProcedure.val]⟩
    int := fun {_ _ f} hf => ⟨fun a => List.replicate (f a).toNat (false, []) ++ List.replicate (-f a).toNat (true, []),
      by fun_prop, fun a => by
        rw [matrix_linear_eq_lem_12576]
        obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg (f a) <;> simp [SearchProcedure.val, List.sum_replicate, h]⟩
    add := fun ⟨c, hc, h_exp_le_hyp_16⟩ ⟨d, hd, h_step_hyp_42908⟩ => ⟨fun a => c a ++ d a, by fun_prop, fun a => by
      rw [mvpoly_poly_eq_lem_628 hC, h_exp_le_hyp_16, h_step_hyp_42908]⟩
    sub := fun ⟨c, hc, h_exp_le_hyp_16⟩ ⟨d, hd, h_step_hyp_42908⟩ => ⟨fun a => SearchProcedure.core_arithmetic_prop_lem_12 (c a) (d a), by fun_prop, fun a => by
      rw [core_arithmetic_eq_lem_15990 hC, h_exp_le_hyp_16, h_step_hyp_42908]⟩
    mul := fun ⟨c, hc, h_exp_le_hyp_16⟩ ⟨d, hd, h_step_hyp_42908⟩ => ⟨fun a => SearchProcedure.mul (c a) (d a), by fun_prop, fun a => by
      rw [matrix_linear_prop_lem_644 hC, h_exp_le_hyp_16, h_step_hyp_42908]⟩
    ite := fun {_ _ _ _ b _} hb ⟨c, hc, h_exp_le_hyp_16⟩ ⟨d, hd, h_step_hyp_42908⟩ => ⟨fun a => if b a then c a else d a,
      LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_50 hb hc hd, fun a => by dsimp only; split_ifs <;> simp [h_exp_le_hyp_16, h_step_hyp_42908]⟩
    sum := fun {_ _ n _} hn ⟨c, hc, h_exp_le_hyp_16⟩ => ⟨fun a => (List.range (n a)).flatMap fun i => c (a, i), by fun_prop,
      fun a => by rw [matrix_linear_eq_lem_8476, sum_mem_lem_424]; simp only [h_exp_le_hyp_16]⟩
    prod := fun {_ _ n _} hn ⟨c, hc, h_exp_le_hyp_16⟩ => ⟨fun a => artinGaloisDef_976 (List.range (n a)) fun i => c (a, i), by fun_prop,
      fun a => by rw [mvpoly_poly_eq_lem_756 hC, prod_mem_lem_120]; simp only [h_exp_le_hyp_16]⟩
    subst := fun ⟨c, hc, h_exp_le_hyp_16⟩ ⟨d, hd, h_step_hyp_42908⟩ => ⟨fun a => matrixLinearDef_650 (c a) fun i => d (a, i), by fun_prop,
      fun a => by rw [mvpoly_poly_eq_lem_2192 hC]; simp only [h_step_hyp_42908]; rw [mvpoly_poly_eq_lem_1990 hC, h_exp_le_hyp_16]; rfl⟩
    det := fun {_ _ n _} hn ⟨c, hc, h_exp_le_hyp_16⟩ => ⟨fun a => matrixLinearDef_650 (mvpolyPolyMatrixDef_94 (n a))
      (fun k => c (a, (Nat.unpair k).1, (Nat.unpair k).2)), by fun_prop, fun a => by
        rw [mvpoly_poly_eq_lem_2192 hC]
        simp only [h_exp_le_hyp_16]
        rw [mvpoly_poly_eq_lem_1990 hC, mvpoly_poly_matrix_eq_lem_54 hC, generic, AlgHom.map_det]
        congr 1
        ext i j
        simp [Nat.unpair_pair]⟩
    isZero := fun ⟨c, hc, h_exp_le_hyp_16⟩ => ComputablePred.computable_iff.2 ⟨fun a => SearchProcedure.polynomialRingsDef_22 (c a),
      computable_eq_lem_1306.comp hc, funext fun a => propext (by rw [mvpoly_poly_iff_lem_180 hC, h_exp_le_hyp_16])⟩
    deriv := computable_eq_lem_1050
    size := by
      show Computable fun c : SearchProcedure => (c.map fun m => m.2.length + 1).sum
      fun_prop
    bounded := fun c v core_arithmetic_eq_lem_15176 => polynomial_rings_prop_of_mvpoly_poly_lem_792 c v core_arithmetic_eq_lem_15176
    enumerate := mvpoly_poly_exists_of_computable_lem hC hE }

end Arithmetic2.SearchHeights

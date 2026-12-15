import Proofs.ArtinGalois.GArtinGaloisAbs
import Proofs.ArtinGalois.ArtinGaloisNs1902MatrixLinearEq

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase ProjectiveVarieties.GeneralTypeCase MatrixLinearNs2160.MatrixLinearNs718.J

namespace ProjectiveVarieties.G

theorem artin_galois_eq_lem_4380 : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsIdealEqPred8 := by
  intro o matrix_linear_eq_lem_6526 N n d K _ _ I h
  refine ⟨h.1, h.2.1, fun R _ _ x artin_galois_prop_of_ideal_lem_22 => ?_⟩
  obtain ⟨r, ψ, ⟨z, D, m, tb, du, m0, polynomial_rings_eq_lem_3886, ge⟩, matrix_linear_le_lem_2338⟩ := h.2.2 R x artin_galois_prop_of_ideal_lem_22
  have fg := CoreArithmeticNs3086.artin_galois_prop_of_abs_lem artin_galois_prop_of_ideal_lem_22.2
  have f := AbelianHeightsNs94.polynomial_rings_iff_lem_218 fg tb du
  have matrix_linear_eventually_lem_124 : Over K (⊤ : ValuationSubring R) := fun _ => trivial
  have al : x ≠ 0 → ∀ a, a ∈ Local2 K x ⊤ := fun x0 a => by
    obtain ⟨B, e, matrixLinearDef_510, -, k⟩ := matrix_linear_eq_lem_6526 N K R x ⊤ x0 matrix_linear_eventually_lem_124
    rw [← e]
    exact ArtinGaloisNs1902.all artin_galois_prop_of_ideal_lem_22.2 B (fun a m => (matrixLinearDef_510 a m).2) (fun l convexMeasureDef_642 => (k l convexMeasureDef_642).1 fun _ => trivial) a
  obtain ⟨i, hi⟩ := ge ⊤ matrix_linear_eventually_lem_124
  have i0 : ψ i ≠ 0 := by
    have := hi z fun j => al (ArtinGaloisNs1902.matrix_linear_ne_zero_of_matrix_lem_2 artin_galois_prop_of_ideal_lem_22.2 (tb.1.transcendental j)) _
    rw [du, Matrix.det_one, map_one, one_pow] at this
    exact (Valuation.pos_iff _).1 (zero_lt_one.trans_le this)
  obtain ⟨B, e, -, -, k⟩ := matrix_linear_eq_lem_6526 r K R ψ ⊤ (Function.ne_iff.2 ⟨i, i0⟩) matrix_linear_eventually_lem_124
  have x0 : x ≠ 0 := AbelianHeightsNs94.matrix_linear_ne_zero_of_matrix_lem_2 (K := K) (O := ⊤) (a := 1) (by rw [matrix_linear_le_lem_2338 ⊤ matrix_linear_eventually_lem_124, ← e]; exact B.one_mem)
  obtain ⟨z', h_step_hyp_63204, hz⟩ := ArtinGaloisNs1902.matrix_linear_eq_of_mvpoly_poly_lem tb (s := Set.range fun j => ψ j / ψ i) fun a => by
    have m := al x0 a
    rw [matrix_linear_le_lem_2338 ⊤ matrix_linear_eventually_lem_124, ← e] at m
    exact (k i i0).2 (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).toSubalgebra
      (fun a m => ⟨trivial, fun _ => (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).inv_mem m⟩)
      (fun j => IntermediateField.subset_adjoin K _ ⟨j, rfl⟩) m
  obtain ⟨⟨D', f', -⟩, q⟩ := o.matrixLinearDef_1116 K R fg (Fin n) z' h_step_hyp_63204
  obtain ⟨ideal_zmod_eventually_lem, e'⟩ := q z D f
  have h_le_hyp_4760 : ∀ j, GT.Regular2 D' m (ψ j / IsDerivExistsPred14 D z' ^ m) := fun j O a b => by
    obtain ⟨c, u, s⟩ := polynomial_rings_eq_lem_3886 j O a b
    exact ⟨c, u, ArtinGaloisNs1902.polynomial_rings_prop_of_matrix_det_lem_6 ideal_zmod_eventually_lem (s.trans (congrArg (fun t => (c : R) * t ^ m) (e' D' f' fun j => u j)))⟩
  refine ⟨fg, n, z', D', m, ψ i / IsDerivExistsPred14 D z' ^ m, h_step_hyp_63204, Matrix.ext fun a b => (f'.dual a b).trans Matrix.one_apply.symm, m0,
    div_ne_zero i0 (pow_ne_zero _ ideal_zmod_eventually_lem), h_le_hyp_4760 i, fun a => ?_⟩
  obtain ⟨j, s⟩ := hz a
  have s' : ψ i / IsDerivExistsPred14 D z' ^ m * z' a = ψ j / IsDerivExistsPred14 D z' ^ m := by
    rw [← show ψ j / ψ i = z' a from s, div_mul_eq_mul_div, mul_div_cancel₀ _ i0]
  rw [s']
  exact h_le_hyp_4760 j

end ProjectiveVarieties.G

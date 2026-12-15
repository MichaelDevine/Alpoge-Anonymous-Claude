import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.MatrixLinear.ProjectiveVarietiesMatrixLinearEqPart8
import Proofs.PolynomialRings.PolynomialRingsNs2008MatrixLinearExists
import Proofs.MatrixLinear.PolynomialRingsNs2220AbsEq1044

set_option autoImplicit false
open MvPolynomial IsLocalRing

theorem ProjectiveVarieties.D.polynomial_rings_eq_lem_4834 : ProjectiveVarieties.D.CoreArithmeticStruct316 → ProjectiveVarieties.D.IsPrimeExistsPred → ProjectiveVarieties.D.IsPolynomialRingsPropPred2 → ProjectiveVarieties.D.IsIdealMemPred20 → ProjectiveVarieties.D.IsArtinGaloisExistsPred102 := by
  intro o matrix_linear_le_lem_368 pr linear_recurrence_eq_zero_of_submodule_matrix_lem_4 N n d a b K _ _ O I m s q G hG rk coreArithmeticDef_1832
  have artin_galois_le_lem_2234 := o.sat
  by_cases nN : n + 1 ≤ N
  swap
  · refine ⟨0, 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 h => (nN ?_).elim⟩
    obtain ⟨w, i, -⟩ := s.smooth k φ x x0 h
    simpa using i.fintype_card_le_finrank
  obtain ⟨-, p0, mvpolyPolyIdealDef_20, E, c⟩ := matrix_linear_le_lem_368 N n d a b K O I m s
  refine PolynomialRingsNs2220.matrix_linear_prop_of_matrix_lem p0 (fun f h => (artin_galois_le_lem_2234 N _ _).1 (Ideal.mem_map_of_mem _ h)) (fun c l => ?_) c artin_galois_le_lem_2234 o.gen o.cramer o.val_fld_4662 o.closure m
    (W.PolynomialRingsNs2008.prod_eq_lem_460 artin_galois_le_lem_2234 m) mvpolyPolyIdealDef_20 G hG nN coreArithmeticDef_1832 rk (fun k _ φ => ?_) (fun k _ φ e γ ι κ μ l l' S S' => by rw [MatrixLinearNs1954.matrix_linear_eq_lem_116 o.cramer]; rfl)
    fun k _ φ x x0 => ?_
  · rw [mvpolyPolyDef_276, Ideal.mem_comap, map_C, (residue_eq_zero_iff c).2 ((O.valuation_lt_one_iff c).2 l), C_0]
    exact zero_mem _
  · have mvpoly_poly_eq_lem_1986 := fun J => ((artin_galois_le_lem_2234 N O J).2.2.2.2.2.2 k φ).2.1
    obtain ⟨e, -, r, -⟩ := (o.gen N O _ G).2.2.2 k φ
    refine (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 N n k _ ((I.comap (map O.subtype)).map (map φ)) (complexAnalyticDef_134 φ G) ⟨fun F _ ψ => ?_, fun F _ ψ x x0 h => ?_⟩
      (fun j => Ideal.mem_map_of_mem _ (coreArithmeticDef_1832.le ((artin_galois_le_lem_2234 N O _).1 (Ideal.subset_span ⟨j, rfl⟩)))) ((r _).1 rk) fun F _ ψ x h => ?_).1
    · rw [Ideal.map_map, show (map ψ).comp (map φ) = map (ψ.comp φ) from RingHom.ext (map_map φ ψ)]
      exact s.integral F _
    · have h := (mvpoly_poly_eq_lem_1986 _ F ψ x).1.1 ⟨x0, h⟩
      rw [(mvpoly_poly_eq_lem_1986 _ F ψ x).2 h]
      exact s.smooth F _ x x0 h.2
    · rw [e] at h
      exact (mvpoly_poly_eq_lem_1986 _ F ψ x).1.2 (coreArithmeticDef_1832 ▸ ((artin_galois_le_lem_2234 N O _).2.2.2.1 F _ x).1.2 ((mvpoly_poly_eq_lem_1986 _ F ψ x).1.1 h))
  · obtain ⟨k', _, φ', x', x1, h⟩ := pr N O k φ x x0
    refine ⟨k', _, φ'.comp (residue O), x', x1, fun z => ⟨x1, fun f hf => (eval₂_map _ _ _ _).symm.trans ?_⟩, h⟩
    exact (((artin_galois_le_lem_2234 N _ _).2.2.2.1 k' φ' x').1.2 ((((artin_galois_le_lem_2234 N O _).2.2.2.2.2.2 _ (residue O)).2.1 k' φ' x').1.2 z)).2 _ hf

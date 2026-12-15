import Proofs.PolynomialRings.PolynomialRingsNs818Matrix8
import Proofs.MatrixLinear.ArtinGaloisNs1114PolynomialRingsMvpoly
import Proofs.MatrixLinear.ValProdEq308
set_option autoImplicit false
open MatrixLinearNs2160.Val

theorem UniformBounds.MatrixLinearNs176.artin_galois_mem_lem_1100 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) : UniformBounds.IsMatrixLinearEqPred1546 :=
  UniformBounds.MatrixLinearNs176.PolynomialRingsNs818.polynomial_rings_prop_of_mvpoly_poly_lem_362 matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_iff_lem_404 val_exists_lem_172 fun k L _ _ _ _ _ n m D y g tb du m0 h U o ne => by
    obtain ⟨γ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq g m0
    have v : ∀ O : ValuationSubring L, ArtinGaloisNs3042.valDef_34 O (fun _ : Fin 1 => 1) = 1 := fun O => (Finset.sup_const Finset.univ_nonempty _).trans (map_one _)
    obtain ⟨ζ, hz, l⟩ := MatrixLinearNs2160.ArtinGaloisNs1114.polynomial_rings_prop_of_mvpoly_poly_lem_814 k L n D y ⟨tb, du⟩ γ m 1 (fun _ => 1) m0 (fun O u a => ((map_pow _ _ _).symm.trans_lt (h O u a.2.1 a.2.2.1 a.2.2.2)).trans_eq
      ((mul_one _).symm.trans (congrArg₂ (fun a b => O.valuation a ^ m * b) (prod_eq_lem_308 D u).symm (v O).symm))) U o ne
    have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
    refine ⟨ζ, (prod_eq_lem_22 ⟨tb, du⟩ hz).trans_ne (inv_ne_zero p), ?_⟩
    rw [v, map_mul, mul_pow] at l
    rwa [prod_eq_lem_22 ⟨tb, du⟩ hz, map_pow, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (matrix_linear_iff_lem_1166 p) m)]

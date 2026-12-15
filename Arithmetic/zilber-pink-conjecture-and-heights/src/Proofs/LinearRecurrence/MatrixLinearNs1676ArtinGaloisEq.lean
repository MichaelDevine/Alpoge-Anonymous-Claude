import Proofs.MatrixLinear.MatrixLinearNs1676CombinatoricsGraph26
import Proofs.MatrixLinear.CoreArithmeticNs3740Matrix582
import Proofs.LinearRecurrence.LinearRecurrenceNs18PolynomialRingsNs1260
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix LinearRecurrenceNs18

theorem artin_galois_eq_lem_7742 (IsMatrixSumEqPred2 : CoreArithmeticNs3740.IsMvpolyPolyAbsExistsPred12) : IsArtinGaloisEqPred1722 := fun m => by
  choose c hc using matrix_det_irred_exists_lem_2 IsMatrixSumEqPred2 m
  refine ⟨(Finset.range (m + 1)).sup c, fun ψ a X u h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 ⟨Q₀, q0, witt_subspace_eq_lem_336⟩ => ?_⟩
  obtain ⟨g, artinGaloisDef_1108, U, Z, z, k⟩ := hc (matrix_linear_le_lem_12 a) _ (Finset.le_sup (Finset.mem_range_succ_iff.2 ((Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a)
    a.charpoly_monic.ne_zero).trans_eq ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))))) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 ⟨Q₀, matrix_linear_iff_lem_540.1 q0, witt_subspace_eq_lem_336.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ MatrixLinearNs2372.absDef_314 g, MatrixLinearNs2372.artinGaloisDef_132 τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := mvpoly_poly_ne_zero_of_finrank_compact_lem (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (matrix_linear_iff_lem_540.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, artinGaloisDef_1108, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 matrix_linear_eq_lem_10522 val_fld_5902 => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := k Q j e B (matrix_linear_iff_lem_540.1 p1) p2 ((eq_neg_of_add_eq_zero_left core_arithmetic_ne_zero_lem_70).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := matrix_linear_le_lem_512 i; ⟨a, b, c, d, f, g, h⟩) core_arithmetic_iff_lem_736 matrix_linear_eq_lem_10522 val_fld_5902
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact polynomial_rings_le_lem_1128, by exact_mod_cast polynomial_rings_le_lem_1056⟩
end PureShimura.MatrixLinearNs1676

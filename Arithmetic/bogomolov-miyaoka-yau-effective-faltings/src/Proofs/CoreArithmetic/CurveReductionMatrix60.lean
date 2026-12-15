module
public import Proofs.CombinatoricsGraph.CurveReductionSumMem1760
public import Proofs.CombinatoricsGraph.CurveReductionDivisionCoeffNatDeg
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23
import all Proofs.MatrixLinear.CurveReductionCoeffSum22

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial
open scoped Polynomial.Bivariate
open Matrix

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {E : F[X][Y]}
  (hE : ArtinGaloisNs1122 x y E) (h_step_hyp_53932 : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size E ≤ G^[i] b)
include hG hE h_step_hyp_53932

theorem ArtinGaloisNs1122.matrix_prop_lem_60 {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, CombinatoricsGraphNs782 F J x y (G^[i] b) (u a)) :
    ∃ (N : ℕ) (M : Matrix (Fin N × Fin N) ι F), (∀ k l, (coreArithmeticDef_1356 F J).size (M k l) ≤ G^[i + 14] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ M *ᵥ c = 0 := by
  classical
  obtain ⟨P, Q, hP, -, h_ne_zero_hyp_604, hPQ⟩ := CombinatoricsGraphNs782.card_exists_of_log_height_lem hG hι hu
  let R : ι → F[X][Y] := fun a => P a %ₘ E
  have hRs : ∀ a, (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size (R a) ≤ G^[i + 10] b := fun a =>
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_2078 hG (hP a) (hG.up h_step_hyp_53932 (by omega))
  obtain ⟨B, hB⟩ := polynomial_rings_exists_lem_66 R
  refine ⟨B, Matrix.of fun p a => ((R a).coeff p.1).coeff p.2, fun p a => ?_, fun c => ?_⟩
  · exact hG.up ((coreArithmeticDef_1356 F J).coeff_abs_le_of_finrank_lem hG ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG (hRs a) p.1) p.2) (by omega)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ a, u a * aevalAeval x y Q = aevalAeval x y (R a) := fun a => by
    rw [hPQ a]
    conv_lhs => rw [← modByMonic_add_div (P a) E]
    rw [map_add, map_mul, hE.aeval_eq_zero, zero_mul, add_zero]
  set S := ∑ a, c a • R a with h_step_hyp_43226
  have hS : (∑ a, c a • u a) * aevalAeval x y Q = aevalAeval x y S := by
    simp only [S, Finset.sum_mul, smul_mul_assoc, matrix_linear_eq_of_mvpoly_poly_lem_12, map_sum, map_smul]
  have IsPolyCoeffNatDegLePred6 : S.degree < E.natDegree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun a _ => ?_)
    refine (degree_smul_le _ _).trans_lt ?_
    rw [← degree_eq_natDegree hE.monic.ne_zero]
    exact degree_modByMonic_lt _ hE.monic
  have h1 : ∑ a, c a • u a = 0 ↔ S = 0 := by
    constructor
    · intro h0
      exact hE.artin_galois_eq_zero_of_deg_nat_deg_lem_2 IsPolyCoeffNatDegLePred6 (by rw [← hS, h0, zero_mul])
    · intro h0
      have h2 : (∑ a, c a • u a) * aevalAeval x y Q = 0 := by rw [hS, h0, map_zero]
      exact (mul_eq_zero.1 h2).resolve_right h_ne_zero_hyp_604
  have hc : ∀ j k, (S.coeff j).coeff k = ∑ a, ((R a).coeff j).coeff k * c a := fun j k => by
    simp [S, finsetSum_coeff, mul_comm]
  rw [h1]
  constructor
  · intro h0
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← hc, h0]
    simp
  · intro h0
    ext j k
    rw [hc]
    simp only [coeff_zero]
    by_cases hjk : j < B ∧ k < B
    · simpa [Matrix.mulVec, dotProduct] using congrFun h0 (⟨j, hjk.1⟩, ⟨k, hjk.2⟩)
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [show ((R a).coeff j).coeff k = 0 from by_contra fun coeff_ne_zero_of_val_lem => hjk (hB _ _ _ coeff_ne_zero_of_val_lem)]
      simp

end Arithmetic2.CurveReduction

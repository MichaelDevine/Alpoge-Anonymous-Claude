module
public import Proofs.NumberField.NumberFieldPolyFinsetMem
public import Proofs.Polynomial.PolyFinsetCoeff5
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24
import all Proofs.NumberField.NumberFieldDerivationPoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial
open scoped Polynomial.Bivariate
open Matrix

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {E : F[X][Y]}
  (hE : AuxNs2547 x y E) (h_step_47734 : (auxDef_6454 F J).aux_sym_3472.size E ≤ G^[i] b)
include hG hE h_step_47734

theorem AuxNs2547.matrix_lem_108 {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, AuxNs4991 F J x y (G^[i] b) (u a)) :
    ∃ (N : ℕ) (M : Matrix (Fin N × Fin N) ι F), (∀ k l, (auxDef_6454 F J).size (M k l) ≤ G^[i + 14] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ M *ᵥ c = 0 := by
  classical
  obtain ⟨P, Q, hP, -, h_step_17208, hPQ⟩ := AuxNs4991.aux_lem_13370 hG hι hu
  let R : ι → F[X][Y] := fun a => P a %ₘ E
  have hRs : ∀ a, (auxDef_6454 F J).aux_sym_3472.size (R a) ≤ G^[i + 10] b := fun a =>
    (auxDef_6454 F J).aux_decl_80.aux_le_lem_7101 hG (hP a) (hG.up h_step_47734 (by omega))
  obtain ⟨B, hB⟩ := aux_lem_2581 R
  refine ⟨B, Matrix.of fun p a => ((R a).coeff p.1).coeff p.2, fun p a => ?_, fun c => ?_⟩
  · exact hG.up ((auxDef_6454 F J).aux_le_lem_10105 hG ((auxDef_6454 F J).aux_decl_80.aux_le_lem_10105 hG (hRs a) p.1) p.2) (by omega)
  have aux_sym_398 : ∀ a, u a * aevalAeval x y Q = aevalAeval x y (R a) := fun a => by
    rw [hPQ a]
    conv_lhs => rw [← modByMonic_add_div (P a) E]
    rw [map_add, map_mul, hE.aeval_eq_zero, zero_mul, add_zero]
  set S := ∑ a, c a • R a with h_step_38171
  have hS : (∑ a, c a • u a) * aevalAeval x y Q = aevalAeval x y S := by
    simp only [S, Finset.sum_mul, smul_mul_assoc, aux_sym_398, map_sum, map_smul]
  have aux_sym_8921 : S.degree < E.natDegree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun a _ => ?_)
    refine (degree_smul_le _ _).trans_lt ?_
    rw [← degree_eq_natDegree hE.monic.ne_zero]
    exact degree_modByMonic_lt _ hE.monic
  have h1 : ∑ a, c a • u a = 0 ↔ S = 0 := by
    constructor
    · intro h0
      exact hE.eq_zero_of_poly_lem_7 aux_sym_8921 (by rw [← hS, h0, zero_mul])
    · intro h0
      have h2 : (∑ a, c a • u a) * aevalAeval x y Q = 0 := by rw [hS, h0, map_zero]
      exact (mul_eq_zero.1 h2).resolve_right h_step_17208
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
      rw [show ((R a).coeff j).coeff k = 0 from by_contra fun aux_sym_8036 => hjk (hB _ _ _ aux_sym_8036)]
      simp

end aux_sym_5167.aux_sym_3096

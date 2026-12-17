module
public import Proofs.Ideal.IdealRingHomEnnreal
public import Proofs.Ideal.IdealRingHomFinsetLe
public import Proofs.Matrix.MatrixDetIdealLe4
public import Proofs.Ideal.IdealRingHomEventuallyLe

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem le_of_nnreal_lem_83 (c : AuxStruct209 M) (k : ℕ) (a₀ : ℝ≥0) : (Z.aux_decl_713 c k a₀).aux_sym_92 ≤ c.aux_sym_92 / ((k : ℝ) * a₀) := by
  rw [Z.eq_of_nnreal_lem_65]
  exact div_le_div_of_nonneg_right (Z.aux_le_lem_3549 c) (by positivity)

theorem le_of_matrix_det_lem_44 (c : AuxStruct209 M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x) {y : M.F} {n : ℕ} (hy : AuxNs2652 y n) {w : R.F}
    (hw : dist w (Z.auxDef_6224 y) ≤ 3) {q : ℕ} (hq : 2 * n ≤ q) {Or : ℝ} (hOr : Z.aux_sym_83 c x q ≤ Or) :
    (c.matrixDef_241 (toF g) y n - Or - 6 * aux_sym_2804 (Z.auxDef_9229 c)) / ((k : ℝ) * a₀) ≤ AuxNs4528.aux_sym_281 x w (Z.aux_decl_713 c k a₀) := by
  have h1 := Z.le_of_matrix_det_lem_48 c hg hgx hy hq
  have h2 := AuxNs4528.dist_le_lem_345 (ξ := Z.auxDef_9229 c) (s := x) (z := Z.auxDef_6224 y) (z' := w)
  have h3 : dist (Z.auxDef_6224 y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := aux_sym_10020.aux_sym_6881 (Z.auxDef_9229 c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.eq_of_nnreal_lem_409]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem le_of_matrix_det_lem_19 (c : AuxStruct209 M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x) {y : M.F} {n : ℕ} (hy : AuxNs2652 y n) {w : R.F}
    (hw : dist w (Z.auxDef_6224 y) ≤ 3) :
    (c.matrixDef_241 (toF g) y n - c.aux_sym_92 - 6 * aux_sym_2804 (Z.auxDef_9229 c)) / ((k : ℝ) * a₀) ≤
      AuxNs4528.aux_sym_281 x w (Z.aux_decl_713 c k a₀) - (Z.aux_decl_713 c k a₀).aux_sym_92 := by
  have hb := Z.sum_le_of_finset_lem_65 c {x} (2 * n)
  rw [Finset.sum_singleton] at hb
  have h1 := Z.le_of_matrix_det_lem_48 c hg hgx hy (le_refl (2 * n))
  have h2 := AuxNs4528.dist_le_lem_345 (ξ := Z.auxDef_9229 c) (s := x) (z := Z.auxDef_6224 y) (z' := w)
  have h3 : dist (Z.auxDef_6224 y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := aux_sym_10020.aux_sym_6881 (Z.auxDef_9229 c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.eq_of_nnreal_lem_409, Z.eq_of_nnreal_lem_65, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem sum_le_of_nnreal_lem_19 {m : ℕ} (D : aux_sym_10033.AuxStruct29 M m) (k : ℕ) (a₀ : ℝ≥0) (y : M.F) :
    (∑ v, aux_sym_6129 (D.z v) y) / ((k : ℝ) * a₀) ≤ aux_sym_6129 (Z.aux_decl_713 D.aux_sym_228 k a₀) (AuxNs4528.aux_sym_2745 (primeDef_6 P) (Z.auxDef_6224 y)) := by
  have h := Z.sum_le_lem_15 D y
  rw [aux_decl_713, aux_sym_10020.aux_sym_1725, div_eq_inv_mul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end aux_sym_5890

end aux_sym_9833.Field

module
public import Proofs.Galois.GaloisNumberFieldPolyEq2
public import Proofs.MvPolynomial.MvpolyPolyMatrix161
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Matrix.MatrixDetFinsetIff

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961.MeasureGaloisNs108

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020

theorem coeff_sum_eq_of_poly_lem_4 {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem eq_of_poly_lem_241 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    aux_sym_10033.polyMatrixCoeffDef_3 Q n n * aux_sym_10033.polyMatrixCoeffDef_3 R n n = aux_sym_10033.polyMatrixCoeffDef_3 (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, aux_sym_10033.polyMatrixCoeffDef_3]
  rw [coeff_sum_eq_of_poly_lem_4 Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem poly_eq_of_coeff_lem_5 {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], aux_sym_10033.polyMatrixCoeffDef_3 Q n n * aux_sym_10033.polyMatrixCoeffDef_3 R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [eq_of_poly_lem_241]
  have aux_sym_9943 : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [aux_sym_10033.polyMatrixCoeffDef_3, Matrix.one_apply]
  rw [aux_sym_9943, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

section Blocks

variable {L : Type} [Field L] {k m : ℕ}

def aux_sym_7739 (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem aux_sym_7797 (f g : Fin k → Matrix (Fin m) (Fin m) L) : aux_sym_7739 f * aux_sym_7739 g = aux_sym_7739 fun v => f v * g v := by
  ext p p'
  simp only [aux_sym_7739, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem aux_lem_2259 : aux_sym_7739 (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [aux_sym_7739, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end Blocks

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem alg_hom_lem_139 (E : h.AuxNs4061 k) (b : ℕ) :
    (GaloisNumberFieldNs121.matrixDef_127 E b).map (algebraMap (𝓞 L) L) =
      aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 ((GaloisNumberFieldNs121.aux_sym_9275 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [GaloisNumberFieldNs121.matrixDef_127, aux_sym_7739, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [aux_sym_10033.polyMatrixCoeffDef_3, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem matrix_alg_hom_lem_2 (E : h.AuxNs4061 k) (b : ℕ) :
    (toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) *
      (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) =
      aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 ((GaloisNumberFieldNs121.aux_sym_9275 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, GaloisNumberFieldNs121.aux_eq_lem_13850, alg_hom_lem_139]

theorem le_of_poly_lem_39 (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    AuxStruct26.Sub.map (aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 (q v) (2 * b) (2 * b)) (aux_decl_228 h z b) ≤ aux_decl_228 h z b := by
  rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem]
  unfold aux_decl_228 at hx ⊢
  rw [aux_sym_10033.aux_iff_lem_857] at hx ⊢
  intro p
  rw [aux_sym_9294]
  have e : (fun _ : Unit => ∑ p', (aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact AuxStruct26.Sub.aux_iff_lem_16.mp hle (hx p')
  · have h0 : (aux_sym_7739 fun v => aux_sym_10033.polyMatrixCoeffDef_3 (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [aux_sym_7739, Matrix.of_apply, aux_sym_10033.polyMatrixCoeffDef_3]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

theorem matrix_le_lem_17 (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (b : ℕ) :
    AuxStruct26.Sub.map ((toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) *
      (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L)) (aux_decl_228 h z b) ≤ aux_decl_228 h z b := by
  rw [matrix_alg_hom_lem_2]
  exact le_of_poly_lem_39 z b _

theorem matrix_det_ne_zero_lem (E : h.AuxNs4061 k) (b : ℕ) :
    ((toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) *
      (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L)).det ≠ 0 := by
  choose R hR using fun v => poly_eq_of_coeff_lem_5 ((GaloisNumberFieldNs121.aux_sym_9275 E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (GaloisNumberFieldNs121.coeff_ne_zero_lem_6 E b v))
    (2 * b)
  have h1 : (toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) *
      (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) *
        aux_sym_7739 (fun v => aux_sym_10033.polyMatrixCoeffDef_3 (R v) (2 * b) (2 * b)) = 1 := by
    rw [matrix_alg_hom_lem_2, aux_sym_7797]
    simp only [hR]
    exact aux_lem_2259
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem eq_of_matrix_det_lem_79 {ι : Type} [Fintype ι] [DecidableEq ι] {t : Matrix ι ι L} (ht : t.det ≠ 0)
    {X : h.W.M.Sub ι} (hX : AuxStruct26.Sub.map t X ≤ X) : AuxStruct26.Sub.map t X = X := by
  refine aux_sym_10033.AuxNs777.aux_eq_lem_4652 hX ?_
  rw [aux_sym_10033.AuxNs777.eq_of_matrix_lem_640 (aux_sym_10033.AuxNs777.eq_of_matrix_det_lem_51 ht)]

theorem alg_hom_coeff_ne_zero_lem (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) :
    algebraMap (𝓞 L) L ((aux_sym_3665 E).coeff 0) ≠ 0 := by
  have hc : (aux_sym_3665 E).coeff 0 = ∏ v, E.aux_sym_9587 v 0 1 := by
    simp [aux_sym_3665, aux_sym_3447, aux_sym_10033.polyMatrixDef_9, coeff_zero_prod]
  rw [hc, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have aux_sym_6589 := h₀.2 v
  simp only [aux_sym_10033.AuxStruct29.aux_sym_378, mul_zero, mul_one, zero_add] at aux_sym_6589
  rw [E.cast v] at aux_sym_6589
  simpa only [toF, Matrix.map_apply] using aux_sym_6589

end aux_sym_10207.AuxNs214.aux_sym_7961.MeasureGaloisNs108

module
public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Polynomial.PolyMatrixDetIff10
public import Proofs.Polynomial.PolyMatrixDetSurjective2
public import Proofs.Polynomial.PolyMatrixFinset9
public import Proofs.Measure.MeasurePolyMatrixEq22

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020

namespace MeasureGaloisNs152

open aux_sym_10033
open scoped Matrix

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem coeff_sum_of_poly_lem_6 (l l' f : K[X]) {d e j : ℕ} (hf : f.natDegree ≤ d) (hj : j < e) :
    ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      (∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i))) *
        (l ^ j * l' ^ (e - 1 - j)) := by
  have e1 : ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      ∑ m ∈ Finset.range (e + d), C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m)) :=
    Fin.sum_univ_eq_sum_range (fun m => C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m))) (e + d)
  have e2 : ∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i)) =
      ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i)) :=
    Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i))) (d + 1)
  rw [e1, e2, Finset.sum_mul, ← Finset.sum_range_add_sum_Ico _ (show j ≤ e + d by omega),
    Finset.sum_eq_zero (s := Finset.range j), zero_add, Finset.sum_Ico_eq_sum_range]
  · beta_reduce
    refine (Finset.sum_subset (Finset.range_mono (show d + 1 ≤ e + d - j by omega)) ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => ?_)
    · intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul]
    · rw [Finset.mem_range] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        show e + d - 1 - (j + i) = (d + 1 - 1 - i) + (e - 1 - j) by omega]
      ring
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [coeff_mul_X_pow', if_neg (by omega), C_0, zero_mul]

theorem of_poly_matrix_lem_3 (g : Matrix (Fin 2) (Fin 2) K) {q : K[X]} {d : ℕ} (hq : q.natDegree ≤ d) (e : ℕ) :
    matrixDef_277 g (e + d) * polyMatrixCoeffDef_3 q e (e + d) =
      polyMatrixCoeffDef_3 (∑ i : Fin (d + 1), C (q.coeff i) * (polyMatrixDef_9 g 0 ^ (i : ℕ) * polyMatrixDef_9 g 1 ^ (d + 1 - 1 - i)))
        e (e + d) * matrixDef_277 g e := by
  have hcols : matrixDef_277 g e =
      AuxNs777.aux_sym_3327 (fun j : Fin e => polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j)) e := by
    have h1 := AuxNs777.aux_lem_10940 g e e
    rwa [AuxNs777.aux_eq_lem_1625, AuxNs777.aux_sym_7607, Matrix.one_mul] at h1
  rw [hcols, AuxNs777.eq_of_poly_lem_270 _ (fun j => AuxNs777.poly_lt_of_matrix_lem g j)]
  ext r j
  have hcol : (matrixDef_277 g (e + d) * polyMatrixCoeffDef_3 q e (e + d)) r j =
      (matrixDef_277 g (e + d) *ᵥ AuxNs1672.aux_decl_138 (e + d) (q * X ^ (j : ℕ))) r := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, polyMatrixCoeffDef_3, AuxNs1672.aux_decl_138]
  rw [hcol, AuxNs1672.sum_eq_of_matrix_lem_30]
  simp only [AuxNs1672.aux_decl_138, AuxNs777.aux_sym_3327]
  rw [coeff_sum_of_poly_lem_6 _ _ _ hq j.2]

theorem eq_of_poly_coeff_lem_12 {U : ℕ → M.Sub Unit} (hU : Monotone U) {q : K[X]} (hq : q.coeff 0 ≠ 0)
    (e d : ℕ) :
    (AuxNs2650.aux_sym_140 U (e + d)).aux_sym_254 (polyMatrixCoeffDef_3 q e (e + d)) = AuxNs2650.aux_sym_140 U e := by
  apply le_antisymm
  · rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem] at hx
    have hx' := aux_sym_9833.aux_iff_lem_826.1 hx
    refine aux_sym_9833.aux_iff_lem_826.2 ?_
    have key : ∀ n : ℕ, ∀ m : Fin e, (m : ℕ) = n → (fun _ : Unit => x m) ∈ (U m).1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro m hm
        have hlt : (m : ℕ) < e + d := by omega
        have hout := hx' ⟨m, hlt⟩
        have hsum : (fun _ : Unit => aux_sym_47 M.W (polyMatrixCoeffDef_3 q e (e + d)) x ⟨m, hlt⟩) =
            ∑ i : Fin e, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) := by
          funext u
          rw [Finset.sum_apply]
          rfl
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hout
        have h_step_12352 : ∑ i ∈ Finset.univ.erase m, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) ∈
            (U m).1 := by
          refine Submodule.sum_mem _ fun i hi => ?_
          by_cases hi' : (i : ℕ) < m
          · exact Submodule.smul_mem _ _
              (AuxStruct26.Sub.aux_iff_lem_16.1 (hU (le_of_lt hi')) (ih i (by omega) i rfl))
          · have aux_sym_8036 : (i : ℕ) ≠ m := fun h' => (Finset.ne_of_mem_erase hi) (Fin.ext h')
            rw [coeff_mul_X_pow', if_neg (by omega), zero_smul]
            exact Submodule.zero_mem _
        have hm0 : (q * X ^ (m : ℕ)).coeff m = q.coeff 0 := by
          rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self]
        have hdiff := Submodule.sub_mem _ hout h_step_12352
        rw [add_sub_cancel_right, hm0] at hdiff
        exact (Submodule.smul_mem_iff _ hq).1 hdiff
    exact fun m => key m m rfl
  · rw [← AuxStruct26.Sub.iff_of_matrix_lem_7]
    refine AuxNs2650.le_of_matrix_lem_127 hU fun i j hij => ?_
    show (q * X ^ (j : ℕ)).coeff i = 0
    rw [coeff_mul_X_pow', if_neg (by omega)]

theorem eq_of_poly_matrix_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) {f : K[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (h0 : ∑ i ∈ Finset.range (d + 1), f.coeff i * (aux_sym_1536 g).1 ^ i * (aux_sym_1536 g).2 ^ (d - i) ≠ 0) (e : ℕ) :
    (AuxNs2650.aux_sym_118 g U (e + d)).aux_sym_254 (polyMatrixCoeffDef_3 f e (e + d)) = AuxNs2650.aux_sym_118 g U e := by
  classical
  obtain ⟨y, hy⟩ := AuxNs1672.eq_of_det_lem hg (AuxNs1672.aux_decl_138 (d + 1) f)
  obtain ⟨q, h_step_32603, rfl⟩ := AuxNs1672.poly_lt_lem_29 y
  have h_step_8192 : q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN =>
    (Polynomial.degree_lt_iff_coeff_zero q (d + 1)).1 h_step_32603 N (by omega)
  have hfd : f.degree < ((d + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_le_of_natDegree_le hf).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self d))
  have aux_sym_2439 : q.coeff 0 ≠ 0 := by
    intro aux_sym_2439
    apply h0
    have hL : (aux_sym_8762 (aux_sym_1536 g) (d + 1) *ᵥ AuxNs1672.aux_decl_138 (d + 1) f) () =
        ∑ i ∈ Finset.range (d + 1), f.coeff i * (aux_sym_1536 g).1 ^ i * (aux_sym_1536 g).2 ^ (d - i) := by
      rw [Finset.sum_range]
      simp only [Matrix.mulVec, dotProduct, aux_sym_8762, AuxNs1672.aux_decl_138, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hp : (g 0 0 * (aux_sym_1536 g).1 + g 0 1 * (aux_sym_1536 g).2, g 1 0 * (aux_sym_1536 g).1 + g 1 1 * (aux_sym_1536 g).2) =
        ((0 : K), g.det) := by
      simp only [aux_sym_1536, Matrix.det_fin_two, Prod.mk.injEq]
      constructor <;> ring
    rw [← hL, hy, Matrix.mulVec_mulVec, aux_sym_10033.of_matrix_lem_360, hp]
    simp only [Matrix.mulVec, dotProduct, aux_sym_8762, AuxNs1672.aux_decl_138]
    rw [Fin.sum_univ_succ]
    simp [aux_sym_2439]
  have aux_sym_3593 : f = ∑ i : Fin (d + 1), C (q.coeff i) * (polyMatrixDef_9 g 0 ^ (i : ℕ) * polyMatrixDef_9 g 1 ^ (d + 1 - 1 - i)) := by
    have hy' := hy
    rw [AuxNs1672.sum_eq_of_matrix_lem_30] at hy'
    exact AuxNs1672.eq_of_poly_lem_36 hfd (AuxNs1672.sum_lt_of_matrix_lem g _) hy'
  have hF : ∀ n, IsUnit (matrixDef_277 g n).det := fun n => (det_ne_zero_of_matrix_lem_22 hg n).isUnit
  have key : matrixDef_277 g (e + d) * polyMatrixCoeffDef_3 q e (e + d) = polyMatrixCoeffDef_3 f e (e + d) * matrixDef_277 g e := by
    rw [of_poly_matrix_lem_3 g h_step_8192 e, ← aux_sym_3593]
  have aux_sym_4918 : (matrixDef_277 g (e + d))⁻¹ * polyMatrixCoeffDef_3 f e (e + d) = polyMatrixCoeffDef_3 q e (e + d) * (matrixDef_277 g e)⁻¹ := by
    calc (matrixDef_277 g (e + d))⁻¹ * polyMatrixCoeffDef_3 f e (e + d)
        = (matrixDef_277 g (e + d))⁻¹ * (polyMatrixCoeffDef_3 f e (e + d) * matrixDef_277 g e) * (matrixDef_277 g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = polyMatrixCoeffDef_3 q e (e + d) * (matrixDef_277 g e)⁻¹ := by
          rw [← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + d)), Matrix.one_mul]
  simp only [AuxNs2650.aux_sym_118]
  rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ (hF (e + d))) (Matrix.nonsing_inv_mul _ (hF (e + d))),
    AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    AuxStruct26.Sub.aux_eq_lem_255, aux_sym_4918, ← AuxStruct26.Sub.aux_eq_lem_255, eq_of_poly_coeff_lem_12 hU aux_sym_2439]

end MeasureGaloisNs152

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)
variable {k : ℕ}

theorem eq_of_poly_lem_109 (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e d : ℕ)
    (F : (𝓞 L)[X]) (hF : F.natDegree ≤ d) (h0 : auxDef_426 F d (aux_sym_10033.aux_sym_1536 (E.g v)) ≠ 0) :
    AuxStruct26.Sub.aux_sym_254 (toF (aux_sym_10033.polyMatrixCoeffDef_3 F e (e + d))) (auxDef_3260 E z v a (e + d)) = auxDef_3260 E z v a e := by
  have hU : Monotone fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    intro i j hij
    apply (z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have aux_sym_5060 : (toF (aux_sym_10033.polyMatrixCoeffDef_3 F e (e + d)) : Matrix (Fin (e + d)) (Fin e) L) =
      aux_sym_10033.polyMatrixCoeffDef_3 (F.map (algebraMap (𝓞 L) L)) e (e + d) := by
    rw [toF, aux_sym_10033.eq_of_poly_ring_hom_lem_10]
  have aux_sym_8921 : (F.map (algebraMap (𝓞 L) L)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hF
  have h_step_51736 : ∑ i ∈ Finset.range (d + 1), (F.map (algebraMap (𝓞 L) L)).coeff i *
      (aux_sym_10033.aux_sym_1536 (E.g v)).1 ^ i * (aux_sym_10033.aux_sym_1536 (E.g v)).2 ^ (d - i) ≠ 0 := by
    convert h0 using 1
    unfold auxDef_426
    simp only [Polynomial.coeff_map]
  rw [aux_sym_5060]
  exact MeasureGaloisNs152.eq_of_poly_matrix_lem (E.det v) hU aux_sym_8921 h_step_51736 e

theorem aux_eq_lem_12163 (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    AuxStruct26.Sub.aux_sym_254 (toF (aux_sym_10033.polyMatrixCoeffDef_3 (aux_sym_3447 E v) e (e + 1))) (auxDef_3260 E z v (a + 1) (e + 1)) = auxDef_3260 E z v a e := by
  have aux_sym_5060 : (toF (aux_sym_10033.polyMatrixCoeffDef_3 (aux_sym_3447 E v) e (e + 1)) : Matrix (Fin (e + 1)) (Fin e) L) =
      aux_sym_10033.polyMatrixCoeffDef_3 (aux_sym_10033.polyMatrixDef_9 (E.g v) 0 ^ 1) e (e + 1) := by
    rw [toF, aux_sym_10033.eq_of_poly_ring_hom_lem_10, pow_one, aux_sym_3447, aux_sym_10033.AuxNs1672.eq_of_matrix_ring_hom_lem_31, E.cast v]
  rw [aux_sym_5060]
  have hs := aux_sym_9833.eq_of_matrix_det_lem_59 (M := h.W.M) (E.det v) 1
    (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - (j : ℝ))) e (e + 1) rfl
  have h_step_21540 : (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    funext j
    congr 1
    push_cast
    ring
  beta_reduce at hs
  rw [h_step_21540] at hs
  exact hs

end aux_sym_10207.AuxNs214.aux_sym_7961

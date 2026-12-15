module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoeffSum20

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.ArtinGaloisNs1896.ArtinGaloisNs2712
open PlacedTensorLiouville Polynomial
open AnalyticZeroFree.CoreArithmeticVecNs (mvpolyPolySuppDef_44 sumDef_36 sum_mem_lem_1612 nat_deg_sum_le_lem_4 sum_eq_lem_2398 coeff_eq_lem_706 coeff_eq_lem_840 nat_deg_sum_prod_le_lem_6 nat_deg_sum_prod_le_lem_4 core_arithmetic_eq_lem_25740 abs_sum_prod_mem_lem_4 sum_prod_mem_lem_242 coprime_ne_zero_lem_4 core_arithmetic_dvd_lem_8 core_arithmetic_eq_zero_of_coprime_sum_lem_2)

section TensorLiouvilleNs146
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ} (E : h.ArtinGaloisNs1830 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem artin_galois_mem_lem_1088 (hW : h.ArtinGaloisStruct66 E s W) (n : ℤ) (w : Fin k) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) :
    (fun _ : Unit => y) ∈ ((E.z w).step (((n - 2 : ℤ) * s w : ℤ) : ℝ)).1 := by
  have h := hW.le w (n - 2)
  rw [show n - 2 + 1 = n - 1 by ring] at h
  have := CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 h hy
  simpa using this

theorem artin_galois_mem_lem_898 (hW : h.ArtinGaloisStruct66 E s W) (n : ℤ) (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) :
    (fun _ : Unit => y) ∈ (W (n - 1)).1 := by
  have hi : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.2
  have h1 := core_arithmetic_mem_lem_1322 (E.z p.1) (a := (n : ℝ) * s p.1) (by push_cast; linarith) hy
  exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (hW.ge p.1 n) h1

theorem sum_mem_lem_464 (hW : h.ArtinGaloisStruct66 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) (w : Fin k) :
    IsCoeffNatDegLtPred (e + ∑ v, s v) (mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) p) y ∈ (artinGaloisDef_416 E w ((n + 1) * s w) (e + ∑ v, s v)).1 := by
  have hsum := sum_mem_lem_1612 he p
  have core_arithmetic_eq_lem_3242 : (1 : L[X]).natDegree < 1 := by simp
  obtain ⟨v, i⟩ := p
  by_cases hw : w = v
  · subst hw
    have hy' : (fun _ : Unit => y) ∈ ((E.z w).step (((n + 1) * s w - i : ℤ) : ℝ)).1 := by
      convert hy using 3
      push_cast
      ring_nf
    have h0 := core_arithmetic_mem_lem_208 E w hy'
    have h1 := sum_prod_mem_of_nat_deg_lem E w core_arithmetic_eq_lem_3242 h0 (Finset.univ.erase w) (fun u => coreArithmeticDef_1212 E u 0) (fun u => 3 * s u)
    have has_deriv_eq_lem_62 : ((∏ u ∈ Finset.univ.erase w, IsNatDegLePred6 (coreArithmeticDef_1212 E u 0) ^ (3 * s u)) * 1).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u := by
      rw [mul_one]
      exact (nat_deg_sum_prod_le_lem_4 _ _ _).trans_lt (by omega)
    have h2 := core_arithmetic_mem_of_nat_deg_lem_10 E w has_deriv_eq_lem_62 h1 (coreArithmeticDef_1212 E w 1) (sumDef_36 s e w - i)
    have h_poly_hyp_102 : (IsNatDegLePred6 (coreArithmeticDef_1212 E w 1) ^ (sumDef_36 s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, IsNatDegLePred6 (coreArithmeticDef_1212 E u 0) ^ (3 * s u)) * 1)).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u + (sumDef_36 s e w - i) := by
      rw [mul_one]
      exact natDegree_mul_le.trans_lt (Nat.add_le_add (nat_deg_sum_prod_le_lem_6 _ _)
        (nat_deg_sum_prod_le_lem_4 _ _ _) |>.trans_lt (by omega))
    have h3 := core_arithmetic_mem_of_nat_deg_lem_4 E w h_poly_hyp_102 h2 i
    have hQ : IsNatDegLePred6 (E.g w 0 0, E.g w 0 1) ^ (i : ℕ) * (IsNatDegLePred6 (coreArithmeticDef_1212 E w 1) ^ (sumDef_36 s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, IsNatDegLePred6 (coreArithmeticDef_1212 E u 0) ^ (3 * s u)) * 1)) = mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) ⟨w, i⟩ := by
      simp only [mvpolyPolySuppDef_44, coreArithmeticDef_1212, mul_one, mul_assoc]
    rw [hQ, show (n + 1) * (s w : ℤ) - i + i = (n + 1) * s w by ring] at h3
    exact (core_arithmetic_iff_lem_498 E w (by simp only at hsum; omega)).1 h3
  · have hwv : w ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
    have hy' := artin_galois_mem_lem_1088 E hW n w (artin_galois_mem_lem_898 E hW n ⟨v, i⟩ hy)
    have h0 := core_arithmetic_mem_lem_208 E w hy'
    have h1 := sum_prod_mem_of_nat_deg_lem E w core_arithmetic_eq_lem_3242 h0 ((Finset.univ.erase v).erase w) (fun u => coreArithmeticDef_1212 E u 0)
      (fun u => 3 * s u)
    set T := ∑ u ∈ (Finset.univ.erase v).erase w, 3 * s u with hT
    set P := (∏ u ∈ (Finset.univ.erase v).erase w, IsNatDegLePred6 (coreArithmeticDef_1212 E u 0) ^ (3 * s u)) * 1 with hP
    have hdP : P.natDegree < 1 + T := by
      rw [hP, mul_one]
      exact (nat_deg_sum_prod_le_lem_4 _ _ _).trans_lt (by omega)
    have h2 := core_arithmetic_mem_of_nat_deg_lem_10 E w hdP h1 (coreArithmeticDef_1212 E v 1) (sumDef_36 s e v - i)
    have h_poly_hyp_102 : (IsNatDegLePred6 (coreArithmeticDef_1212 E v 1) ^ (sumDef_36 s e v - i) * P).natDegree < 1 + T + (sumDef_36 s e v - i) :=
      natDegree_mul_le.trans_lt (by have := nat_deg_sum_prod_le_lem_6 (coreArithmeticDef_1212 E v 1) (sumDef_36 s e v - i); omega)
    have h3 := core_arithmetic_mem_of_nat_deg_lem_10 E w h_poly_hyp_102 h2 (coreArithmeticDef_1212 E v 0) i
    have h_eq_hyp_7690 : (IsNatDegLePred6 (coreArithmeticDef_1212 E v 0) ^ (i : ℕ) * (IsNatDegLePred6 (coreArithmeticDef_1212 E v 1) ^ (sumDef_36 s e v - i) * P)).natDegree <
        1 + T + (sumDef_36 s e v - i) + i :=
      natDegree_mul_le.trans_lt (by have := nat_deg_sum_prod_le_lem_6 (coreArithmeticDef_1212 E v 0) i; omega)
    have h4 := core_arithmetic_mem_of_nat_deg_lem_4 E w h_eq_hyp_7690 h3 (3 * s w)
    have hQ : IsNatDegLePred6 (E.g w 0 0, E.g w 0 1) ^ (3 * s w) * (IsNatDegLePred6 (coreArithmeticDef_1212 E v 0) ^ (i : ℕ) *
        (IsNatDegLePred6 (coreArithmeticDef_1212 E v 1) ^ (sumDef_36 s e v - i) * P)) = mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) ⟨v, i⟩ := by
      rw [hP, mvpolyPolySuppDef_44, ← Finset.mul_prod_erase (Finset.univ.erase v) (fun u => IsNatDegLePred6 (coreArithmeticDef_1212 E u 0) ^ (3 * s u)) hwv]
      simp only [coreArithmeticDef_1212]
      ring
    have hT' : T + 3 * s w = ∑ u ∈ Finset.univ.erase v, 3 * s u :=
      Finset.sum_erase_add _ (fun u => 3 * s u) hwv
    rw [hQ, show (n - 2) * (s w : ℤ) + ((3 * s w : ℕ) : ℤ) = (n + 1) * s w by push_cast; ring] at h4
    exact (core_arithmetic_iff_lem_498 E w (by simp only at hsum; omega)).1 h4

theorem sum_le_lem_798 (hW : h.ArtinGaloisStruct66 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    CoreArithmeticNs170.Sub.map (IsMatrixCoeffSumLePred2 E s e) (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 (polyDef_126 E s n e)
      (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      polyDef_126 E s (n + 1) (e + ∑ v, s v) := by
  refine le_iInf fun w => ?_
  rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678] at hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, sum_eq_lem_2382]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
  · have h1 := hx.1
    rw [← sum_eq_lem_1812 E s n e] at h1
    exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (iInf_le (fun v => artinGaloisDef_416 E v ((n + 1) * s v) (e + ∑ v, s v)) w)
      (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 h1)
  · exact sum_mem_lem_464 E hW n he p ((ConvexMeasureNs2026.matrix_linear_iff_lem_502 _ _).1 hx.2 p) w

end TensorLiouvilleNs146

end AnalyticZeroFree.Field.ArtinGaloisNs1896.ArtinGaloisNs2712

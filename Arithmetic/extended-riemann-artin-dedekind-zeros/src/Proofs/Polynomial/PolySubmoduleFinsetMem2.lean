module

public import Proofs.Polynomial.PolyMatrixDet59
public import Proofs.General.NnrealIInf

@[expose] public section

noncomputable section
namespace aux_sym_9833
namespace AuxNs4795
open aux_sym_4249 Polynomial

section aux_sym_7606
variable {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}

theorem aux_mem_lem_2136 (hW : AuxNs5809 E s W) (n : ℤ) (w : Fin k) {y : A.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) :
    (fun _ : Unit => y) ∈ ((E.z w).step (((n - 2 : ℤ) * s w : ℤ) : ℝ)).1 := by
  have h := hW.le w (n - 2)
  rw [show n - 2 + 1 = n - 1 by ring] at h
  have := AuxStruct26.Sub.aux_iff_lem_16.1 h hy
  simpa using this

theorem aux_mem_lem_1798 (hW : AuxNs5809 E s W) (n : ℤ) (p : Σ v, Fin (s v)) {y : A.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) :
    (fun _ : Unit => y) ∈ (W (n - 1)).1 := by
  have hi : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.2
  have h1 := aux_mem_lem_2790 (E.z p.1) (a := (n : ℝ) * s p.1) (by push_cast; linarith) hy
  exact AuxStruct26.Sub.aux_iff_lem_16.1 (hW.ge p.1 n) h1

theorem sum_mem_lem_10 (hW : AuxNs5809 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (p : Σ v, Fin (s v)) {y : A.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) (w : Fin k) :
    polyCoeffDef_4 (e + ∑ v, s v) (auxDef_6335 s e (auxDef_5831 E) p) y ∈ (auxDef_3330 E w ((n + 1) * s w) (e + ∑ v, s v)).1 := by
  have hsum := finset_sum_eq_lem_126 he p
  have aux_sym_1538 : (1 : ℚ[X]).natDegree < 1 := by simp
  obtain ⟨v, i⟩ := p
  by_cases hw : w = v
  · subst hw
    have hy' : (fun _ : Unit => y) ∈ ((E.z w).step (((n + 1) * s w - i : ℤ) : ℝ)).1 := by
      convert hy using 3
      push_cast
      ring_nf
    have h0 := poly_mem_lem_3 E w hy'
    have h1 := sum_prod_mem_of_poly_lem_5 E w aux_sym_1538 h0 (Finset.univ.erase w) (fun u => auxDef_5831 E u 0) (fun u => 3 * s u)
    have aux_sym_5488 : ((∏ u ∈ Finset.univ.erase w, polyDef_48 (auxDef_5831 E u 0) ^ (3 * s u)) * 1).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u := by
      rw [mul_one]
      exact (poly_sum_le_of_finset_lem_3 _ _ _).trans_lt (by omega)
    have h2 := mem_of_poly_lem_26 E w aux_sym_5488 h1 (auxDef_5831 E w 1) (sumDef_10 s e w - i)
    have h_step_56180 : (polyDef_48 (auxDef_5831 E w 1) ^ (sumDef_10 s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, polyDef_48 (auxDef_5831 E u 0) ^ (3 * s u)) * 1)).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u + (sumDef_10 s e w - i) := by
      rw [mul_one]
      exact natDegree_mul_le.trans_lt (Nat.add_le_add (poly_le_lem_114 _ _)
        (poly_sum_le_of_finset_lem_3 _ _ _) |>.trans_lt (by omega))
    have h3 := mem_of_poly_lem_12 E w h_step_56180 h2 i
    have hQ : polyDef_48 (E.g w 0 0, E.g w 0 1) ^ (i : ℕ) * (polyDef_48 (auxDef_5831 E w 1) ^ (sumDef_10 s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, polyDef_48 (auxDef_5831 E u 0) ^ (3 * s u)) * 1)) = auxDef_6335 s e (auxDef_5831 E) ⟨w, i⟩ := by
      simp only [auxDef_6335, auxDef_5831, mul_one, mul_assoc]
    rw [hQ, show (n + 1) * (s w : ℤ) - i + i = (n + 1) * s w by ring] at h3
    exact (iff_of_poly_lem_13 E w (by simp only at hsum; omega)).1 h3
  · have hwv : w ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
    have hy' := aux_mem_lem_2136 E hW n w (aux_mem_lem_1798 E hW n ⟨v, i⟩ hy)
    have h0 := poly_mem_lem_3 E w hy'
    have h1 := sum_prod_mem_of_poly_lem_5 E w aux_sym_1538 h0 ((Finset.univ.erase v).erase w) (fun u => auxDef_5831 E u 0)
      (fun u => 3 * s u)
    set T := ∑ u ∈ (Finset.univ.erase v).erase w, 3 * s u with hT
    set P := (∏ u ∈ (Finset.univ.erase v).erase w, polyDef_48 (auxDef_5831 E u 0) ^ (3 * s u)) * 1 with hP
    have hdP : P.natDegree < 1 + T := by
      rw [hP, mul_one]
      exact (poly_sum_le_of_finset_lem_3 _ _ _).trans_lt (by omega)
    have h2 := mem_of_poly_lem_26 E w hdP h1 (auxDef_5831 E v 1) (sumDef_10 s e v - i)
    have h_step_56180 : (polyDef_48 (auxDef_5831 E v 1) ^ (sumDef_10 s e v - i) * P).natDegree < 1 + T + (sumDef_10 s e v - i) :=
      natDegree_mul_le.trans_lt (by have := poly_le_lem_114 (auxDef_5831 E v 1) (sumDef_10 s e v - i); omega)
    have h3 := mem_of_poly_lem_26 E w h_step_56180 h2 (auxDef_5831 E v 0) i
    have h_step_44035 : (polyDef_48 (auxDef_5831 E v 0) ^ (i : ℕ) * (polyDef_48 (auxDef_5831 E v 1) ^ (sumDef_10 s e v - i) * P)).natDegree <
        1 + T + (sumDef_10 s e v - i) + i :=
      natDegree_mul_le.trans_lt (by have := poly_le_lem_114 (auxDef_5831 E v 0) i; omega)
    have h4 := mem_of_poly_lem_12 E w h_step_44035 h3 (3 * s w)
    have hQ : polyDef_48 (E.g w 0 0, E.g w 0 1) ^ (3 * s w) * (polyDef_48 (auxDef_5831 E v 0) ^ (i : ℕ) *
        (polyDef_48 (auxDef_5831 E v 1) ^ (sumDef_10 s e v - i) * P)) = auxDef_6335 s e (auxDef_5831 E) ⟨v, i⟩ := by
      rw [hP, auxDef_6335, ← Finset.mul_prod_erase (Finset.univ.erase v) (fun u => polyDef_48 (auxDef_5831 E u 0) ^ (3 * s u)) hwv]
      simp only [auxDef_5831]
      ring
    have hT' : T + 3 * s w = ∑ u ∈ Finset.univ.erase v, 3 * s u :=
      Finset.sum_erase_add _ (fun u => 3 * s u) hwv
    rw [hQ, show (n - 2) * (s w : ℤ) + ((3 * s w : ℕ) : ℤ) = (n + 1) * s w by push_cast; ring] at h4
    exact (iff_of_poly_lem_13 E w (by simp only at hsum; omega)).1 h4

theorem sum_le_lem_236 (hW : AuxNs5809 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    aux_sym_279.aux_sym_4418 (matrixCoeffSumDef E s e) (aux_sym_279.aux_decl_764 (iInfDef_7 E s n e)
      (aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      iInfDef_7 E s (n + 1) (e + ∑ v, s v) := by
  refine le_iInf fun w => ?_
  rw [aux_sym_279.aux_sym_4418, AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [AuxStruct26.Sub.aux_iff_lem_1132] at hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem, sum_lem_245]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
  · have h1 := hx.1
    rw [← sum_lem_180 E s n e] at h1
    exact AuxStruct26.Sub.aux_iff_lem_16.1 (iInf_le (fun v => auxDef_3330 E v ((n + 1) * s v) (e + ∑ v, s v)) w)
      (AuxStruct26.Sub.iff_of_matrix_lem.1 h1)
  · exact sum_mem_lem_10 E hW n he p ((aux_sym_10033.aux_iff_lem_857 _ _).1 hx.2 p) w

end aux_sym_7606

end AuxNs4795

end aux_sym_9833

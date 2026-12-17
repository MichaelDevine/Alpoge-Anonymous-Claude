module
public import Proofs.MvPolynomial.MvpolyMatrixDet88

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5786

open MvPolynomial

theorem mvpoly_le_lem_199 {σ : Type} (f : MvPolynomial σ ℚ) (j : σ) (hD : f.totalDegree ≠ 0) :
    (pderiv j f).totalDegree + 1 ≤ f.totalDegree := by
  have hle : (pderiv j f).totalDegree ≤ f.totalDegree - 1 := by
    refine Finset.sup_le fun m' hm' => ?_
    show (m'.sum fun _ e => e) ≤ _
    have hc : f.coeff (m' + Finsupp.single j 1) ≠ 0 := by
      have := mem_support_iff.1 hm'
      rw [coeff_pderiv] at this
      exact left_ne_zero_of_mul this
    have := le_totalDegree (mem_support_iff.2 hc)
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
    omega
  omega

public theorem aux_lem_27225 : mvpolyPrimeDef_9 := by
  intro σ f hf
  classical
  have aux_sym_706 : f ≠ 0 := hf.ne_zero
  have hD : f.totalDegree ≠ 0 := by
    intro h
    rw [totalDegree_eq_zero_iff_eq_C] at h
    apply hf.not_unit
    rw [h]
    refine (isUnit_iff_ne_zero.2 fun hc => aux_sym_706 ?_).map C
    rw [h, hc, map_zero]
  have aux_sym_8036 : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty])
  obtain ⟨m, hm, h_step_23288⟩ := Finset.exists_mem_eq_sup f.support aux_sym_8036 (fun s => s.sum fun _ e => e)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hD (by rw [totalDegree, h_step_23288]; simp)
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm0 (Finsupp.ext h)
  refine ⟨j, fun ⟨g, hg⟩ => ?_⟩
  have hcoeff : (pderiv j f).coeff (m - Finsupp.single j 1) ≠ 0 := by
    rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))]
    exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _)
  have hp0 : pderiv j f ≠ 0 := fun h => hcoeff (by simp [h])
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hp0 hg
  have h1 : (pderiv j f).totalDegree = f.totalDegree + g.totalDegree := by
    rw [hg, totalDegree_mul_of_isDomain aux_sym_706 hg0]
  have h2 := mvpoly_le_lem_199 f j hD
  omega

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5786

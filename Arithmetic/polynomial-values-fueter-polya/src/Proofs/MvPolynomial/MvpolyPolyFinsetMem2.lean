module
public import Proofs.MvPolynomial.MvpolyPolyFinset24

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs3840
open aux_sym_5167.AuxNs288.AuxNs4518

private theorem aux_mem_lem_1809 {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ auxDef_2651 α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

theorem aux_sym_6668 : auxDef_5268 := by
  intro h_step_41149 h_step_23401 h_step_17727 f α hP
  by_contra aux_sym_8921
  have h3 : 3 ≤ f.totalDegree := by omega
  have hα : 0 < α := hP.1
  have hinj := hP.2.injOn
  obtain ⟨L, n₀, hL⟩ := h_step_17727 f α hP (h_step_23401 f α hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / α)
  have h_step_33441 : 1 ≤ (k : ℝ) * α := (div_le_iff₀ hα).1 hk
  choose g h_step_234 h_step_13826 using fun m : ℕ => hP.2.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := h_step_41149
    (L.image (fun l => (l.1 - Polynomial.C (k : ℚ) * l.2, l.2)) ∪
      (Finset.range n₀).image fun m =>
        (Polynomial.C (((g m).1 : ℚ) - k * (g m).2), Polynomial.C ((g m).2 : ℚ)))
  have h_step_5827 : ((x : ℤ) + k * y, (y : ℤ)) ∈ {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_2651 α} :=
    aux_mem_lem_1809 hα h_step_33441 x y
  obtain ⟨n, hn⟩ := hP.2.mapsTo h_step_5827
  by_cases hlt : n < n₀
  · have hg : g n = ((x : ℤ) + k * y, (y : ℤ)) :=
      hinj (h_step_234 n) h_step_5827 (by rw [h_step_13826 n, hn])
    refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0 ?_
    simp only [Polynomial.eval_C, hg]
    push_cast
    ring_nf
  · obtain ⟨l, hl, z, hz, aux_sym_1515, h_step_26775⟩ := hL n (not_lt.1 hlt)
    have h_step_2415 : z = ((x : ℤ) + k * y, (y : ℤ)) := hinj hz h_step_5827 (by rw [aux_sym_1515, hn])
    subst h_step_2415
    simp only [Prod.mk.injEq] at h_step_26775
    refine hxy _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, hl, rfl⟩)) n ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, h_step_26775.1, h_step_26775.2]
    push_cast
    ring_nf

end aux_sym_5167.AuxNs288.AuxNs3840

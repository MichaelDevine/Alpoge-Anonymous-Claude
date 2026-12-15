module
public import Proofs.PolynomialRings.SectorPacking

@[expose] public section

namespace Arithmetic2.Deduction.SectorPacking
open Arithmetic2.Deduction.BinaryValues

private theorem core_arithmetic_mem_lem_878 {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ IsAbsLePred38 α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

theorem tot_deg_le_lem_110 : IsPolynomialRingsEqPred582 := by
  intro h_step_hyp_46582 h_step_hyp_26458 h_step_hyp_20032 f α hP
  by_contra IsPolyCoeffNatDegLePred6
  have h3 : 3 ≤ f.totalDegree := by omega
  have hα : 0 < α := hP.1
  have hinj := hP.2.injOn
  obtain ⟨L, n₀, hL⟩ := h_step_hyp_20032 f α hP (h_step_hyp_26458 f α hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / α)
  have h_step_hyp_37860 : 1 ≤ (k : ℝ) * α := (div_le_iff₀ hα).1 hk
  choose g h_mem_hyp_16 h_step_hyp_15664 using fun m : ℕ => hP.2.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := h_step_hyp_46582
    (L.image (fun l => (l.1 - Polynomial.C (k : ℚ) * l.2, l.2)) ∪
      (Finset.range n₀).image fun m =>
        (Polynomial.C (((g m).1 : ℚ) - k * (g m).2), Polynomial.C ((g m).2 : ℚ)))
  have h_nat_deg_hyp : ((x : ℤ) + k * y, (y : ℤ)) ∈ {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α} :=
    core_arithmetic_mem_lem_878 hα h_step_hyp_37860 x y
  obtain ⟨n, hn⟩ := hP.2.mapsTo h_nat_deg_hyp
  by_cases hlt : n < n₀
  · have hg : g n = ((x : ℤ) + k * y, (y : ℤ)) :=
      hinj (h_mem_hyp_16 n) h_nat_deg_hyp (by rw [h_step_hyp_15664 n, hn])
    refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0 ?_
    simp only [Polynomial.eval_C, hg]
    push_cast
    ring_nf
  · obtain ⟨l, hl, z, hz, zmodDef_48, h_log_norm_hyp_2⟩ := hL n (not_lt.1 hlt)
    have h_norm_lt_hyp_2 : z = ((x : ℤ) + k * y, (y : ℤ)) := hinj hz h_nat_deg_hyp (by rw [zmodDef_48, hn])
    subst h_norm_lt_hyp_2
    simp only [Prod.mk.injEq] at h_log_norm_hyp_2
    refine hxy _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, hl, rfl⟩)) n ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, h_log_norm_hyp_2.1, h_log_norm_hyp_2.2]
    push_cast
    ring_nf

end Arithmetic2.Deduction.SectorPacking

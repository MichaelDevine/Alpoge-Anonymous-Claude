module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

namespace Arithmetic2.Deduction.BinaryValues

namespace CoreArithmeticNs1912

theorem core_arithmetic_eq_lem_18726 {z : ℤ × ℤ} (h : ((z.1 : ℚ), (z.2 : ℚ)) ∈ CoreArithmeticNs2110) :
    ∃ x y : ℕ, z = ((x : ℤ), (y : ℤ)) := by
  have polynomial_rings_eq_lem_774 : (0 : ℚ) ≤ z.1 := h.1
  have norm_le_lem_540 : (0 : ℚ) ≤ z.2 := h.2
  have h1 : 0 ≤ z.1 := by exact_mod_cast polynomial_rings_eq_lem_774
  have h2 : 0 ≤ z.2 := by exact_mod_cast norm_le_lem_540
  exact ⟨z.1.toNat, z.2.toNat, Prod.ext (by simp [h1]) (by simp [h2])⟩

theorem core_arithmetic_mem_lem_190 (x y : ℕ) : ((((x : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ CoreArithmeticNs2110 := by
  simp [CoreArithmeticNs2110]

end CoreArithmeticNs1912

open CoreArithmeticNs1912 in
theorem tot_deg_le_lem_186 : IsPolynomialRingsEqPred1228 := by
  intro h_abs_le_hyp_180 h_step_hyp_20032 h_step_hyp_46582 h_step_hyp_11794 h_step_hyp_55688 h_step_hyp_39190 f ⟨e, he⟩
  by_contra IsPolyCoeffNatDegLePred6
  have h3 : 3 ≤ f.totalDegree := by omega
  have hinj : Set.InjOn (val f) {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ CoreArithmeticNs2110} := by
    intro z hz w hw hzw
    obtain ⟨x, y, rfl⟩ := core_arithmetic_eq_lem_18726 hz
    obtain ⟨x', y', rfl⟩ := core_arithmetic_eq_lem_18726 hw
    rw [he, he] at hzw
    have hxy : (x, y) = (x', y') := e.injective (by exact_mod_cast hzw)
    simp only [Prod.mk.injEq] at hxy
    rw [hxy.1, hxy.2]
  have hsurj : ∀ n : ℕ, val f (((e.symm n).1 : ℤ), ((e.symm n).2 : ℤ)) = n := by
    intro n
    rw [he]
    simp
  rcases h_abs_le_hyp_180 f h3 with hS | hL | hT | ⟨-, hB⟩
  · obtain ⟨L, n₀, hL⟩ := h_step_hyp_20032 f CoreArithmeticNs2110 (Or.inl rfl) hS fun n =>
      ⟨_, core_arithmetic_mem_lem_190 _ _, hsurj n⟩
    classical
    obtain ⟨x, y, hxy⟩ := h_step_hyp_46582 (L ∪ (Finset.range n₀).image fun n =>
      (Polynomial.C ((e.symm n).1 : ℚ), Polynomial.C ((e.symm n).2 : ℚ)))
    by_cases hn : e (x, y) < n₀
    · refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e (x, y), Finset.mem_range.2 hn, rfl⟩)) 0 ?_
      simp
    · obtain ⟨l, hl, z, hz, zmodDef_48, h_log_norm_hyp_2⟩ := hL _ (not_lt.1 hn)
      obtain ⟨x', y', rfl⟩ := core_arithmetic_eq_lem_18726 hz
      rw [he] at zmodDef_48
      have hxy' : (x', y') = (x, y) := e.injective (by exact_mod_cast zmodDef_48)
      simp only [Prod.mk.injEq] at hxy'
      obtain ⟨rfl, rfl⟩ := hxy'
      exact hxy l (Finset.mem_union_left _ hl) _ (by simpa using h_log_norm_hyp_2)
  · exact h_step_hyp_11794 f CoreArithmeticNs2110 hL hinj
  · obtain ⟨n, hn⟩ := h_step_hyp_39190 f (h_step_hyp_55688 f hT)
    exact hn ⟨_, hsurj n⟩
  · refine hB ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩
    obtain ⟨x, y, rfl⟩ := core_arithmetic_eq_lem_18726 hz
    rw [he]
    exact_mod_cast Nat.zero_le _

end Arithmetic2.Deduction.BinaryValues

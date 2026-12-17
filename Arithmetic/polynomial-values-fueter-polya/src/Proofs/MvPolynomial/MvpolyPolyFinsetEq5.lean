module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs4518

namespace MvpolyPolyNs43

theorem aux_eq_lem_12096 {z : ℤ × ℤ} (h : ((z.1 : ℚ), (z.2 : ℚ)) ∈ aux_sym_5642) :
    ∃ x y : ℕ, z = ((x : ℤ), (y : ℤ)) := by
  have aux_sym_1386 : (0 : ℚ) ≤ z.1 := h.1
  have aux_sym_5010 : (0 : ℚ) ≤ z.2 := h.2
  have h1 : 0 ≤ z.1 := by exact_mod_cast aux_sym_1386
  have h2 : 0 ≤ z.2 := by exact_mod_cast aux_sym_5010
  exact ⟨z.1.toNat, z.2.toNat, Prod.ext (by simp [h1]) (by simp [h2])⟩

theorem aux_mem_lem_334 (x y : ℕ) : ((((x : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ aux_sym_5642 := by
  simp [aux_sym_5642]

end MvpolyPolyNs43

open MvpolyPolyNs43 in
theorem aux_sym_9335 : auxDef_10486 := by
  intro h_step_37676 h_step_17727 h_step_41149 h_step_10381 h_step_49311 h_step_34634 f ⟨e, he⟩
  by_contra aux_sym_8921
  have h3 : 3 ≤ f.totalDegree := by omega
  have hinj : Set.InjOn (val f) {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ aux_sym_5642} := by
    intro z hz w hw hzw
    obtain ⟨x, y, rfl⟩ := aux_eq_lem_12096 hz
    obtain ⟨x', y', rfl⟩ := aux_eq_lem_12096 hw
    rw [he, he] at hzw
    have hxy : (x, y) = (x', y') := e.injective (by exact_mod_cast hzw)
    simp only [Prod.mk.injEq] at hxy
    rw [hxy.1, hxy.2]
  have hsurj : ∀ n : ℕ, val f (((e.symm n).1 : ℤ), ((e.symm n).2 : ℤ)) = n := by
    intro n
    rw [he]
    simp
  rcases h_step_37676 f h3 with hS | hL | hT | ⟨-, hB⟩
  · obtain ⟨L, n₀, hL⟩ := h_step_17727 f aux_sym_5642 (Or.inl rfl) hS fun n =>
      ⟨_, aux_mem_lem_334 _ _, hsurj n⟩
    classical
    obtain ⟨x, y, hxy⟩ := h_step_41149 (L ∪ (Finset.range n₀).image fun n =>
      (Polynomial.C ((e.symm n).1 : ℚ), Polynomial.C ((e.symm n).2 : ℚ)))
    by_cases hn : e (x, y) < n₀
    · refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e (x, y), Finset.mem_range.2 hn, rfl⟩)) 0 ?_
      simp
    · obtain ⟨l, hl, z, hz, aux_sym_1515, h_step_26775⟩ := hL _ (not_lt.1 hn)
      obtain ⟨x', y', rfl⟩ := aux_eq_lem_12096 hz
      rw [he] at aux_sym_1515
      have hxy' : (x', y') = (x, y) := e.injective (by exact_mod_cast aux_sym_1515)
      simp only [Prod.mk.injEq] at hxy'
      obtain ⟨rfl, rfl⟩ := hxy'
      exact hxy l (Finset.mem_union_left _ hl) _ (by simpa using h_step_26775)
  · exact h_step_10381 f aux_sym_5642 hL hinj
  · obtain ⟨n, hn⟩ := h_step_34634 f (h_step_49311 f hT)
    exact hn ⟨_, hsurj n⟩
  · refine hB ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩
    obtain ⟨x, y, rfl⟩ := aux_eq_lem_12096 hz
    rw [he]
    exact_mod_cast Nat.zero_le _

end aux_sym_5167.AuxNs288.AuxNs4518

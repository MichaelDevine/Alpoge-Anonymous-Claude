module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticNs3072

public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open scoped Nat

namespace CombinatoricsGraphNs224

theorem mvpoly_poly_supp_mem_lem_110 (m : ℕ) (s : Finset ℕ) (hs : 2 ≤ s.card)
    (h_eq_hyp_3334 : ∀ a ∈ s, ∀ b ∈ s, b ≤ a + m) :
    ∃ D : Finset ℕ, D ⊆ Finset.range (m + 1) ∧ D.card = s.card ∧
      ∃ x ∈ s, ∏ d ∈ D, (x + d) = ∏ a ∈ s, a := by
  have coeff_ne_zero_of_val_lem : s.Nonempty := Finset.card_pos.1 (by omega)
  have artin_galois_exists_of_submodule_matrix_lem : ∀ a ∈ s, s.min' coeff_ne_zero_of_val_lem ≤ a := fun a ha => s.min'_le a ha
  have hinj : Set.InjOn (fun a => a - s.min' coeff_ne_zero_of_val_lem) (s : Set ℕ) := by
    intro a ha b hb hab
    have := artin_galois_exists_of_submodule_matrix_lem a ha
    have := artin_galois_exists_of_submodule_matrix_lem b hb
    simp only at hab
    omega
  refine ⟨s.image (fun a => a - s.min' coeff_ne_zero_of_val_lem), ?_, Finset.card_image_of_injOn hinj,
    s.min' coeff_ne_zero_of_val_lem, s.min'_mem coeff_ne_zero_of_val_lem, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hd
    have := h_eq_hyp_3334 _ (s.min'_mem coeff_ne_zero_of_val_lem) a ha
    rw [Finset.mem_range]
    omega
  · rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun a ha => Nat.add_sub_cancel' (artin_galois_exists_of_submodule_matrix_lem a ha)

theorem combinatorics_graph_le_of_prod_lem_2 (s : Finset ℕ) (n : ℕ) (mvpoly_poly_tot_deg_le_lem_206 : ∏ a ∈ s, a = n !) {x : ℕ}
    (hx : x ∈ s) : 1 ≤ x := by
  by_contra h0
  have witt_subspace_eq_zero_lem_174 : ∏ a ∈ s, a = 0 := Finset.prod_eq_zero (i := x) hx (by omega)
  rw [mvpoly_poly_tot_deg_le_lem_206] at witt_subspace_eq_zero_lem_174
  exact (Nat.factorial_pos n).ne' witt_subspace_eq_zero_lem_174

end CombinatoricsGraphNs224

open CombinatoricsGraphNs224 in
theorem combinatorics_graph_eq_lem_1502 : CombinatoricsGraphNs224 := by
  intro K hK m n hn s hs mvpoly_poly_tot_deg_le_lem_206
  by_contra h_norm_le_hyp_172
  push Not at h_norm_le_hyp_172
  obtain ⟨D, hsub, hcard, x, hx, hD⟩ := mvpoly_poly_supp_mem_lem_110 m s hs fun a ha b hb => h_norm_le_hyp_172 a ha b hb
  have hle := hK m s.card hs D hsub hcard x n (combinatorics_graph_le_of_prod_lem_2 s n mvpoly_poly_tot_deg_le_lem_206 hx) (hD.trans mvpoly_poly_tot_deg_le_lem_206)
  have hlt : s.card < m + 2 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_range, hcard] at this
    omega
  have hsum := Finset.single_le_sum (f := fun k => coreArithmeticDef_1722 m k (K (k - 1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hlt)
  unfold sumDef_372 at hn
  omega

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

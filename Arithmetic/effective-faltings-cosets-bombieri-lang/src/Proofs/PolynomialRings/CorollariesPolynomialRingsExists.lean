module
public import Proofs.PolynomialRings.CorollariesMvpolyPolyMvpolyPart2

@[expose] public section

noncomputable section

namespace Corollaries

open Finset

private lemma polynomial_rings_exists_of_mvpoly_poly_lem_116 {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : IsMvpolyPolyMvpolyDvdPred2 G) : ∃ j, G j ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h0 : IsUnit (0 : MvPolynomial (Fin n) ℚ) := hG 0 fun i => by simp [h i]
  exact not_isUnit_zero h0

private lemma polynomial_rings_eq_lem_1764 : IsMvpolyPolyExistsPred102 0 := by
  intro s G hG η _
  obtain ⟨j, hj⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_116 hG
  set c : ℤ := (G j).coeff 0 with hc
  have hc0 : c ≠ 0 := by
    intro h
    apply hj
    rw [MvPolynomial.eq_C_of_isEmpty (G j), ← hc, h, map_zero]
  have heval : ∀ x : Fin 0 → ℤ, MvPolynomial.eval x (G j) = c := by
    intro x
    rw [MvPolynomial.eq_C_of_isEmpty (G j), MvPolynomial.eval_C]
  refine ⟨(c.natAbs : ℝ) + 1, fun z hz => ⟨0, fun X _ a b _ => ?_⟩⟩
  have h_step_hyp_21172 : (0 : ℝ) < z := by exact_mod_cast hz
  have hcard0 : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  by_cases h_card_hyp_132 : mvpolyPolyDef_798 G z a b = 0
  · rw [h_card_hyp_132, Nat.cast_zero]
    positivity
  · classical
    have coeff_ne_zero_of_val_lem : (filter (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
        ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)) (Icc a b)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply h_card_hyp_132
      unfold mvpolyPolyDef_798
      convert congrArg Finset.card h
      simp
    obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨_, p, _, h_norm_lt_hyp_2, hdvd⟩ := Finset.mem_filter.1 hx
    have hpc : (p : ℤ) ∣ c := heval x ▸ hdvd j
    have h_step_hyp_55770 : p ≤ c.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hc0) (Int.natCast_dvd.1 hpc)
    have deriv_card_coeff_prop_lem : (z : ℝ) ≤ c.natAbs := by exact_mod_cast (h_norm_lt_hyp_2.trans_le h_step_hyp_55770).le
    have h_eq_hyp_4880 : 1 ≤ ((c.natAbs : ℝ) + 1) / z := by
      rw [le_div_iff₀ h_step_hyp_21172]
      linarith
    have hle : (mvpolyPolyDef_798 G z a b : ℝ) ≤ #(Icc a b) := by
      unfold mvpolyPolyDef_798
      exact_mod_cast Finset.card_filter_le _ _
    calc (mvpolyPolyDef_798 G z a b : ℝ) ≤ #(Icc a b) := hle
      _ = 1 * #(Icc a b) := (one_mul _).symm
      _ ≤ ((c.natAbs : ℝ) + 1) / z * #(Icc a b) :=
        mul_le_mul_of_nonneg_right h_eq_hyp_4880 hcard0

theorem abs_eq_lem_1556 : IsPolynomialRingsEqPred790 := by
  intro core_arithmetic_exists_lem_630 n
  induction n with
  | zero => exact polynomial_rings_eq_lem_1764
  | succ n ih => exact core_arithmetic_exists_lem_630 n ih

end Corollaries

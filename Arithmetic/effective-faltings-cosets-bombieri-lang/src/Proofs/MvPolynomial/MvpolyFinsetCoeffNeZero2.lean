module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Finset

private theorem ne_zero_of_mvpoly_lem_33 {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : mvpolyDef_160 G) : ∃ i, G i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact not_isUnit_zero (hG 0 fun i => by simp [h i])

private theorem mvpoly_coeff_eq_lem_32 (P : MvPolynomial (Fin 0) ℤ) (x : Fin 0 → ℤ) :
    MvPolynomial.eval x P = P.coeff 0 := by
  conv_lhs => rw [P.as_sum]
  rw [MvPolynomial.eval_sum]
  have hsub : P.support ⊆ {0} := fun m _ => by
    simp [Subsingleton.elim m 0]
  rw [Finset.sum_subset hsub (fun m _ hm => by simp_all)]
  simp

private theorem eq_zero_of_mvpoly_coeff_lem_3 (P : MvPolynomial (Fin 0) ℤ)
    (h : P.coeff 0 = 0) : P = 0 := by
  ext m
  simp [Subsingleton.elim m 0, h]

private theorem aux_eq_lem_733 (lo hi : Fin 0 → ℤ) : #(Icc lo hi) = 1 := by
  simp [Pi.card_Icc]

private theorem lt_of_mvpoly_lem_10 {s : ℕ}
    {G : Fin s → MvPolynomial (Fin 0) ℤ} {e H : ℕ} (hG : mvpolyDef_160 G)
    (hsize : ∀ i, AuxNs5898 e H (G i)) {z : ℕ} {lo hi : Fin 0 → ℤ}
    (hc : aux_sym_5866 G z lo hi ≠ 0) : z < H := by
  classical
  obtain ⟨i, aux_sym_8999⟩ := ne_zero_of_mvpoly_lem_33 hG
  unfold aux_sym_5866 at hc
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hc
  obtain ⟨-, p, hp, h_step_2415, hdvd⟩ := Finset.mem_filter.mp hx
  have hc0 : (G i).coeff 0 ≠ 0 := fun h => aux_sym_8999 (eq_zero_of_mvpoly_coeff_lem_3 _ h)
  have hpc : (p : ℤ) ∣ (G i).coeff 0 := by simpa [mvpoly_coeff_eq_lem_32] using hdvd i
  have hle : p ≤ ((G i).coeff 0).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp hpc)
  have hH : ((G i).coeff 0).natAbs ≤ H := by
    have := (hsize i).2 0
    rw [Int.abs_eq_natAbs] at this
    omega
  omega

theorem aux_lem_1650 : auxDef_4695 := by
  intro s G e H hG hsize a z hz X _ lo hi _
  have hB : #(Icc lo hi) = 1 := aux_eq_lem_733 lo hi
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz
  have hconst : auxDef_10225 0 s e H a = H := rfl
  rw [hB, hconst]
  have hle : aux_sym_5866 G z lo hi ≤ 1 := by
    classical
    calc aux_sym_5866 G z lo hi ≤ #(Icc lo hi) := by
          unfold aux_sym_5866
          convert Finset.card_filter_le _ _
      _ = 1 := hB
  rcases Nat.eq_zero_or_pos (aux_sym_5866 G z lo hi) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, Nat.cast_one, mul_one]
    positivity
  · have h_step_44395 : z < H := lt_of_mvpoly_lem_10 hG hsize hpos.ne'
    have h1 : (aux_sym_5866 G z lo hi : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : (1 : ℝ) ≤ (H : ℝ) / z := by
      rw [le_div_iff₀ hzpos, one_mul]
      exact_mod_cast h_step_44395.le
    simpa using h1.trans h2

end AuxNs3019.AuxNs5030

module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

namespace Arithmetic2.Deduction.BinaryValues

open MvPolynomial

namespace PolynomialRingsNs1994

theorem matrix_linear_eq_of_submodule_matrix_lem_20 (p : Polynomial ℚ) (e : ℕ) (he : 0 < e) :
    ∃ D : ℕ, 0 < D ∧ ∀ s j : ℤ, ∃ n : ℤ,
      p.eval (((s + D * j : ℤ) : ℚ) / e) - p.eval ((s : ℚ) / e) = n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D₁, h_le_hyp_11480, h₁⟩ := hp
    obtain ⟨D₂, h_le_hyp_440, h₂⟩ := hq
    refine ⟨D₁ * D₂, Nat.mul_pos h_le_hyp_11480 h_le_hyp_440, fun s j => ?_⟩
    obtain ⟨n₁, hn₁⟩ := h₁ s (D₂ * j)
    obtain ⟨n₂, hn₂⟩ := h₂ s (D₁ * j)
    have e₁ : s + ((D₁ * D₂ : ℕ) : ℤ) * j = s + (D₁ : ℤ) * ((D₂ : ℤ) * j) := by push_cast; ring
    have e₂ : s + ((D₁ * D₂ : ℕ) : ℤ) * j = s + (D₂ : ℤ) * ((D₁ : ℤ) * j) := by push_cast; ring
    refine ⟨n₁ + n₂, ?_⟩
    have k₁ : p.eval (((s + ((D₁ * D₂ : ℕ) : ℤ) * j : ℤ) : ℚ) / e) - p.eval ((s : ℚ) / e) = n₁ := by
      rw [e₁]; exact hn₁
    have k₂ : q.eval (((s + ((D₁ * D₂ : ℕ) : ℤ) * j : ℤ) : ℚ) / e) - q.eval ((s : ℚ) / e) = n₂ := by
      rw [e₂]; exact hn₂
    rw [Polynomial.eval_add, Polynomial.eval_add, Int.cast_add n₁ n₂, ← k₁, ← k₂]
    ring
  | monomial n c =>
    refine ⟨c.den * e ^ n, by positivity, fun s j => ?_⟩
    obtain ⟨w, hw⟩ : ((c.den * e ^ n : ℕ) : ℤ) * j ∣
        (s + ((c.den * e ^ n : ℕ) : ℤ) * j) ^ n - s ^ n := by
      simpa using sub_dvd_pow_sub_pow (s + ((c.den * e ^ n : ℕ) : ℤ) * j) s n
    have hq := congrArg (Int.cast : ℤ → ℚ) hw
    push_cast at hq
    have matrix_linear_eq_zero_lem_1192 : (e : ℚ) ^ n ≠ 0 := by positivity
    refine ⟨c.num * j * w, ?_⟩
    simp only [Polynomial.eval_monomial]
    push_cast
    calc c * ((s + c.den * e ^ n * j) / e) ^ n - c * ((s : ℚ) / e) ^ n
        = c * (((s + c.den * e ^ n * j) ^ n - (s : ℚ) ^ n) / (e : ℚ) ^ n) := by
          rw [div_pow, div_pow]; ring
      _ = c * ((c.den * e ^ n * j * w) / (e : ℚ) ^ n) := by rw [hq]
      _ = (c * c.den) * j * w := by field_simp
      _ = c.num * j * w := by rw [Rat.mul_den_eq_num]

theorem polynomial_rings_eq_of_poly_lem_12 (f : BinaryPolynomial) (p q : Polynomial ℚ) (x : ℚ) :
    eval ![p.eval x, q.eval x] f = (aeval ![p, q] f).eval x := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  have h : (fun i => Polynomial.aeval x (![p, q] i)) =
      ![Polynomial.aeval x p, Polynomial.aeval x q] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

theorem polynomial_rings_not_of_poly_lem (f : BinaryPolynomial) (l : Polynomial ℚ × Polynomial ℚ)
    (hl : aeval ![l.1, l.2] f = Polynomial.X) (r : ℚ) (z : ℤ × ℤ)
    (hz : (l.1.eval r, l.2.eval r) = ((z.1 : ℚ), (z.2 : ℚ))) : ¬ BddBelow (Set.range (val f)) := by
  rintro ⟨b, hb⟩
  obtain ⟨D₁, h_le_hyp_11480, h₁⟩ := matrix_linear_eq_of_submodule_matrix_lem_20 l.1 r.den r.den_pos
  obtain ⟨D₂, h_le_hyp_440, h₂⟩ := matrix_linear_eq_of_submodule_matrix_lem_20 l.2 r.den r.den_pos
  obtain ⟨j, hj⟩ := exists_nat_gt ((r - b) * r.den)
  obtain ⟨n₁, hn₁⟩ := h₁ r.num (-((D₂ : ℤ) * j))
  obtain ⟨n₂, hn₂⟩ := h₂ r.num (-((D₁ : ℤ) * j))
  set x : ℚ := ((r.num + (D₁ : ℤ) * (-((D₂ : ℤ) * j)) : ℤ) : ℚ) / r.den with hx
  have hx' : ((r.num + (D₂ : ℤ) * (-((D₁ : ℤ) * j)) : ℤ) : ℚ) / r.den = x := by
    rw [hx]; push_cast; ring
  rw [hx'] at hn₂
  rw [Rat.num_div_den] at hn₁ hn₂
  have hz₁ : l.1.eval r = z.1 := congrArg Prod.fst hz
  have hz₂ : l.2.eval r = z.2 := congrArg Prod.snd hz
  have core_arithmetic_eq_lem_15176 : val f (n₁ + z.1, n₂ + z.2) = x := by
    have e₁ : ((n₁ + z.1 : ℤ) : ℚ) = l.1.eval x := by push_cast; linarith
    have e₂ : ((n₂ + z.2 : ℤ) : ℚ) = l.2.eval x := by push_cast; linarith
    simp only [val, ev]
    rw [e₁, e₂, polynomial_rings_eq_of_poly_lem_12, hl, Polynomial.eval_X]
  have hbx : b ≤ x := core_arithmetic_eq_lem_15176 ▸ hb ⟨_, rfl⟩
  have hden : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hD : (j : ℚ) ≤ (D₁ : ℚ) * D₂ * j := by
    have : (1 : ℚ) ≤ (D₁ : ℚ) * D₂ := by exact_mod_cast Nat.mul_pos h_le_hyp_11480 h_le_hyp_440
    nlinarith [(Nat.cast_nonneg j : (0 : ℚ) ≤ j)]
  have hxr : x * r.den = r.num - (D₁ : ℚ) * D₂ * j := by
    rw [hx, div_mul_cancel₀ _ hden.ne']; push_cast; ring
  have hr : r * r.den = r.num := Rat.mul_den_eq_num r
  nlinarith

theorem polynomial_rings_prop_lem_1938 (h_step_hyp_40454 : IsPolyCardAbsExistsPred) (f : BinaryPolynomial) (hf : BddBelow (Set.range (val f)))
    (hS : IsAbsEqZeroPred28 f Set.univ) : LandauFew f := by
  classical
  obtain ⟨H, δ, C₁, hH, hδ, h₁⟩ := hS
  obtain ⟨L, C₂, hL, h₂⟩ := h_step_hyp_40454 f H hH
  set d : ℝ := min δ (1 / 2) with h_abs_hyp_130
  have hd : 0 < d := lt_min hδ (by norm_num)
  have h_nat_deg_le_hyp_34 : d ≤ δ := min_le_left _ _
  have has_deriv_eq_lem_62 : d ≤ 1 / 2 := min_le_right _ _
  set K : ℝ := 1 + 1 / (2 * d) with hK
  set A : ℝ := max C₁ 0 + max C₂ 0 with h_step_hyp_56000
  have hA : 0 ≤ A := add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨A * K, fun N hN T hT => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have val_fld_4070 : (0 : ℝ) < N := by linarith
  let P : ℚ → Prop := fun r => ∃ z : ℤ × ℤ, val f z = r ∧ val H z ≠ 0
  let g : ℚ → ℤ × ℤ := fun r => if h : P r then h.choose else 0
  have hg : ∀ r, P r → val f (g r) = r ∧ val H (g r) ≠ 0 := by
    intro r hr
    simp only [g, hr, dite_true]
    exact hr.choose_spec
  have hc : (T.card : ℝ) = (T.filter P).card + (T.filter (fun r => ¬ P r)).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not P).symm
  have b₁ : ((T.filter P).card : ℝ) ≤ max C₁ 0 * N ^ (1 - d) := by
    have hinj : Set.InjOn g (T.filter P : Set ℚ) := by
      intro r hr r' hr' h
      have := congrArg (val f) h
      rwa [(hg r (Finset.mem_filter.1 hr).2).1, (hg r' (Finset.mem_filter.1 hr').2).1] at this
    rw [← Finset.card_image_of_injOn hinj]
    refine (h₁ N hN1 _ ?_).trans ?_
    · intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨h_mem_hyp_1330, h_poly_hyp_56⟩ := Finset.mem_filter.1 hr
      obtain ⟨e₁, e₂⟩ := hg r h_poly_hyp_56
      exact ⟨Set.mem_univ _, e₂, by rw [e₁]; exact (hT r h_mem_hyp_1330).2⟩
    · exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
        (Real.rpow_nonneg val_fld_4070.le _) (le_max_right _ _)
  have b₂ : ((T.filter (fun r => ¬ P r)).card : ℝ) ≤ max C₂ 0 * N ^ (1 - d) := by
    refine (h₂ N hN1 _ ?_).trans ?_
    · intro r hr
      obtain ⟨h_mem_hyp_1330, h_poly_hyp_56⟩ := Finset.mem_filter.1 hr
      obtain ⟨⟨z, hz⟩, hrN⟩ := hT r h_mem_hyp_1330
      refine ⟨hrN, z, ?_, hz, fun l hl heq => ?_⟩
      · by_contra h_step_hyp_24646
        exact h_poly_hyp_56 ⟨z, hz, h_step_hyp_24646⟩
      · exact polynomial_rings_not_of_poly_lem f l (hL l hl) r z heq hf
    · exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
        (Real.rpow_nonneg val_fld_4070.le _) (le_max_right _ _)
  have hcard : (T.card : ℝ) ≤ A * N ^ (1 - d) := by rw [hc, h_step_hyp_56000]; linarith
  have diff_on_diff_exists_lem_8 : 0 < Real.log N := Real.log_pos (by linarith)
  have hsq : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.2 diff_on_diff_exists_lem_8
  have deriv_coeff_nat_deg_le_lem_6 : N ^ (2 * d) = (N ^ d) ^ 2 := by
    rw [show 2 * d = d * 2 by ring, Real.rpow_mul val_fld_4070.le, Real.rpow_two]
  have hK2 : 1 / (2 * d) ≤ K ^ 2 := by
    have : 0 ≤ 1 / (2 * d) := by positivity
    rw [hK]; nlinarith
  have hle : Real.log N ≤ (K * N ^ d) ^ 2 := by
    have h := Real.log_le_rpow_div val_fld_4070.le (by positivity : (0 : ℝ) < 2 * d)
    have h_tot_deg_le_hyp_6 : 0 ≤ (N ^ d) ^ 2 := by positivity
    calc Real.log N ≤ N ^ (2 * d) / (2 * d) := h
      _ = (N ^ d) ^ 2 * (1 / (2 * d)) := by rw [deriv_coeff_nat_deg_le_lem_6]; ring
      _ ≤ (N ^ d) ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hK2 h_tot_deg_le_hyp_6
      _ = (K * N ^ d) ^ 2 := by ring
  have h_sqrt_hyp_20 : Real.sqrt (Real.log N) ≤ K * N ^ d := by
    calc Real.sqrt (Real.log N) ≤ Real.sqrt ((K * N ^ d) ^ 2) := Real.sqrt_le_sqrt hle
      _ = K * N ^ d := Real.sqrt_sq (by positivity)
  rw [le_div_iff₀ hsq]
  calc (T.card : ℝ) * Real.sqrt (Real.log N) ≤ (A * N ^ (1 - d)) * (K * N ^ d) :=
        mul_le_mul hcard h_sqrt_hyp_20 hsq.le (mul_nonneg hA (Real.rpow_nonneg val_fld_4070.le _))
    _ = A * K * (N ^ (1 - d) * N ^ d) := by ring
    _ = A * K * N := by rw [← Real.rpow_add val_fld_4070]; norm_num

end PolynomialRingsNs1994

open PolynomialRingsNs1994 in
theorem abs_eq_lem_102 : IsPolynomialRingsEqPred318 := by
  intro h_log_hyp_276 hW h_step_hyp_40454 h_mem_hyp_3310 f hf
  rcases hW f with hS | hSp
  · exact polynomial_rings_prop_lem_1938 h_step_hyp_40454 f hf hS
  · unfold WittSubspaceNs904 at hSp
    rcases hSp with hL | hT | ⟨-, hnB⟩
    · exact h_mem_hyp_3310 f (h_log_hyp_276 f Set.univ hL hf)
    · exact h_mem_hyp_3310 f hT
    · exfalso
      apply hnB
      obtain ⟨b, hb⟩ := hf
      exact ⟨1, b, one_pos, fun z _ _ _ => hb ⟨z, rfl⟩⟩

end Arithmetic2.Deduction.BinaryValues

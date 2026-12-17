import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7

open scoped NNReal BigOperators
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private theorem aux_lem_6776 {g : Nat.Primes → ℝ} {X : ℝ} (h : aux_sym_2669 g X) {k : ℝ}
    (hk : 0 ≤ k) : aux_sym_2669 (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem aux_lem_11907 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : aux_sym_2669 g X) (hX : X ≤ X') :
    aux_sym_2669 g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem aux_sym_6893 : auxDef_4231 := by
  intro mk A n S y y' hy hy'
  obtain ⟨aux_sym_10730, ly, aux_sym_2073⟩ := hy
  obtain ⟨h_step_11047, h_step_46300, h_step_25515⟩ := hy'
  have hc := S.aux_sym_8186.nonneg
  have hR : (1 : ℝ) ≤ S.aux_sym_4644 := by exact_mod_cast S.one_le
  have hη := S.fld_2681
  obtain ⟨hcol, hdist, hip⟩ := S.aux_sym_8186.box.box y y' S.aux_sym_4644 S.one_le aux_sym_10730 h_step_11047 ly h_step_46300
  have aux_sym_1531 := A.aux_sym_3481 aux_sym_10730
  have h_step_49183 := A.aux_sym_3481 h_step_11047
  have h_step_41554 := A.aux_sym_3481 (aux_sym_10730.box h_step_11047)
  have aux_sym_5417 : Real.log (2 * S.aux_sym_4644) ≤ 2 * S.aux_sym_4644 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have aux_sym_6613 : S.c₀ * S.aux_sym_4644 * Real.log (2 * S.aux_sym_4644) ≤ S.aux_sym_9945 := by
    calc S.c₀ * S.aux_sym_4644 * Real.log (2 * S.aux_sym_4644) ≤ S.c₀ * S.aux_sym_4644 * (2 * S.aux_sym_4644) := by gcongr
      _ = S.aux_sym_9945 := by rw [AuxNs218.aux_sym_9945]; ring
  have h_step_2539 : 0 ≤ S.aux_sym_9945 := by rw [AuxNs218.aux_sym_9945]; positivity
  have hX : aux_sym_2669 (fun ℓ => A.B.aux_sym_139 ℓ y y') (2 * S.aux_sym_9049 + S.aux_sym_9945) := aux_lem_11907 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h_step_21241 : 0 < 8 * (S.aux_sym_4644 : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.aux_sym_4644 : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).fld_937 hdist (aux_lem_6776 hX (k := 8 * S.aux_sym_4644) (by positivity)) h_step_21241
  have m₃ := (mk S).fld_937 hip (aux_lem_6776 hX (k := 4 * S.aux_sym_4644) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.aux_sym_4644 * (2 * S.aux_sym_9049 + S.aux_sym_9945)) / (8 * S.aux_sym_4644 * S.η) =
        2 * (2 * S.aux_sym_9049 + S.aux_sym_9945) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.aux_sym_4644 * (2 * S.aux_sym_9049 + S.aux_sym_9945)) / (4 * S.aux_sym_4644 * S.η) =
        2 * (2 * S.aux_sym_9049 + S.aux_sym_9945) / S.η := by
      field_simp
    rw [e₈, e₄, AuxNs218.aux_sym_5341, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have aux_sym_6778 : S.aux_sym_79 ^ 2 = 8 * (S.aux_sym_4644 : ℝ) * S.η := Real.sq_sqrt h_step_21241.le
    have h_step_35349 : 0 ≤ S.aux_sym_79 := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.auxDef_6224 P y) (y := A.auxDef_6224 P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [aux_sym_10020.aux_sym_6129, AuxStruct6.aux_eq_lem_7953] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') ^ 2 + S.aux_sym_79 ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ h_step_35349]

end aux_sym_5167.aux_sym_10058.AuxNs4887

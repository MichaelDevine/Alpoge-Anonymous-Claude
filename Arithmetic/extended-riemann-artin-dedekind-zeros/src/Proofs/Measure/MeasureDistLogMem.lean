module

public import Proofs.Finset.LogFinsetSumLe12
import Proofs.Polynomial.PolyMatrixDet40
import Proofs.Measure.MeasureIntegralMatrixEq7
import Proofs.Measure.MeasureIntegrableIntegralLe42

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2280
open aux_sym_10020 aux_sym_279 aux_sym_10033
variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}

theorem finset_sum_lem_16 (hp : IsCoprime p.1 p.2) : d.D (E.aux_sym_228.aux_sym_347 (aux_sym_154 p)) =
    ∑ j ∈ Finset.range (2 * E.aux_sym_5734), -d.deg ((E.aux_sym_228.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) := by
  have h0 := aux_ne_zero_lem_7 ℚ hp
  rw [← d.aux_eq_lem_2290, d.finset_sum_eq_lem_72 (y := E.aux_sym_228.aux_sym_347 (aux_sym_154 p)) _ (aux_lem_23634 _ E.fin h0) (E.aux_lem_3719 h0),
    AuxNs6798.finset_sum_eq_lem_166 E.aux_sym_5734 fun a => d.logSumDef_23 (AuxNs3.triv A) ((E.aux_sym_228.aux_sym_347 (aux_sym_154 p)).step a),
    ← Finset.sum_neg_distrib]
  simp only [d.aux_eq_lem_12969]

theorem dist_le_lem_383 (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : aux_sym_22 E P) :
    dist (A.auxDef_6224 P (E.aux_sym_228.aux_sym_347 (aux_sym_154 p))) (E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)) ^ 2 ≤
      4 * E.aux_sym_5734 * ∑ j ∈ Finset.range (2 * E.aux_sym_5734),
        AuxStruct315.aux_decl_247 (A.red P ((E.aux_sym_228.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)))
          ((E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)).step (E.aux_sym_5734 - j)) := by
  set x := A.auxDef_6224 P (E.aux_sym_228.aux_sym_347 (aux_sym_154 p))
  set y := E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)
  have hx : AuxNs3783 x 1 E.aux_sym_5734 := aux_lem_4015 P (aux_iff_lem_984.2 (E.aux_lem_3719 (aux_ne_zero_lem_7 ℚ hp)))
  have hy : AuxNs3783 y 1 E.aux_sym_5734 := aux_eq_lem_6193 E E' ▸ aux_iff_lem_984.2 (E'.1.aux_lem_3719 (aux_ne_zero_lem_7 _ hp))
  have mean : x.aux_sym_181 = y.aux_sym_181 := by
    rw [aux_sym_279.aux_eq_lem_3563, E.sum_eq_lem_765 (p := aux_sym_154 p) (aux_ne_zero_lem_7 ℚ hp),
      E'.1.sum_eq_lem_765 (aux_ne_zero_lem_7 _ hp)]
    simp only [E'.2.2.1, aux_sym_279.aux_eq_lem_3563]
  have int := integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734) (f := fun a => AuxStruct315.rel (x.step a) (y.step a))
    (fun a => by rw [hx.1 a, hy.1 a]) (fun a ha => by
      simp [hx.aux_sym_7862.low a (by linarith), hy.aux_sym_7862.low a (by linarith), AuxStruct315.rel])
    (fun a ha => by
      simp [hx.aux_sym_7862.high a (by linarith), hy.aux_sym_7862.high a (by linarith), AuxStruct315.rel])
  have key := (aux_sym_6440.integral_dist_le_lem_3 hx.aux_sym_7862 hy.aux_sym_7862).1
  simp only [aux_sym_6440.integral_eq_lem_40 mean, int, one_mul, mul_one] at key
  rw [AuxNs6798.finset_sum_eq_lem_166 E.aux_sym_5734 fun a => AuxStruct315.rel (x.step a) (y.step a), ← mul_assoc,
    show (2 : ℝ) * E.aux_sym_5734 * 2 = 4 * E.aux_sym_5734 by ring] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => AuxStruct315.aux_le_lem_4192 _ _) (by positivity))

theorem aux_sym_10940 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.aux_sym_5734 * aux_sym_217 d E C₀ p) ≤ d.aux_sym_4591 C E p := by
  have hS : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.aux_sym_3481 (E.fin v)
  have hh := aux_sym_6339 p
  have hR : 0 ≤ (E.aux_sym_5734 : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log (2 * E.H * (E.aux_sym_5734 + 1)) := by exact_mod_cast Real.log_natCast_nonneg _
  have h_step_39855 : Real.log (2 * E.H * E.aux_sym_5734) ≤ Real.log (2 * E.H * (E.aux_sym_5734 + 1)) := by
    rcases (Nat.zero_le (2 * E.H * E.aux_sym_5734)).eq_or_lt with h | h
    · rw [show (2 * E.H * E.aux_sym_5734 : ℝ) = 0 by exact_mod_cast h.symm, Real.log_zero]; exact hL
    · exact Real.log_le_log (by exact_mod_cast h) (by gcongr; linarith)
  simp only [aux_sym_217, aux_sym_363, AuxNs273.aux_sym_4591]
  nlinarith [mul_le_mul_of_nonneg_left h_step_39855 (by positivity : 0 ≤ C₀ * E.aux_sym_5734 ^ 3 * (2 * E.aux_sym_5734 + 1)),
    mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 2)) hL, mul_nonneg (pow_nonneg hR 3) hL,
    mul_nonneg hR hS, mul_nonneg (pow_nonneg hR 4) hh, mul_nonneg (pow_nonneg hR 3) hh,
    mul_nonneg (pow_nonneg hR 2) hS, mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 4)) hL,
    mul_nonneg (pow_nonneg hR 4) hL, mul_nonneg hR hh, mul_nonneg (pow_nonneg hR 2) hh,
    mul_nonneg (pow_nonneg hR 2) hL, mul_nonneg hR hL, mul_nonneg h₀ hL]

theorem dist_log_le_lem_36 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (aux_sym_9676 : d.logFinsetSumDef_20 C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.aux_sym_228.aux_sym_347 (aux_sym_154 p)) ≤ d.aux_sym_4591 C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.aux_sym_4591 C E p) ∧
      ∀ P (E' : AuxStruct29 (A.res P).M k), E.AuxNs3959 P E' →
        dist (A.auxDef_6224 P (E.aux_sym_228.aux_sym_347 (aux_sym_154 p))) (E'.aux_sym_228.aux_sym_347 (p.1, p.2)) ^ 2 ≤ 4 * E.aux_sym_5734 * err P := by
  let ε (j : ℕ) := if h : j < 2 * E.aux_sym_5734 then (aux_exists_lem_309 d E aux_sym_9676 hp h).choose else 0
  have tr : ∀ j ∈ Finset.range (2 * E.aux_sym_5734), AuxNs2630 d ((E.aux_sym_228.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j))
      (fun P (E' : aux_sym_22 E P) => (E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)).step (E.aux_sym_5734 - j)) (ε j) (aux_sym_217 d E C₀ p) :=
    fun j hj => by
      rw [Finset.mem_range] at hj; simpa [ε, hj] using (aux_exists_lem_309 d E aux_sym_9676 hp hj).choose_spec
  have total := aux_sym_10940 d E h₀ hC p
  have count : ∑ _j ∈ Finset.range (2 * E.aux_sym_5734), aux_sym_217 d E C₀ p = 2 * E.aux_sym_5734 * aux_sym_217 d E C₀ p := by simp
  have hD : d.D (E.aux_sym_228.aux_sym_347 (aux_sym_154 p)) ≤ 2 * E.aux_sym_5734 * aux_sym_217 d E C₀ p :=
    finset_sum_lem_16 d E hp ▸ count ▸ Finset.sum_le_sum fun j hj => (tr j hj).aux_le_lem_6221
  have h_step_19176 : 0 ≤ d.D (E.aux_sym_228.aux_sym_347 (aux_sym_154 p)) := d.aux_sym_3481 (aux_lem_23634 _ E.fin (aux_ne_zero_lem_7 ℚ hp))
  refine ⟨by linarith, fun P => 2 * ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (tr j hj).nonneg P), fun s => ?_,
    fun P E' h_step_42058 => (dist_le_lem_383 E hp ⟨E', h_step_42058⟩).trans ?_⟩
  · calc _ = 2 * ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ∑ P ∈ s, ε j P * Real.log P := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ ≤ _ := by linarith [(Finset.sum_le_sum fun j hj => (tr j hj).aux_lem_504 s).trans_eq count]
  · simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left ((tr j hj).aux_sym_3679 P ⟨E', h_step_42058⟩) (by positivity)

end AuxNs2280
end aux_sym_4249

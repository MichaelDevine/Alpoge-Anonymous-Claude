module

public import Proofs.Finset.LogFinsetSumLe
import Proofs.Polynomial.PolyMatrixDet7
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.Measure.MeasureIntegrableIntegralLe8

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2280
open aux_sym_10020 aux_sym_279 aux_sym_10033
variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}

theorem finset_sum_lem_16 (hp : IsCoprime p.1 p.2) :
    d.D (E.aux_sym_228.aux_sym_347 (aux_sym_154 p)) = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), -d.deg ((E.aux_sym_228.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) := by
  have ne := aux_ne_zero_lem_7 ℚ hp
  have sum := d.finset_sum_eq_lem_72 (AuxNs3.triv A) (aux_lem_23634 E.toAuxStruct29 E.fin ne) (E.aux_lem_3719 ne)
  simp only [d.aux_eq_lem_2290, d.aux_eq_lem_12969] at sum
  rw [Finset.sum_neg_distrib, ← AuxNs6798.finset_sum_eq_lem_166 _ fun a => d.deg ((E.aux_sym_228.aux_sym_347 (aux_sym_154 p)).step a)]
  exact sum

theorem dist_le_lem_383 (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : aux_sym_22 E P) :
    dist (A.auxDef_6224 P (E.aux_sym_228.aux_sym_347 (aux_sym_154 p))) (E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)) ^ 2 ≤ 4 * E.aux_sym_5734 * ∑ j ∈ Finset.range (2 * E.aux_sym_5734),
      AuxStruct315.aux_decl_247 (A.red P ((E.aux_sym_228.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j))) ((E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)).step (E.aux_sym_5734 - j)) := by
  have ne : aux_sym_154 p ≠ 0 := aux_ne_zero_lem_7 ℚ hp
  have ne' := aux_ne_zero_lem_7 (aux_sym_7243 P) hp
  have hx : AuxNs3783 (A.auxDef_6224 P (E.aux_sym_228.aux_sym_347 (aux_sym_154 p))) 1 E.aux_sym_5734 := aux_lem_4015 P (aux_iff_lem_984.2 (E.aux_lem_3719 ne))
  have hy : AuxNs3783 (E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)) 1 E.aux_sym_5734 := aux_iff_lem_984.2 (aux_eq_lem_6193 E E' ▸ E'.1.aux_lem_3719 ne')
  have mean : (A.auxDef_6224 P (E.aux_sym_228.aux_sym_347 (aux_sym_154 p))).aux_sym_181 = (E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)).aux_sym_181 := by
    simp only [E.sum_eq_lem_765 ne, E'.1.sum_eq_lem_765 ne', E'.2.2.1, aux_eq_lem_3563]
  have law := (aux_sym_6440.integral_dist_le_lem_3 hx.aux_sym_7862 hy.aux_sym_7862).1
  rw [aux_sym_6440.integral_eq_lem_40 mean, integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734) (fun a => by rw [← hx.1, ← hy.1])
    (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hy.aux_sym_7862.low a (mul_one (E.aux_sym_5734 : ℝ) ▸ ha)]; exact le_top))
    (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hx.2.2 a (mul_one (E.aux_sym_5734 : ℝ) ▸ ha)]; exact bot_le))] at law
  simp only [one_mul, mul_one] at law
  rw [AuxNs6798.finset_sum_eq_lem_166 _ fun a =>
    AuxStruct315.rel ((A.auxDef_6224 P (E.aux_sym_228.aux_sym_347 (aux_sym_154 p))).step a) ((E'.1.aux_sym_228.aux_sym_347 (p.1, p.2)).step a)] at law
  refine (law.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
  exact AuxStruct315.aux_le_lem_4192 _ _

theorem aux_sym_10940 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.aux_sym_5734 * aux_sym_217 d E C₀ p) ≤ d.aux_sym_4591 C E p := by
  have hD : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.aux_sym_3481 (E.fin v)
  have hh := aux_sym_6339 p
  have hL : 0 ≤ Real.log (2 * E.H * (E.aux_sym_5734 + 1)) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (E.aux_sym_5734 + 1))
  rw [AuxNs273.aux_sym_4591, aux_sym_217, aux_sym_363]
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with hR | hR
  · have : 0 ≤ C := by linarith
    simp only [hR, Nat.cast_zero, mul_zero, zero_mul] at hL ⊢
    positivity
  have hH : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 (AuxNs6798.aux_sym_6723 E hR)
  have hR' : (1 : ℝ) ≤ E.aux_sym_5734 := Nat.one_le_cast.2 hR
  have log : Real.log (2 * E.H * E.aux_sym_5734) ≤ Real.log (2 * E.H * (E.aux_sym_5734 + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h_step_18423 : 0 ≤ Real.log (2 * E.H * E.aux_sym_5734) := Real.log_nonneg (by nlinarith)
  generalize ∑ v, d.D (E.z v) = D, Real.log (2 * E.H * E.aux_sym_5734) = L₀, Real.log (2 * E.H * (E.aux_sym_5734 + 1)) = L,
    ht p = h at *
  generalize (E.aux_sym_5734 : ℝ) = R at *
  calc 2 * (2 * R * ((2 * R + 1) * (2 * (D + C₀ * R ^ 2 * L₀)) + (104 * (R + 1) ^ 2 * L + 2 * (R + 1) * h)))
      ≤ 2 * (2 * (R + 1) * ((2 * (R + 1)) * (2 * (D + C₀ * (R + 1) ^ 2 * L)) +
        (104 * ((R + 1) * (R + 1) ^ 2) * L + 2 * ((R + 1) * (R + 1) ^ 2) * h))) := by
        gcongr <;> nlinarith
    _ = (R + 1) ^ 2 * (16 * D + (R + 1) ^ 2 * ((16 * C₀ + 416) * L + 8 * h)) := by ring
    _ ≤ (R + 1) ^ 2 * (C * D + (R + 1) ^ 2 * (C * L + C * h)) := by gcongr <;> linarith
    _ = _ := by ring

theorem dist_log_le_lem_36 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (aux_sym_9676 : d.logFinsetSumDef_20 C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.aux_sym_228.aux_sym_347 (aux_sym_154 p)) ≤ d.aux_sym_4591 C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.aux_sym_4591 C E p) ∧
      ∀ P (E' : AuxStruct29 (A.res P).M k), E.AuxNs3959 P E' →
        dist (A.auxDef_6224 P (E.aux_sym_228.aux_sym_347 (aux_sym_154 p))) (E'.aux_sym_228.aux_sym_347 (p.1, p.2)) ^ 2 ≤ 4 * E.aux_sym_5734 * err P := by
  choose! ε aux_sym_3494 using fun j (hj : j ∈ Finset.range (2 * E.aux_sym_5734)) => aux_exists_lem_309 d E aux_sym_9676 hp (Finset.mem_range.1 hj)
  have total : ∀ {f : ℕ → ℝ}, (∀ j ∈ Finset.range (2 * E.aux_sym_5734), f j ≤ aux_sym_217 d E C₀ p) →
      2 * ∑ j ∈ Finset.range (2 * E.aux_sym_5734), f j ≤ d.aux_sym_4591 C E p := fun {f} hf => by
    have sum := Finset.sum_le_card_nsmul _ _ _ hf
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at sum
    linarith [aux_sym_10940 d E h₀ hC p]
  refine ⟨?_, fun P => 2 * ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (aux_sym_3494 j hj).nonneg P), fun s => ?_,
    fun P E' h => (dist_le_lem_383 E hp ⟨E', h⟩).trans ?_⟩
  · have aux_sym_10228 := total fun j hj => (aux_sym_3494 j hj).aux_le_lem_6221
    rw [← finset_sum_lem_16 d E hp] at aux_sym_10228
    linarith [d.aux_sym_3481 (aux_lem_23634 E.toAuxStruct29 E.fin (show aux_sym_154 p ≠ 0 from aux_ne_zero_lem_7 ℚ hp))]
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact total fun j hj => (aux_sym_3494 j hj).aux_lem_504 s
  · refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Finset.mul_sum ..).symm) (by positivity)
    exact Finset.sum_le_sum fun j hj => (aux_sym_3494 j hj).aux_sym_3679 P ⟨E', h⟩

end AuxNs2280
end aux_sym_4249

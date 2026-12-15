module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

namespace CoreArithmeticNs2652

noncomputable def norm_iff_lem (p : ℤ × ℤ) : EuclideanPlaneR2 := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem inj_eq_lem_538 : Function.Injective norm_iff_lem := by
  intro p q hpq
  have h₀ : ((p.1 : ℝ) + p.2) / 2 = ((q.1 : ℝ) + q.2) / 2 := congrArg (fun z : EuclideanPlaneR2 => z 0) hpq
  have h₁ : ((p.1 : ℝ) - p.2) / 2 = ((q.1 : ℝ) - q.2) / 2 := congrArg (fun z : EuclideanPlaneR2 => z 1) hpq
  have e₁ : (p.1 : ℝ) = q.1 := by linarith
  have e₂ : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂)

theorem tensor_liouville_eq_lem_416 (p q : ℤ × ℤ) :
    dist (norm_iff_lem p) (norm_iff_lem q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [norm_iff_lem, Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem abs_le_lem_106 (p q : ℤ × ℤ) :
    dist (norm_iff_lem p) (norm_iff_lem q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  push_cast
  rw [tensor_liouville_eq_lem_416, Real.sqrt_le_left (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2)]
  nlinarith [mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem tensor_liouville_le_of_abs_lem_2 {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (norm_iff_lem p) (norm_iff_lem q) ≤ m := by
  have h₁' : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans h₁'
  rw [tensor_liouville_eq_lem_416, Real.sqrt_le_left hm]
  linarith [sq_le_sq' (abs_le.1 h₁').1 (abs_le.1 h₁').2, sq_le_sq' (abs_le.1 h₂').1 (abs_le.1 h₂').2]

theorem tensor_liouville_eq_of_abs_lem_4 {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (norm_iff_lem p) (norm_iff_lem q) = m := by
  have h₁' : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [tensor_liouville_eq_lem_416, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), h₁', h₂', add_self_div_two,
    Real.sqrt_sq m.cast_nonneg]

def artinGaloisDef_450 (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem tensor_liouville_le_lem_128 (hh : 0 < h) {t t' : ℤ} (h_ne_hyp_304 : t ≤ t') : artinGaloisDef_450 h s t ≤ artinGaloisDef_450 h s t' :=
  Int.ediv_le_ediv (by positivity) (by omega)

theorem tensor_liouville_le_lem_244 (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ artinGaloisDef_450 h s t :=
  Int.le_ediv_of_mul_le (by positivity) (by nlinarith [Int.natCast_nonneg s])

theorem tensor_liouville_le_lem_154 (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : artinGaloisDef_450 h s t ≤ m := by
  have hs' : (s : ℤ) < h := by exact_mod_cast hs
  have hh : (0 : ℤ) < h := by omega
  exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by nlinarith))

theorem abs_sum_mem_lem_2 (hh : 0 < h) (t : ℤ) : ∑ s ∈ range h, |artinGaloisDef_450 h s t - artinGaloisDef_450 h s (t + 2)| = 1 := by
  have core_arithmetic_exists_lem_630 (s : ℕ) : |artinGaloisDef_450 h s t - artinGaloisDef_450 h s (t + 2)| = artinGaloisDef_450 h (s + 1) t - artinGaloisDef_450 h s t := by
    have e : artinGaloisDef_450 h s (t + 2) = artinGaloisDef_450 h (s + 1) t := by
      unfold artinGaloisDef_450
      congr 1
      push_cast
      ring
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (tensor_liouville_le_lem_128 hh (by omega))), e]
  have hlast : artinGaloisDef_450 h h t = artinGaloisDef_450 h 0 t + 1 := by
    have := Int.add_mul_ediv_right t 1 (show (2 * h : ℤ) ≠ 0 by positivity)
    simpa [artinGaloisDef_450] using this
  rw [sum_congr rfl fun s _ => core_arithmetic_exists_lem_630 s, sum_range_sub fun s => artinGaloisDef_450 h s t, hlast, add_sub_cancel_left]

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (artinGaloisDef_450 h s p.1, artinGaloisDef_450 h s p.2)

def CoreArithmeticNs24 (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem CoreArithmeticNs24.log_sum_eventually_lem (hh : 0 < h) {p q : ℤ × ℤ} (hpq : CoreArithmeticNs24 p q) :
    ∑ s ∈ range h, dist (norm_iff_lem (box h s p)) (norm_iff_lem (box h s q)) ≤ √2 / 2 := by
  have h_eq_hyp_4572 : ∑ s ∈ range h, (|(box h s p).1 - (box h s q).1| + |(box h s p).2 - (box h s q).2|) = 1 := by
    rcases hpq with rfl | rfl <;> simpa [box] using abs_sum_mem_lem_2 hh _
  refine (sum_le_sum fun s _ => abs_le_lem_106 _ _).trans ?_
  rw [← mul_sum, ← Int.cast_sum, h_eq_hyp_4572, Int.cast_one, mul_one]

theorem log_sum_ne_zero_lem (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, CoreArithmeticNs24 (p w) (q w) ∨ CoreArithmeticNs24 (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (norm_iff_lem (box h s (p w))) (norm_iff_lem (box h s (q w))) ≤ √2 / (2 * h) * ∑ w, load w := by
  have h_eq_hyp_8354 (w : W) : ∑ s ∈ range h, dist (norm_iff_lem (box h s (p w))) (norm_iff_lem (box h s (q w))) ≤ √2 / 2 := by
    rcases hpq w with hw | hw
    · exact hw.log_sum_eventually_lem hh
    · simpa only [dist_comm] using hw.log_sum_eventually_lem hh
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have hsum : ∑ s ∈ range h, ∑ w, load w * dist (norm_iff_lem (box h s (p w))) (norm_iff_lem (box h s (q w))) ≤
      ∑ _s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    calc _ = ∑ w, load w * ∑ s ∈ range h, dist (norm_iff_lem (box h s (p w))) (norm_iff_lem (box h s (q w))) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ w, load w * (√2 / 2) := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_eq_hyp_8354 w) (hl w)
      _ = _ := by
          rw [← sum_mul, sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') hsum
  exact ⟨s, mem_range.1 hs, hle⟩

end CoreArithmeticNs2652

end CoreArithmeticNs552

end PlacedTensorLiouville

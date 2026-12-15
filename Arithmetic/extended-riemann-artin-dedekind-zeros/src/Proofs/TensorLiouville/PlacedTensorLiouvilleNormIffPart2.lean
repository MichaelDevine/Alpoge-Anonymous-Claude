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
  have h0 := congrArg (· 0) hpq
  have h1 := congrArg (· 1) hpq
  simp only [norm_iff_lem, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h0 h1
  have e1 : (p.1 : ℝ) = q.1 := by linarith
  have e2 : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

theorem tensor_liouville_eq_lem_416 (p q : ℤ × ℤ) :
    dist (norm_iff_lem p) (norm_iff_lem q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [norm_iff_lem, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Real.dist_eq, sq_abs]
  ring

theorem abs_le_lem_106 (p q : ℤ × ℤ) :
    dist (norm_iff_lem p) (norm_iff_lem q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  rw [tensor_liouville_eq_lem_416, Real.sqrt_le_iff]
  push_cast
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, h2]
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem tensor_liouville_le_of_abs_lem_2 {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (norm_iff_lem p) (norm_iff_lem q) ≤ m := by
  have e1 : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans e1
  rw [tensor_liouville_eq_lem_416, Real.sqrt_le_iff]
  refine ⟨hm, ?_⟩
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_self_le_mul_self (abs_nonneg _) e1, mul_self_le_mul_self (abs_nonneg _) e2]

theorem tensor_liouville_eq_of_abs_lem_4 {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (norm_iff_lem p) (norm_iff_lem q) = m := by
  have e1 : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [tensor_liouville_eq_lem_416, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), e1, e2,
    add_self_div_two, Real.sqrt_sq (Nat.cast_nonneg m)]

def artinGaloisDef_450 (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem tensor_liouville_le_lem_128 (hh : 0 < h) {t t' : ℤ} (h_ne_hyp_304 : t ≤ t') : artinGaloisDef_450 h s t ≤ artinGaloisDef_450 h s t' := by
  unfold artinGaloisDef_450
  exact Int.ediv_le_ediv (by omega) (by omega)

theorem tensor_liouville_le_lem_244 (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ artinGaloisDef_450 h s t := by
  have : (0 : ℤ) ≤ s := by positivity
  exact Int.le_ediv_of_mul_le (by omega) (by linarith)

theorem tensor_liouville_le_lem_154 (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : artinGaloisDef_450 h s t ≤ m := by
  have : (s : ℤ) < h := by exact_mod_cast hs
  exact Int.lt_add_one_iff.mp
    (Int.ediv_lt_of_lt_mul (by omega) (show t + 2 * s < (m + 1) * (2 * h) by linarith))

theorem abs_sum_mem_lem_2 (hh : 0 < h) (t : ℤ) :
    ∑ s ∈ range h, |artinGaloisDef_450 h s t - artinGaloisDef_450 h s (t + 2)| = 1 := by
  have e : ∀ s, artinGaloisDef_450 h s (t + 2) = artinGaloisDef_450 h (s + 1) t := fun s => by
    unfold artinGaloisDef_450; congr 1; push_cast; ring
  have mono : ∀ s, artinGaloisDef_450 h s t ≤ artinGaloisDef_450 h (s + 1) t := fun s =>
    Int.ediv_le_ediv (by omega) (by push_cast; omega)
  rw [Finset.sum_congr rfl fun s _ => by
    rw [e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mono s))]]
  refine (Finset.sum_range_sub (fun s => artinGaloisDef_450 h s t) h).trans ?_
  show artinGaloisDef_450 h h t - artinGaloisDef_450 h 0 t = 1
  unfold artinGaloisDef_450
  rw [show t + 2 * (h : ℤ) = t + 1 * (2 * h) by ring, Int.add_mul_ediv_right _ _ (by omega)]
  simp

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (artinGaloisDef_450 h s p.1, artinGaloisDef_450 h s p.2)

def CoreArithmeticNs24 (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem CoreArithmeticNs24.log_sum_eventually_lem (hh : 0 < h) {p q : ℤ × ℤ} (hpq : CoreArithmeticNs24 p q) :
    ∑ s ∈ range h, dist (norm_iff_lem (box h s p)) (norm_iff_lem (box h s q)) ≤ √2 / 2 := by
  refine (Finset.sum_le_sum fun s _ => abs_le_lem_106 _ _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Int.cast_sum, Finset.sum_add_distrib]
  rcases hpq with rfl | rfl <;> simp [box, abs_sum_mem_lem_2 hh]

theorem log_sum_ne_zero_lem (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, CoreArithmeticNs24 (p w) (q w) ∨ CoreArithmeticNs24 (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (norm_iff_lem (box h s (p w))) (norm_iff_lem (box h s (q w)))
      ≤ √2 / (2 * h) * ∑ w, load w := by
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have key : ∑ s ∈ range h, ∑ w, load w * dist (norm_iff_lem (box h s (p w))) (norm_iff_lem (box h s (q w)))
      ≤ ∑ s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    rw [Finset.sum_comm, Finset.sum_const, card_range, nsmul_eq_mul]
    calc _ ≤ ∑ w, load w * (√2 / 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hl w)
          rcases hpq w with h' | h'
          · exact h'.log_sum_eventually_lem hh
          · simpa only [dist_comm] using h'.log_sum_eventually_lem hh
      _ = h * (√2 / (2 * h) * ∑ w, load w) := by rw [← Finset.sum_mul]; field_simp
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') key
  exact ⟨s, mem_range.1 hs, hle⟩

end CoreArithmeticNs2652

end CoreArithmeticNs552

end PlacedTensorLiouville

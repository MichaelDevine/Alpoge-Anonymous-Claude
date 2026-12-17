module

public import Proofs.Topology.FilterDistFinset2

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051

namespace AuxNs4540

noncomputable def aux_sym_195 (p : ℤ × ℤ) : AuxNs119 := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem aux_injective_lem_382 : Function.Injective aux_sym_195 := by
  intro p q hpq
  have h₀ : ((p.1 : ℝ) + p.2) / 2 = ((q.1 : ℝ) + q.2) / 2 := congrArg (fun z : AuxNs119 => z 0) hpq
  have h₁ : ((p.1 : ℝ) - p.2) / 2 = ((q.1 : ℝ) - q.2) / 2 := congrArg (fun z : AuxNs119 => z 1) hpq
  have e₁ : (p.1 : ℝ) = q.1 := by linarith
  have e₂ : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂)

theorem dist_eq_lem_64 (p q : ℤ × ℤ) :
    dist (aux_sym_195 p) (aux_sym_195 q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [aux_sym_195, Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem dist_le_lem_20 (p q : ℤ × ℤ) :
    dist (aux_sym_195 p) (aux_sym_195 q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  push_cast
  rw [dist_eq_lem_64, Real.sqrt_le_left (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2)]
  nlinarith [mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem dist_le_lem_224 {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (aux_sym_195 p) (aux_sym_195 q) ≤ m := by
  have h₁' : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans h₁'
  rw [dist_eq_lem_64, Real.sqrt_le_left hm]
  linarith [sq_le_sq' (abs_le.1 h₁').1 (abs_le.1 h₁').2, sq_le_sq' (abs_le.1 h₂').1 (abs_le.1 h₂').2]

theorem dist_eq_lem_75 {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (aux_sym_195 p) (aux_sym_195 q) = m := by
  have h₁' : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [dist_eq_lem_64, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), h₁', h₂', add_self_div_two,
    Real.sqrt_sq m.cast_nonneg]

def aux_sym_2944 (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem aux_lem_14344 (hh : 0 < h) {t t' : ℤ} (h_step_36891 : t ≤ t') : aux_sym_2944 h s t ≤ aux_sym_2944 h s t' :=
  Int.ediv_le_ediv (by positivity) (by omega)

theorem aux_le_lem_9299 (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ aux_sym_2944 h s t :=
  Int.le_ediv_of_mul_le (by positivity) (by nlinarith [Int.natCast_nonneg s])

theorem aux_le_lem_5688 (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : aux_sym_2944 h s t ≤ m := by
  have hs' : (s : ℤ) < h := by exact_mod_cast hs
  have hh : (0 : ℤ) < h := by omega
  exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by nlinarith))

theorem aux_sym_1730 (hh : 0 < h) (t : ℤ) : ∑ s ∈ range h, |aux_sym_2944 h s t - aux_sym_2944 h s (t + 2)| = 1 := by
  have aux_sym_5024 (s : ℕ) : |aux_sym_2944 h s t - aux_sym_2944 h s (t + 2)| = aux_sym_2944 h (s + 1) t - aux_sym_2944 h s t := by
    have e : aux_sym_2944 h s (t + 2) = aux_sym_2944 h (s + 1) t := by
      unfold aux_sym_2944
      congr 1
      push_cast
      ring
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (aux_lem_14344 hh (by omega))), e]
  have hlast : aux_sym_2944 h h t = aux_sym_2944 h 0 t + 1 := by
    have := Int.add_mul_ediv_right t 1 (show (2 * h : ℤ) ≠ 0 by positivity)
    simpa [aux_sym_2944] using this
  rw [sum_congr rfl fun s _ => aux_sym_5024 s, sum_range_sub fun s => aux_sym_2944 h s t, hlast, add_sub_cancel_left]

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (aux_sym_2944 h s p.1, aux_sym_2944 h s p.2)

def AuxNs57 (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem AuxNs57.dist_sum_le_lem (hh : 0 < h) {p q : ℤ × ℤ} (hpq : AuxNs57 p q) :
    ∑ s ∈ range h, dist (aux_sym_195 (box h s p)) (aux_sym_195 (box h s q)) ≤ √2 / 2 := by
  have h_step_26491 : ∑ s ∈ range h, (|(box h s p).1 - (box h s q).1| + |(box h s p).2 - (box h s q).2|) = 1 := by
    rcases hpq with rfl | rfl <;> simpa [box] using aux_sym_1730 hh _
  refine (sum_le_sum fun s _ => dist_le_lem_20 _ _).trans ?_
  rw [← mul_sum, ← Int.cast_sum, h_step_26491, Int.cast_one, mul_one]

theorem aux_lem_3381 (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, AuxNs57 (p w) (q w) ∨ AuxNs57 (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (aux_sym_195 (box h s (p w))) (aux_sym_195 (box h s (q w))) ≤ √2 / (2 * h) * ∑ w, load w := by
  have h_step_47938 (w : W) : ∑ s ∈ range h, dist (aux_sym_195 (box h s (p w))) (aux_sym_195 (box h s (q w))) ≤ √2 / 2 := by
    rcases hpq w with hw | hw
    · exact hw.dist_sum_le_lem hh
    · simpa only [dist_comm] using hw.dist_sum_le_lem hh
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have hsum : ∑ s ∈ range h, ∑ w, load w * dist (aux_sym_195 (box h s (p w))) (aux_sym_195 (box h s (q w))) ≤
      ∑ _s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    calc _ = ∑ w, load w * ∑ s ∈ range h, dist (aux_sym_195 (box h s (p w))) (aux_sym_195 (box h s (q w))) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ w, load w * (√2 / 2) := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_step_47938 w) (hl w)
      _ = _ := by
          rw [← sum_mul, sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') hsum
  exact ⟨s, mem_range.1 hs, hle⟩

end AuxNs4540

end AuxNs1051

end aux_sym_4249

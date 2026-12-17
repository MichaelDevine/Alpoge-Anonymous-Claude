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
  have h0 := congrArg (· 0) hpq
  have h1 := congrArg (· 1) hpq
  simp only [aux_sym_195, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h0 h1
  have e1 : (p.1 : ℝ) = q.1 := by linarith
  have e2 : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

theorem dist_eq_lem_64 (p q : ℤ × ℤ) :
    dist (aux_sym_195 p) (aux_sym_195 q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [aux_sym_195, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Real.dist_eq, sq_abs]
  ring

theorem dist_le_lem_20 (p q : ℤ × ℤ) :
    dist (aux_sym_195 p) (aux_sym_195 q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  rw [dist_eq_lem_64, Real.sqrt_le_iff]
  push_cast
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, h2]
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem dist_le_lem_224 {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (aux_sym_195 p) (aux_sym_195 q) ≤ m := by
  have e1 : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans e1
  rw [dist_eq_lem_64, Real.sqrt_le_iff]
  refine ⟨hm, ?_⟩
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_self_le_mul_self (abs_nonneg _) e1, mul_self_le_mul_self (abs_nonneg _) e2]

theorem dist_eq_lem_75 {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (aux_sym_195 p) (aux_sym_195 q) = m := by
  have e1 : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [dist_eq_lem_64, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), e1, e2,
    add_self_div_two, Real.sqrt_sq (Nat.cast_nonneg m)]

def aux_sym_2944 (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem aux_lem_14344 (hh : 0 < h) {t t' : ℤ} (h_step_36891 : t ≤ t') : aux_sym_2944 h s t ≤ aux_sym_2944 h s t' := by
  unfold aux_sym_2944
  exact Int.ediv_le_ediv (by omega) (by omega)

theorem aux_le_lem_9299 (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ aux_sym_2944 h s t := by
  have : (0 : ℤ) ≤ s := by positivity
  exact Int.le_ediv_of_mul_le (by omega) (by linarith)

theorem aux_le_lem_5688 (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : aux_sym_2944 h s t ≤ m := by
  have : (s : ℤ) < h := by exact_mod_cast hs
  exact Int.lt_add_one_iff.mp
    (Int.ediv_lt_of_lt_mul (by omega) (show t + 2 * s < (m + 1) * (2 * h) by linarith))

theorem aux_sym_1730 (hh : 0 < h) (t : ℤ) :
    ∑ s ∈ range h, |aux_sym_2944 h s t - aux_sym_2944 h s (t + 2)| = 1 := by
  have e : ∀ s, aux_sym_2944 h s (t + 2) = aux_sym_2944 h (s + 1) t := fun s => by
    unfold aux_sym_2944; congr 1; push_cast; ring
  have mono : ∀ s, aux_sym_2944 h s t ≤ aux_sym_2944 h (s + 1) t := fun s =>
    Int.ediv_le_ediv (by omega) (by push_cast; omega)
  rw [Finset.sum_congr rfl fun s _ => by
    rw [e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mono s))]]
  refine (Finset.sum_range_sub (fun s => aux_sym_2944 h s t) h).trans ?_
  show aux_sym_2944 h h t - aux_sym_2944 h 0 t = 1
  unfold aux_sym_2944
  rw [show t + 2 * (h : ℤ) = t + 1 * (2 * h) by ring, Int.add_mul_ediv_right _ _ (by omega)]
  simp

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (aux_sym_2944 h s p.1, aux_sym_2944 h s p.2)

def AuxNs57 (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem AuxNs57.dist_sum_le_lem (hh : 0 < h) {p q : ℤ × ℤ} (hpq : AuxNs57 p q) :
    ∑ s ∈ range h, dist (aux_sym_195 (box h s p)) (aux_sym_195 (box h s q)) ≤ √2 / 2 := by
  refine (Finset.sum_le_sum fun s _ => dist_le_lem_20 _ _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Int.cast_sum, Finset.sum_add_distrib]
  rcases hpq with rfl | rfl <;> simp [box, aux_sym_1730 hh]

theorem aux_lem_3381 (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, AuxNs57 (p w) (q w) ∨ AuxNs57 (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (aux_sym_195 (box h s (p w))) (aux_sym_195 (box h s (q w)))
      ≤ √2 / (2 * h) * ∑ w, load w := by
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have key : ∑ s ∈ range h, ∑ w, load w * dist (aux_sym_195 (box h s (p w))) (aux_sym_195 (box h s (q w)))
      ≤ ∑ s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    rw [Finset.sum_comm, Finset.sum_const, card_range, nsmul_eq_mul]
    calc _ ≤ ∑ w, load w * (√2 / 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hl w)
          rcases hpq w with h' | h'
          · exact h'.dist_sum_le_lem hh
          · simpa only [dist_comm] using h'.dist_sum_le_lem hh
      _ = h * (√2 / (2 * h) * ∑ w, load w) := by rw [← Finset.sum_mul]; field_simp
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') key
  exact ⟨s, mem_range.1 hs, hle⟩

end AuxNs4540

end AuxNs1051

end aux_sym_4249

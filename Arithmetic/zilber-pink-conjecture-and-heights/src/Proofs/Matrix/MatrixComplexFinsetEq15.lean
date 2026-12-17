import Proofs.Matrix.MatrixComplexAnalyticLe
import Proofs.MvPolynomial.MvpolyMatrixComplex74

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace AuxNs893.C.AuxNs3713
open aux_sym_9078 aux_sym_3620 aux_sym_3620.AuxNs931 Matrix Complex Finset
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184)
variable {g : ℕ}

theorem aux_eq_lem_13595 {p : aux_sym_3628 g} (h : p.IsSymm) : sym (aux_sym_1184 p) = p := Matrix.ext fun i j =>
  (le_total i j).elim (fun l => aux_lem_19690 _ l) fun l => (aux_eq_lem_7464 _ i j).trans ((aux_lem_19690 _ l).trans (h.apply i j))

theorem eq_of_complex_lem_12 (τ : complexDef_360 g) (z : Fin g → ℂ) (w : ℂ) : sym (aux_sym_4565 τ z w) = of fun i j =>
    Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i :=
  aux_eq_lem_13595 (IsSymm.ext fun i j => by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact aux_eq_lem_7464 _ _ _)

theorem aux_sym_7063 : AuxNs3713 := by
  intro g τ z w α
  have e : sym (aux_sym_4565 τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (aux_sym_4565 τ z w) i.castSucc (Fin.last g) = z i ∧
      sym (aux_sym_4565 τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (aux_sym_4565 τ z w) i.castSucc j.castSucc = sym τ i j := by
    simp only [eq_of_complex_lem_12, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, implies_true, and_self]
  refine ⟨e, ?_⟩
  rintro ⟨-, s2, ν, d, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ h1 h2 h3 h4 h5
  have u : AuxNs882 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have aux_sym_3129 : ∀ i j, (sym τ i j).im = aux_sym_7256 ν d i j := fun i j => (congrFun₂ a7 i j).trans (eq_of_matrix_lem_559 ν d i j)
  have aux_sym_2778 : (sym τ).map im = of (aux_sym_7256 ν d) := Matrix.ext aux_sym_3129
  have aux_sym_6713 : (0 : ℝ) ≤ g := g.cast_nonneg
  have aux_sym_8407 : ∀ i, |α i| ≤ 1 := fun i => by nlinarith [h3 i, abs_nonneg (α i)]
  have q : α ⬝ᵥ of (aux_sym_7256 ν d) *ᵥ α ≤ ∑ i, ∑ j, |aux_sym_6666 τ i j| := by
    simp only [dotProduct, mulVec, of_apply, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, aux_sym_6666, aux_sym_3129]
    exact (mul_le_of_le_one_left (by positivity) (aux_sym_8407 i)).trans (mul_le_of_le_one_right (abs_nonneg _) (aux_sym_8407 j))
  have S0 : 0 ≤ ∑ i, ∑ j, |aux_sym_6666 τ i j| := by positivity
  have aux_sym_8429 : ∀ i, d i ≤ ∑ i, ∑ j, |aux_sym_6666 τ i j| := fun i => (aux_le_lem_8909 u aux_sym_6438 i).trans ((aux_sym_3129 i i).ge.trans ((le_abs_self _).trans
    ((single_le_sum (f := fun j => |aux_sym_6666 τ i j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun i => ∑ j, |aux_sym_6666 τ i j|) (fun _ _ => by positivity) (mem_univ i)))))
  have c : ∀ i, (z i).im = ∑ k, d k * ν k i * ∑ j, ν k j * α j := fun i => by
    rw [show (z i).im = _ from congrFun h4 i, aux_sym_2778]
    simp only [mulVec, dotProduct, of_apply, aux_sym_7256, sum_mul, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _)
  replace q := (aux_sym_198 (ν := ν) (d := d) α).ge.trans q
  refine ⟨IsSymm.ext fun i j => aux_eq_lem_7464 _ _ _, fun i j => ?_,
    of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i => Fin.lastCases (∑ j, ν i j * α j) (ν i) j) i,
    fun i => Fin.lastCases (w.im - ∑ k, d k * (∑ j, ν k j * α j) ^ 2) d i, fun i => ?_, fun i j l => ?_, fun i j l => ?_,
    fun i => ?_, fun i j l => ?_, fun i l => ?_, Matrix.ext fun i j => ?_⟩
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only [e.1, e.2]
    exacts [h2, h1 _, h1 _, s2 _ _]
  · induction i using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, a1]
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [absurd l (lt_irrefl _), absurd l (Fin.le_last _).not_gt, a2 _ _ l]
  · induction i using Fin.lastCases with
    | last => exact absurd l (Fin.le_last _).not_gt
    | cast i =>
    induction j using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine (sum_le_of_finset_lem_57 univ (η := 3 / 4 / (g + 1)) (by positivity) fun k _ => (abs_mul _ _).trans_le
        ((mul_le_of_le_one_left (abs_nonneg _) (u.le _ _)).trans ((le_div_iff₀' (by positivity)).2 (h3 k)))).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    · exact a3 _ _ l
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, aux_sym_6438 _]
  · induction i using Fin.lastCases with
    | last => exact absurd j.2 (by rw [← l, Fin.val_last]; exact lt_irrefl _)
    | cast i =>
    induction j using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith [aux_sym_8429 i], aux_sym_6135 _ _ l]
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, aux_sym_1912 _ l]
  · refine (map_apply ..).trans (Eq.trans ?_ ((eq_of_matrix_lem_559 _ _ i j).trans (Fin.sum_univ_castSucc _)).symm)
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [e.1, e.2, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, mul_zero, zero_mul, add_zero]
    · simp only [sq, mul_assoc, add_sub_cancel]
    · exact (c _).trans (sum_congr rfl fun _ _ => mul_right_comm _ _ _)
    · exact c _
    · exact aux_sym_3129 _ _

end AuxNs893.C.AuxNs3713

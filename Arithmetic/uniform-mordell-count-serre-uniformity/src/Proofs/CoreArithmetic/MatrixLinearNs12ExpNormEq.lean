module
public import Proofs.CoreArithmetic.MatrixLinearNs12SumZmod6

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Real UpperHalfPlane Corollaries
open scoped Classical

namespace CoreArithmeticNs2706

lemma exp_norm_eq_lem_48 (p : ℕ) (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      exp (-(2 * π * τ.im / (48 * p)) * (m : ℝ) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h : 2 * π * Complex.I * τ * m ^ 2 / (48 * p) =
      ((2 * π * (m : ℝ) ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul]
  simp [UpperHalfPlane.coe_im]
  ring

lemma exp_eq_lem_62 {β : ℝ} (hβ : 0 < β) :
    Summable fun m : ℤ => exp (-β * (m : ℝ) ^ 2) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := β / π) (div_pos hβ pi_pos) 0
  refine h.congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  congr 1
  field_simp

end CoreArithmeticNs2706

open CoreArithmeticNs2706 in
theorem core_arithmetic_eq_lem_24306 : CoreArithmeticNs2706 := by
  intro p _ c τ
  set β : ℝ := 2 * π * τ.im / (48 * p) with h_step_hyp_31898
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hβ : 0 < β := by
    rw [h_step_hyp_31898]; exact div_pos (by have := τ.im_pos; positivity) (by positivity)
  set g : ℤ → ℝ := fun m => exp (-β * (m : ℝ) ^ 2) with hg
  have hgs : Summable g := exp_eq_lem_62 hβ
  set F : ZMod p → ℤ → ℝ := fun x m =>
    if (m : ZMod 48) = c ∧ (m : ZMod p) = x then g m else 0 with hF
  have hFs : ∀ x, Summable (F x) := fun x =>
    Summable.of_nonneg_of_le (fun m => by simp only [hF]; split_ifs <;> positivity)
      (fun m => by simp only [hF]; split_ifs <;> simp [hg, (exp_pos _).le]) hgs
  have core_arithmetic_prop_lem_2390 : ∀ x : ZMod p, ‖primeSumZmodDef_4 c τ x‖ ≤ ∑' m, F x m := by
    intro x
    unfold primeSumZmodDef_4
    have hn : (fun m : ℤ => ‖if (m : ZMod 48) = c ∧ (m : ZMod p) = x then
        Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖) = F x := by
      funext m; simp only [hF, hg, h_step_hyp_31898]; split_ifs <;> simp [exp_norm_eq_lem_48]
    rw [← hn]
    exact norm_tsum_le_tsum_norm (hn ▸ hFs x)
  have core_arithmetic_prop_lem_2588 : ∑ x : ZMod p, ∑' m, F x m = ∑' m : ℤ, if (m : ZMod 48) = c then g m else 0 := by
    rw [← Summable.tsum_finsetSum (fun x _ => hFs x)]
    congr 1; funext m
    simp only [hF]
    split_ifs with h
    · simp [h]
    · simp [h]
  have step3 : (∑' m : ℤ, if (m : ZMod 48) = c then g m else 0) = sumZmodDef_6 c β := by
    unfold sumZmodDef_6
    have hinj : Function.Injective fun k : ℤ => (c.val : ℤ) + 48 * k := by
      intro a b h; simpa using h
    rw [← hinj.tsum_eq]
    · congr 1; funext k
      have : (((c.val : ℤ) + 48 * k : ℤ) : ZMod 48) = c := by
        push_cast
        rw [show (48 : ZMod 48) = 0 by decide, zero_mul, add_zero, ZMod.natCast_zmod_val]
      simp only [this, ite_true, hg]; push_cast; ring_nf
    · intro m hm
      have matrix_eq_lem_588 : (m : ZMod 48) = c := by
        by_contra h; exact hm (by simp [h])
      have hd : ((48 : ℕ) : ℤ) ∣ m - c.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [matrix_eq_lem_588, ZMod.natCast_zmod_val, sub_self]
      obtain ⟨k, hk⟩ := hd
      exact ⟨k, by simp only; omega⟩
  calc ∑ x : ZMod p, ‖primeSumZmodDef_4 c τ x‖ ≤ ∑ x : ZMod p, ∑' m, F x m :=
        Finset.sum_le_sum fun x _ => core_arithmetic_prop_lem_2390 x
    _ = sumZmodDef_6 c β := by rw [core_arithmetic_prop_lem_2588, step3]

end Arithmetic2.Variants.MatrixLinearNs12

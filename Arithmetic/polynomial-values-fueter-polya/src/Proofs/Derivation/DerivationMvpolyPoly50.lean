module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs2583
open MvPolynomial
open scoped Polynomial

def aux_sym_215 (x y α β : ℝ) : Fin 2 → ℝ[X] :=
  ![Polynomial.C x + Polynomial.C α * Polynomial.X, Polynomial.C y + Polynomial.C β * Polynomial.X]

def mvpolyDef_88 (α β : ℝ) : Module.End ℝ (MvPolynomial (Fin 2) ℝ) :=
  α • (pderiv 0 : Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)).toLinearMap +
    β • (pderiv 1 : Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)).toLinearMap

theorem poly_aeval_of_mvpoly_lem_8 (x y α β : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    Polynomial.derivative (aeval (aux_sym_215 x y α β) p) = aeval (aux_sym_215 x y α β) (mvpolyDef_88 α β p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvpolyDef_88]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.derivative_mul, hp]
    fin_cases n <;>
      simp [mvpolyDef_88, aux_sym_215, Polynomial.smul_eq_C_mul] <;> ring

theorem poly_aeval_of_mvpoly_lem_12 (x y α β : ℝ) (p : MvPolynomial (Fin 2) ℝ) (m : ℕ) :
    Polynomial.derivative^[m] (aeval (aux_sym_215 x y α β) p) =
      aeval (aux_sym_215 x y α β) ((mvpolyDef_88 α β ^ m) p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, poly_aeval_of_mvpoly_lem_8, pow_succ', Module.End.mul_apply]

theorem mvpoly_eq_lem_114 (p : MvPolynomial (Fin 2) ℝ) :
    pderiv 0 (pderiv 1 p) = pderiv 1 (pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    fin_cases n <;> simp [hp] <;> ring

theorem mvpoly_finset_eq_lem_4 (α β : ℝ) (m : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    (mvpolyDef_88 α β ^ m) p = ∑ j ∈ Finset.range (m + 1),
      (α ^ j * β ^ (m - j) * (m.choose j : ℝ)) • (pderiv 0)^[j] ((pderiv 1)^[m - j] p) := by
  have hc : Commute
      (pderiv 0 : Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)).toLinearMap
      (pderiv 1 : Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)).toLinearMap :=
    LinearMap.ext mvpoly_eq_lem_114
  rw [mvpolyDef_88, ((hc.smul_left α).smul_right β).add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_pow, Module.End.mul_apply, Module.End.natCast_apply, LinearMap.smul_apply,
    map_smul, Module.End.pow_apply, Derivation.coeFn_coe, smul_smul,
    ← Nat.cast_smul_eq_nsmul ℝ]
  ring_nf

theorem aeval_eval_eq_of_mvpoly_lem_69 (x y α β : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    (aeval (aux_sym_215 x y α β) p).eval 0 = eval ![x, y] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    fin_cases n <;> simp [aux_sym_215]

theorem coeff_aeval_le_of_mvpoly_lem (x y α β K P Q V : ℝ) (p : MvPolynomial (Fin 2) ℝ)
    (h : ∀ i j : ℕ,
      |eval ![x, y] ((pderiv 0)^[i] ((pderiv 1)^[j] p))| ≤ K ^ (i + j) * P ^ i * Q ^ j * V)
    (m : ℕ) : |(aeval (aux_sym_215 x y α β) p).coeff m| ≤ (K * (|α| * P + |β| * Q)) ^ m * V := by
  have hc := Polynomial.coeff_iterate_derivative (k := m) (aeval (aux_sym_215 x y α β) p) 0
  rw [zero_add, Nat.descFactorial_self, Polynomial.coeff_zero_eq_eval_zero,
    poly_aeval_of_mvpoly_lem_12, aeval_eval_eq_of_mvpoly_lem_69, mvpoly_finset_eq_lem_4, map_sum,
    nsmul_eq_mul] at hc
  simp only [smul_eval] at hc
  have key : |∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) * (m.choose j : ℝ) *
      eval ![x, y] ((pderiv 0)^[j] ((pderiv 1)^[m - j] p))| ≤
      ∑ j ∈ Finset.range (m + 1), |α| ^ j * |β| ^ (m - j) * (m.choose j : ℝ) *
        (K ^ m * P ^ j * Q ^ (m - j) * V) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hb := h j (m - j)
    rw [Nat.add_sub_cancel' hjm] at hb
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hsum : ∑ j ∈ Finset.range (m + 1), |α| ^ j * |β| ^ (m - j) * (m.choose j : ℝ) *
      (K ^ m * P ^ j * Q ^ (m - j) * V) = (K * (|α| * P + |β| * Q)) ^ m * V := by
    rw [mul_pow, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow]
    ring
  have hm : (1 : ℝ) ≤ (m.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
  calc |(aeval (aux_sym_215 x y α β) p).coeff m|
      ≤ |(m.factorial : ℝ) * (aeval (aux_sym_215 x y α β) p).coeff m| := by
        rw [abs_mul, Nat.abs_cast]; exact le_mul_of_one_le_left (abs_nonneg _) hm
    _ ≤ _ := by rw [← hc]; exact key
    _ = _ := hsum

theorem mvpoly_alg_hom_eq_lem_53 (i : Fin 2) (k : ℕ) (f : aux_sym_3199) :
    (pderiv i)^[k] (map (algebraMap ℚ ℝ) f) = map (algebraMap ℚ ℝ) ((pderiv i)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_map]

theorem mvpoly_alg_hom_lem_6 (f : aux_sym_3199) (z : ℤ × ℤ) (i j : ℕ) :
    eval ![(z.1 : ℝ), (z.2 : ℝ)] ((pderiv 0)^[i] ((pderiv 1)^[j] (map (algebraMap ℚ ℝ) f))) =
      ((val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℚ) : ℝ) := by
  rw [mvpoly_alg_hom_eq_lem_53, mvpoly_alg_hom_eq_lem_53, eval_map, val, ev]
  simp only [eval, coe_eval₂Hom]
  rw [← eq_ratCast (algebraMap ℚ ℝ), eval₂_comp_left, RingHom.comp_id]
  congr 1
  funext k
  fin_cases k <;> simp

end AuxNs2583
end aux_sym_5167.AuxNs288.AuxNs4518

module

public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearNs2256

@[expose] public section

open Polynomial
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
variable {K : Type} [Field K]

abbrev matrix_linear_eq_of_mvpoly_poly_lem_274 : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev threeSiteGhzOrWittVar (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem core_arithmetic_ne_zero_lem_144 (c : K) : matrix_linear_eq_of_mvpoly_poly_lem_274 (X - C c) = threeSiteGhzOrWittVar c := by simp
theorem artin_galois_iff_lem_594 {p : K[X]} (h : p ≠ 0) : matrix_linear_eq_of_mvpoly_poly_lem_274 p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem core_arithmetic_ne_zero_lem_172 (c : K) : threeSiteGhzOrWittVar c ≠ 0 := core_arithmetic_ne_zero_lem_144 c ▸ artin_galois_iff_lem_594 (X_sub_C_ne_zero c)
theorem core_arithmetic_eq_lem_13288 (r : RatFunc K) : matrix_linear_eq_of_mvpoly_poly_lem_274 r.denom * r = matrix_linear_eq_of_mvpoly_poly_lem_274 r.num := by
  have h := artin_galois_iff_lem_594 r.denom_ne_zero
  rw [mul_comm, ← eq_div_iff h, r.num_div_denom]

theorem core_arithmetic_iff_lem_282 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : IsSubmoduleNeZeroPred4 (c : OnePoint K) (matrix_linear_eq_of_mvpoly_poly_lem_274 p / matrix_linear_eq_of_mvpoly_poly_lem_274 q) :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem core_arithmetic_iff_lem_648 {r : RatFunc K} : IsSubmoduleNeZeroPred4 OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem abs_eq_lem_486 {s : OnePoint K} {r r' : RatFunc K} (h : IsSubmoduleNeZeroPred4 s r) (h' : IsSubmoduleNeZeroPred4 s r') : IsSubmoduleNeZeroPred4 s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [core_arithmetic_iff_lem_648] at *
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    rw [RatFunc.intDegree_mul hr hr']; omega
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem abs_eq_lem_1160 {s : OnePoint K} {r r' : RatFunc K} (h : IsSubmoduleNeZeroPred4 s r) (h' : IsSubmoduleNeZeroPred4 s r') : IsSubmoduleNeZeroPred4 s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [core_arithmetic_iff_lem_648] at *
    rcases eq_or_ne r' 0 with rfl | hr'
    · simpa using h
    rcases eq_or_ne (r + r') 0 with h₀ | h₀
    · simp [h₀]
    exact (RatFunc.intDegree_add_le hr' h₀).trans (max_le h h')
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem abs_eq_lem_1290 (s : OnePoint K) (a : K) : IsSubmoduleNeZeroPred4 s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => simp [core_arithmetic_iff_lem_648]
  | coe c => simp [IsSubmoduleNeZeroPred4]

def CoreArithmeticNs16 (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | IsSubmoduleNeZeroPred4 s r}
  mul_mem' := abs_eq_lem_486
  add_mem' := abs_eq_lem_1160
  algebraMap_mem' := abs_eq_lem_1290 s

theorem core_arithmetic_iff_lem_306 {s : OnePoint K} {r : RatFunc K} : r ∈ CoreArithmeticNs16 s ↔ IsSubmoduleNeZeroPred4 s r := Iff.rfl
theorem core_arithmetic_mem_lem_1258 (c : K) (p : K[X]) : matrix_linear_eq_of_mvpoly_poly_lem_274 p ∈ CoreArithmeticNs16 (c : OnePoint K) := by simp [core_arithmetic_iff_lem_306, IsSubmoduleNeZeroPred4]
theorem core_arithmetic_ne_zero_lem_488 (c c' : K) : threeSiteGhzOrWittVar c' ∈ CoreArithmeticNs16 (c : OnePoint K) := core_arithmetic_ne_zero_lem_144 c' ▸ core_arithmetic_mem_lem_1258 c _
theorem core_arithmetic_mem_lem_34 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : matrix_linear_eq_of_mvpoly_poly_lem_274 p / matrix_linear_eq_of_mvpoly_poly_lem_274 q ∈ CoreArithmeticNs16 (c : OnePoint K) :=
  core_arithmetic_iff_lem_282 p hq
theorem convex_measure_mem_lem_6 {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (matrix_linear_eq_of_mvpoly_poly_lem_274 q)⁻¹ ∈ CoreArithmeticNs16 (c : OnePoint K) := by
  simpa using core_arithmetic_mem_lem_34 1 hq
theorem core_arithmetic_mem_lem_42 (c : K) {a : ℤ} (ha : 0 ≤ a) : threeSiteGhzOrWittVar c ^ a ∈ CoreArithmeticNs16 (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (core_arithmetic_ne_zero_lem_488 c c) a

theorem core_arithmetic_eq_lem_23352 (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rcases a with n | n
  · simpa using h n
  · rw [zpow_negSucc, RatFunc.intDegree_inv, h]; rfl

theorem nat_deg_iff_lem_18 (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (matrix_linear_eq_of_mvpoly_poly_lem_274 p / matrix_linear_eq_of_mvpoly_poly_lem_274 q) ∈ CoreArithmeticNs16 (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [core_arithmetic_iff_lem_306, core_arithmetic_iff_lem_648, RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
    (div_ne_zero (artin_galois_iff_lem_594 hp) (artin_galois_iff_lem_594 hq)), RatFunc.intDegree_div (artin_galois_iff_lem_594 hp) (artin_galois_iff_lem_594 hq),
    core_arithmetic_eq_lem_23352, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem core_arithmetic_mem_of_nat_deg_lem_6 (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (matrix_linear_eq_of_mvpoly_poly_lem_274 p / matrix_linear_eq_of_mvpoly_poly_lem_274 q) ∈ CoreArithmeticNs16 (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (nat_deg_iff_lem_18 a hp hq).2 h
theorem core_arithmetic_mem_lem_1054 {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ CoreArithmeticNs16 (OnePoint.infty : OnePoint K) := by
  rwa [core_arithmetic_iff_lem_306, core_arithmetic_iff_lem_648, core_arithmetic_eq_lem_23352]

theorem core_arithmetic_dvd_lem_172 {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ CoreArithmeticNs16 (c : OnePoint K))
    (h : matrix_linear_eq_of_mvpoly_poly_lem_274 p = threeSiteGhzOrWittVar c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hc : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hr (dvd_iff_isRoot.1 hd)).pow_left
  refine hc.dvd_of_dvd_mul_left ⟨r.num, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, map_mul, map_pow, core_arithmetic_ne_zero_lem_144, h, ← core_arithmetic_eq_lem_13288 r]
  ring

theorem core_arithmetic_eq_zero_of_sum_lem_6 {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  have h' := _root_.map_dvd (taylorAlgHom c) h
  simp only [map_pow, map_sum, map_smul, map_sub, taylorAlgHom_apply, taylor_X, taylor_C, add_sub_cancel_right] at h'
  have := X_pow_dvd_iff.1 h' j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section CombinatoricsGraphNs822
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def prodDef_20 : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem core_arithmetic_ne_zero_lem_406 : (prodDef_20 b n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem nat_deg_sum_ne_zero_lem_4 : prodDef_20 b n ≠ 0 := (core_arithmetic_ne_zero_lem_406 b n).ne_zero
theorem nat_deg_sum_ne_zero_lem : (prodDef_20 b n).natDegree = ∑ v, n v := by
  rw [prodDef_20, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp [natDegree_pow]
variable {b}
theorem inj_exists_lem_26 {s : K} (hs : ∀ v, s ≠ b v) : (prodDef_20 b n).eval s ≠ 0 := by
  rw [prodDef_20, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by simp [sub_eq_zero, hs v]
theorem core_arithmetic_ne_zero_of_inj_lem_4 (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ prodDef_20 b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_, (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp [sub_eq_zero, hb.eq_iff, (Finset.ne_of_mem_erase hw).symm]
end CombinatoricsGraphNs822

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs

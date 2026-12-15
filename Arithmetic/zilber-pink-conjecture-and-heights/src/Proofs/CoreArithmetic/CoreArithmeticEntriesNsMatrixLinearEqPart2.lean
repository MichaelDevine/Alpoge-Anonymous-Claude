module
public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearNs2256Part2

@[expose] public section

open Polynomial
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
variable {K : Type} [Field K]

abbrev matrix_linear_eq_of_mvpoly_poly_lem_274 : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev threeSiteGhzOrWittVar (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem core_arithmetic_ne_zero_lem_144 (c : K) : matrix_linear_eq_of_mvpoly_poly_lem_274 (X - C c) = threeSiteGhzOrWittVar c := by simp [matrix_linear_eq_of_mvpoly_poly_lem_274, threeSiteGhzOrWittVar]
theorem artin_galois_iff_lem_594 {p : K[X]} (h : p ≠ 0) : matrix_linear_eq_of_mvpoly_poly_lem_274 p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem core_arithmetic_ne_zero_lem_172 (c : K) : threeSiteGhzOrWittVar c ≠ 0 := core_arithmetic_ne_zero_lem_144 c ▸ artin_galois_iff_lem_594 (X_sub_C_ne_zero c)
theorem core_arithmetic_eq_lem_13288 (r : RatFunc K) : matrix_linear_eq_of_mvpoly_poly_lem_274 r.denom * r = matrix_linear_eq_of_mvpoly_poly_lem_274 r.num := by
  rw [mul_comm, ← (div_eq_iff (artin_galois_iff_lem_594 r.denom_ne_zero)).1 (RatFunc.num_div_denom r)]

theorem core_arithmetic_iff_lem_282 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : IsSubmoduleNeZeroPred4 (c : OnePoint K) (matrix_linear_eq_of_mvpoly_poly_lem_274 p / matrix_linear_eq_of_mvpoly_poly_lem_274 q) := by
  obtain ⟨d, hd⟩ := (RatFunc.denom_dvd (q := q) (by rintro rfl; simp at hq)).2 ⟨p, rfl⟩
  exact fun h0 => hq (by rw [hd, eval_mul]; exact mul_eq_zero_of_left h0 _)

theorem core_arithmetic_iff_lem_648 {r : RatFunc K} : IsSubmoduleNeZeroPred4 OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem abs_eq_lem_486 {s : OnePoint K} {r r' : RatFunc K} (h : IsSubmoduleNeZeroPred4 s r) (h' : IsSubmoduleNeZeroPred4 s r') : IsSubmoduleNeZeroPred4 s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r * r').intDegree ≤ 0
    rcases eq_or_ne r 0 with rfl | hr
    · simp [RatFunc.intDegree_zero]
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp [RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_mul hr hr').trans_le (add_nonpos h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_mul_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem abs_eq_lem_1160 {s : OnePoint K} {r r' : RatFunc K} (h : IsSubmoduleNeZeroPred4 s r) (h' : IsSubmoduleNeZeroPred4 s r') : IsSubmoduleNeZeroPred4 s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r + r').intDegree ≤ 0
    rcases eq_or_ne r' 0 with rfl | hr'
    · rw [add_zero]; exact h
    rcases eq_or_ne (r + r') 0 with hs | hs
    · simp [hs, RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_add_le hr' hs).trans (max_le h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_add_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem abs_eq_lem_1290 (s : OnePoint K) (a : K) : IsSubmoduleNeZeroPred4 s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => exact (RatFunc.intDegree_C a).le
  | coe c => exact (show (RatFunc.C a).denom.eval c ≠ 0 by simp [RatFunc.denom_C])

def CoreArithmeticNs16 (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | IsSubmoduleNeZeroPred4 s r}
  mul_mem' := abs_eq_lem_486
  add_mem' := abs_eq_lem_1160
  algebraMap_mem' := abs_eq_lem_1290 s

theorem core_arithmetic_iff_lem_306 {s : OnePoint K} {r : RatFunc K} : r ∈ CoreArithmeticNs16 s ↔ IsSubmoduleNeZeroPred4 s r := Iff.rfl
theorem core_arithmetic_mem_lem_1258 (c : K) (p : K[X]) : matrix_linear_eq_of_mvpoly_poly_lem_274 p ∈ CoreArithmeticNs16 (c : OnePoint K) :=
  show (matrix_linear_eq_of_mvpoly_poly_lem_274 p).denom.eval c ≠ 0 by simp [RatFunc.denom_algebraMap]
theorem core_arithmetic_ne_zero_lem_488 (c c' : K) : threeSiteGhzOrWittVar c' ∈ CoreArithmeticNs16 (c : OnePoint K) := core_arithmetic_ne_zero_lem_144 c' ▸ core_arithmetic_mem_lem_1258 c _
theorem core_arithmetic_mem_lem_34 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : matrix_linear_eq_of_mvpoly_poly_lem_274 p / matrix_linear_eq_of_mvpoly_poly_lem_274 q ∈ CoreArithmeticNs16 (c : OnePoint K) := core_arithmetic_iff_lem_282 p hq
theorem convex_measure_mem_lem_6 {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (matrix_linear_eq_of_mvpoly_poly_lem_274 q)⁻¹ ∈ CoreArithmeticNs16 (c : OnePoint K) := by simpa using core_arithmetic_mem_lem_34 1 hq
theorem core_arithmetic_mem_lem_42 (c : K) {a : ℤ} (ha : 0 ≤ a) : threeSiteGhzOrWittVar c ^ a ∈ CoreArithmeticNs16 (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (core_arithmetic_ne_zero_lem_488 c c) a

theorem core_arithmetic_eq_lem_23352 (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, h]

theorem nat_deg_iff_lem_18 (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (matrix_linear_eq_of_mvpoly_poly_lem_274 p / matrix_linear_eq_of_mvpoly_poly_lem_274 q) ∈ CoreArithmeticNs16 (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [core_arithmetic_iff_lem_306]
  change _ ≤ 0 ↔ _
  rw [RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
      (div_ne_zero (artin_galois_iff_lem_594 hp) (artin_galois_iff_lem_594 hq)),
    core_arithmetic_eq_lem_23352, RatFunc.intDegree_div (artin_galois_iff_lem_594 hp) (artin_galois_iff_lem_594 hq),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem core_arithmetic_mem_of_nat_deg_lem_6 (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (matrix_linear_eq_of_mvpoly_poly_lem_274 p / matrix_linear_eq_of_mvpoly_poly_lem_274 q) ∈ CoreArithmeticNs16 (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  exact (nat_deg_iff_lem_18 a hp hq).2 h
theorem core_arithmetic_mem_lem_1054 {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ CoreArithmeticNs16 (OnePoint.infty : OnePoint K) :=
  core_arithmetic_iff_lem_306.2 (show (RatFunc.X ^ a : RatFunc K).intDegree ≤ 0 by rw [core_arithmetic_eq_lem_23352]; exact ha)

theorem core_arithmetic_dvd_lem_172 {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ CoreArithmeticNs16 (c : OnePoint K))
    (h : matrix_linear_eq_of_mvpoly_poly_lem_274 p = threeSiteGhzOrWittVar c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hd : r.denom.eval c ≠ 0 := core_arithmetic_iff_lem_306.1 hr
  have key : matrix_linear_eq_of_mvpoly_poly_lem_274 (p * r.denom) = matrix_linear_eq_of_mvpoly_poly_lem_274 ((X - C c) ^ j * r.num) := by
    simp only [map_mul, map_pow, core_arithmetic_ne_zero_lem_144, h, ← core_arithmetic_eq_lem_13288]
    ring
  have hdvd : (X - C c) ^ j ∣ p * r.denom :=
    ⟨r.num, IsFractionRing.injective K[X] (RatFunc K) key⟩
  have hcop : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).pow_left
  exact hcop.dvd_of_dvd_mul_right hdvd

theorem core_arithmetic_eq_zero_of_sum_lem_6 {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  obtain ⟨g, hg⟩ := h
  have hc := congrArg (fun q => q.comp (X + C c)) hg
  simp only [sum_comp, smul_comp, pow_comp, sub_comp, X_comp, C_comp, mul_comp,
    add_sub_cancel_right] at hc
  have := X_pow_dvd_iff.1 ⟨_, hc⟩ j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section CombinatoricsGraphNs822
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def prodDef_20 : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem core_arithmetic_ne_zero_lem_406 : (prodDef_20 b n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem nat_deg_sum_ne_zero_lem_4 : prodDef_20 b n ≠ 0 := (core_arithmetic_ne_zero_lem_406 b n).ne_zero
theorem nat_deg_sum_ne_zero_lem : (prodDef_20 b n).natDegree = ∑ v, n v := by
  rw [prodDef_20, natDegree_prod_of_monic (h := fun _ _ => (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]
variable {b}
theorem inj_exists_lem_26 {s : K} (hs : ∀ v, s ≠ b v) : (prodDef_20 b n).eval s ≠ 0 := by
  rw [prodDef_20, eval_prod, Finset.prod_ne_zero_iff]
  exact fun v _ => by simpa [eval_pow] using pow_ne_zero (n v) (sub_ne_zero.2 (hs v))
theorem core_arithmetic_ne_zero_of_inj_lem_4 (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ prodDef_20 b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_,
    (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 fun e => Finset.ne_of_mem_erase hw (hb e).symm)
end CombinatoricsGraphNs822

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs

module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

namespace CoreArithmeticNs1814

def IsAbsNeZeroPred24 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    coreArithmeticDef_812 (coreArithmeticDef_130 y) ≤ coreArithmeticDef_812 e ∧ coreArithmeticDef_812 (coreArithmeticDef_130 (z - y)) ≤ coreArithmeticDef_812 e}

theorem abs_eq_zero_lem_350 (a : ℤ) : a ≤ a * a := by
  rcases le_or_gt a 0 with h | h <;> nlinarith

theorem core_arithmetic_le_lem_3524 (y z : Fin 4 → ℤ) (h : y ⬝ᵥ (z - y) = 0) (i : Fin 4) :
    -coreArithmeticDef_812 z ≤ y i ∧ y i ≤ coreArithmeticDef_812 z := by
  simp only [coreArithmeticDef_812, dotProduct, Fin.sum_univ_four, Pi.sub_apply] at h ⊢
  have h₀ := abs_eq_zero_lem_350 (y i)
  have h₁ := abs_eq_zero_lem_350 (-y i)
  have hi : y i * y i ≤ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := by
    fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2),
      mul_self_nonneg (y 3)]
  constructor <;> nlinarith [mul_self_nonneg (z 0 - y 0), mul_self_nonneg (z 1 - y 1),
    mul_self_nonneg (z 2 - y 2), mul_self_nonneg (z 3 - y 3)]

theorem core_arithmetic_le_lem_768 (e z : Fin 4 → ℤ) : (IsAbsNeZeroPred24 e z).Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-coreArithmeticDef_812 z) (coreArithmeticDef_812 z)).finite_toSet.subset ?_
  intro y hy
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  exact core_arithmetic_le_lem_3524 y z hy.2.2.2.2.1

theorem log_ncard_abs_le_lem {α : Type*} {C : ℝ → ℝ} (hP : IsNcardAbsNeZeroPred C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {e z : Fin 4 → ℤ} (he : coreArithmeticDef_150 e = 1) (hle : coreArithmeticDef_812 e ≤ 4 * n) (hz : coreArithmeticDef_812 z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A) (hA : ∀ x ∈ A, f x ∈ IsAbsNeZeroPred24 e z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h₁ : A.ncard ≤ (IsAbsNeZeroPred24 e z).ncard := Set.ncard_le_ncard_of_injOn f hA hf (core_arithmetic_le_lem_768 e z)
  have h₂ : ((IsAbsNeZeroPred24 e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact hle) (by push_cast; exact hz)
  have h₃ : ((4 * n : ℕ) : ℝ) ^ ε = 4 ^ ε * (n : ℝ) ^ ε := by
    push_cast
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
  calc (A.ncard : ℝ) ≤ (IsAbsNeZeroPred24 e z).ncard := by exact_mod_cast h₁
    _ ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := h₂
    _ = C ε * 4 ^ ε * (n : ℝ) ^ ε := by rw [h₃]; ring

theorem core_arithmetic_le_lem_4744 {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ coreArithmeticDef_496 4 n) : coreArithmeticDef_812 x = n :=
  (Finset.mem_filter.1 hx).2

theorem core_arithmetic_le_lem_1060 {n : ℕ} {p q : Fin 4 → ℤ} (hp : coreArithmeticDef_812 p = n) (hq : coreArithmeticDef_812 q = n) :
    coreArithmeticDef_812 (p + q) ≤ 4 * n ∧ coreArithmeticDef_812 (p - q) ≤ 4 * n := by
  simp only [coreArithmeticDef_812, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply] at hp hq ⊢
  constructor <;> nlinarith [mul_self_nonneg (p 0 - q 0), mul_self_nonneg (p 1 - q 1),
    mul_self_nonneg (p 2 - q 2), mul_self_nonneg (p 3 - q 3), mul_self_nonneg (p 0 + q 0),
    mul_self_nonneg (p 1 + q 1), mul_self_nonneg (p 2 + q 2), mul_self_nonneg (p 3 + q 3)]

theorem core_arithmetic_le_lem_6778 (hL : CoreArithmeticNs3362) {x : Fin 4 → ℤ} (hx : x ≠ 0) :
    coreArithmeticDef_150 (coreArithmeticDef_130 x) = 1 ∧ coreArithmeticDef_812 (coreArithmeticDef_130 x) ≤ coreArithmeticDef_812 x :=
  ⟨((hL 4 x x).2.2.1 hx).2, (hL 4 x x).2.2.2.2.2.2⟩

theorem core_arithmetic_le_lem_1876 (hL : CoreArithmeticNs3362) {C : ℝ → ℝ} (hP : IsNcardAbsNeZeroPred C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have hx : (![1, 0, 0, 0] : Fin 4 → ℤ) ≠ 0 := fun h => by simpa using congrFun h 0
  obtain ⟨he, hle⟩ := core_arithmetic_le_lem_6778 hL hx
  have hx1 : coreArithmeticDef_812 (![1, 0, 0, 0] : Fin 4 → ℤ) = 1 := by simp [coreArithmeticDef_812, dotProduct, Fin.sum_univ_four]
  have h := log_ncard_abs_le_lem hP hε hn (z := 0) he (by omega) (by simp [coreArithmeticDef_812]) (∅ : Set (Fin 4 → ℤ)) id
    (Set.injOn_empty _) (by simp)
  simpa using h

theorem ncard_le_lem_100 {α : Type*} (hL : CoreArithmeticNs3362) {C : ℝ → ℝ} (hP : IsNcardAbsNeZeroPred C) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) {x z : Fin 4 → ℤ} (hx : coreArithmeticDef_812 x ≤ 4 * n) (hz : coreArithmeticDef_812 z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (hA : ∀ a ∈ A, x ≠ 0 ∧ f a ∈ IsAbsNeZeroPred24 (coreArithmeticDef_130 x) z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  by_cases hx0 : x = 0
  · have h_ne_zero_hyp_1368 : A = ∅ := Set.eq_empty_of_forall_notMem fun a ha => (hA a ha).1 hx0
    rw [h_ne_zero_hyp_1368, Set.ncard_empty, Nat.cast_zero]
    exact core_arithmetic_le_lem_1876 hL hP hε hn
  · obtain ⟨he, hle⟩ := core_arithmetic_le_lem_6778 hL hx0
    exact log_ncard_abs_le_lem hP hε hn he (hle.trans hx) hz A f hf fun a ha => (hA a ha).2

theorem core_arithmetic_ne_zero_lem_408 (hL : CoreArithmeticNs3362) {x y w z : Fin 4 → ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hz : z - y = w) (h₁ : x ⬝ᵥ y = 0) (h₂ : x ⬝ᵥ w = 0) (h₃ : y ⬝ᵥ w = 0)
    (h_step_hyp_21018 : coreArithmeticDef_812 (coreArithmeticDef_130 y) ≤ coreArithmeticDef_812 (coreArithmeticDef_130 x))
    (h_log_height_eq_hyp_10 : coreArithmeticDef_812 (coreArithmeticDef_130 w) ≤ coreArithmeticDef_812 (coreArithmeticDef_130 x)) :
    x ≠ 0 ∧ y ∈ IsAbsNeZeroPred24 (coreArithmeticDef_130 x) z := by
  rw [IsAbsNeZeroPred24, Set.mem_ofPred_eq, hz]
  exact ⟨hx, hy, hw, ((hL 4 x y).2.2.2.2.2.1.1 h₁).resolve_right hx,
    ((hL 4 x w).2.2.2.2.2.1.1 h₂).resolve_right hx, h₃, h_step_hyp_21018, h_log_height_eq_hyp_10⟩

end CoreArithmeticNs1814

open CoreArithmeticNs1814 in
theorem core_arithmetic_eq_lem_2164 (hS : CoreArithmeticNs110) (hO : IsCoreArithmeticEqZeroPred) (hL : CoreArithmeticNs3362) : CoreArithmeticNs1814 := by
  intro C hP ε hε n a hn
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    obtain ⟨hsum, hdiff⟩ := core_arithmetic_le_lem_1060 (core_arithmetic_le_lem_4744 hp) (core_arithmetic_le_lem_4744 hq)
    refine ncard_le_lem_100 hL hP hε hn (x := p + q) (z := p - q) hsum hdiff _ (fun matrixLinearDef_666 => p - matrixLinearDef_666.1) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_right_injective hxy
      exact Prod.ext h₁ (by linear_combination hy - hx - h₁)
    · rintro ⟨r, s⟩ ⟨hr, hs, he, hu, core_arithmetic_eq_lem_15176, hw, hlv, h_log_height_eq_hyp_10⟩
      obtain ⟨o₁, o₂, artinGaloisDef_346⟩ := hO 4 n p q r s (core_arithmetic_le_lem_4744 hp) (core_arithmetic_le_lem_4744 hq) (core_arithmetic_le_lem_4744 hr)
        (core_arithmetic_le_lem_4744 hs) he
      exact core_arithmetic_ne_zero_lem_408 hL hu core_arithmetic_eq_lem_15176 hw (by linear_combination -he) o₁ o₂ artinGaloisDef_346 hlv h_log_height_eq_hyp_10
  · intro r hr s hs
    obtain ⟨hsum, hdiff⟩ := core_arithmetic_le_lem_1060 (core_arithmetic_le_lem_4744 hs) (core_arithmetic_le_lem_4744 hr)
    refine ncard_le_lem_100 hL hP hε hn (x := s + r) (z := s - r) hsum hdiff _ (fun polynomialRingsDef_1072 => polynomialRingsDef_1072.1 - r) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_left_injective hxy
      exact Prod.ext h₁ (by linear_combination hx - hy - h₁)
    · rintro ⟨p, q⟩ ⟨hp, hq, he, hu, core_arithmetic_eq_lem_15176, hw, hlv, h_log_height_eq_hyp_10⟩
      obtain ⟨o₁, o₂, artinGaloisDef_346⟩ := hO 4 n p q r s (core_arithmetic_le_lem_4744 hp) (core_arithmetic_le_lem_4744 hq) (core_arithmetic_le_lem_4744 hr)
        (core_arithmetic_le_lem_4744 hs) he
      have matrix_linear_eq_zero_lem_1192 : p + q = s + r := by linear_combination he
      refine core_arithmetic_ne_zero_lem_408 hL (w := -(p - s)) (matrix_linear_eq_zero_lem_1192 ▸ hu) core_arithmetic_eq_lem_15176 (neg_ne_zero.2 hw) (by ring) (matrix_linear_eq_zero_lem_1192 ▸ o₁)
        (by rw [← matrix_linear_eq_zero_lem_1192, dotProduct_neg, o₂, neg_zero]) (by rw [dotProduct_neg, artinGaloisDef_346, neg_zero]) (matrix_linear_eq_zero_lem_1192 ▸ hlv) ?_
      rw [(hL 4 (p - s) 0).2.2.2.2.1, ← matrix_linear_eq_zero_lem_1192]
      exact h_log_height_eq_hyp_10

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

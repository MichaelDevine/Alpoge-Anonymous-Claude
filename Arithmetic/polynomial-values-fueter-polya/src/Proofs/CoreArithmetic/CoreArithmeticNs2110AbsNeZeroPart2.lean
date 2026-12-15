module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

private def IsAbsNeZeroPred24 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    coreArithmeticDef_812 (coreArithmeticDef_130 y) ≤ coreArithmeticDef_812 e ∧ coreArithmeticDef_812 (coreArithmeticDef_130 (z - y)) ≤ coreArithmeticDef_812 e}

private theorem core_arithmetic_le_lem_4680 (x : Fin 4 → ℤ) : 0 ≤ coreArithmeticDef_812 x := by
  unfold coreArithmeticDef_812 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem core_arithmetic_le_lem_2898 (x : Fin 4 → ℤ) (i : Fin 4) : -coreArithmeticDef_812 x ≤ x i ∧ x i ≤ coreArithmeticDef_812 x := by
  have h : x i * x i ≤ coreArithmeticDef_812 x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (x i)
  have h2 := Int.le_self_sq (-x i)
  constructor <;> nlinarith

private theorem core_arithmetic_eq_lem_7530 (x y : Fin 4 → ℤ) :
    coreArithmeticDef_812 (x - y) + coreArithmeticDef_812 (x + y) = 2 * coreArithmeticDef_812 x + 2 * coreArithmeticDef_812 y := by
  simp only [coreArithmeticDef_812, dotProduct, Pi.sub_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem core_arithmetic_le_lem_6226 {n : ℕ} {x y : Fin 4 → ℤ} (hx : x ∈ coreArithmeticDef_496 4 n)
    (hy : y ∈ coreArithmeticDef_496 4 n) : coreArithmeticDef_812 (x - y) ≤ 4 * n ∧ coreArithmeticDef_812 (x + y) ≤ 4 * n := by
  have h := core_arithmetic_eq_lem_7530 x y
  rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2] at h
  have h1 := core_arithmetic_le_lem_4680 (x - y)
  have h2 := core_arithmetic_le_lem_4680 (x + y)
  constructor <;> linarith

private theorem core_arithmetic_le_lem_768 (e z : Fin 4 → ℤ) : (IsAbsNeZeroPred24 e z).Finite := by
  refine (Fintype.piFinset fun _ => Finset.Icc (-coreArithmeticDef_812 z) (coreArithmeticDef_812 z)).finite_toSet.subset ?_
  rintro y ⟨-, -, -, -, hy, -⟩
  have hw : coreArithmeticDef_812 (fun i => 2 * y i - z i) = coreArithmeticDef_812 z - 4 * (y ⬝ᵥ (z - y)) := by
    simp only [coreArithmeticDef_812, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hy, mul_zero, sub_zero] at hw
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h1 := core_arithmetic_le_lem_2898 (fun i => 2 * y i - z i) i
  have h2 := core_arithmetic_le_lem_2898 z i
  rw [hw] at h1
  rw [Finset.mem_Icc]
  constructor <;> omega

private theorem core_arithmetic_le_lem_1978 {C : ℝ → ℝ} (hP : IsNcardAbsNeZeroPred C) (hL : CoreArithmeticNs3362) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ C ε := by
  have core_arithmetic_eq_lem_15176 : (Pi.single 0 1 : Fin 4 → ℤ) ≠ 0 := by simp
  have hv1 : coreArithmeticDef_812 (Pi.single 0 1 : Fin 4 → ℤ) = 1 := by
    simp [coreArithmeticDef_812, dotProduct, Fin.sum_univ_four]
  obtain ⟨-, -, hc, -, -, -, hle⟩ := hL 4 (Pi.single 0 1) 0
  have h := hP ε hε 1 (coreArithmeticDef_130 (Pi.single 0 1)) 0 le_rfl (hc core_arithmetic_eq_lem_15176).2 (by rw [← hv1]; exact hle)
    (by simp [coreArithmeticDef_812])
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
  exact (Nat.cast_nonneg _).trans h

private theorem ncard_le_lem_92 {α : Type*} {S : Set α} {K : ℝ} (hK : 0 ≤ K)
    (h : S.Nonempty → (S.ncard : ℝ) ≤ K) : (S.ncard : ℝ) ≤ K := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS, hK]
  · exact h hS

private theorem ncard_le_lem_28 {C : ℝ → ℝ} (hP : IsNcardAbsNeZeroPred C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {α : Type*} {S : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f S) (e z : Fin 4 → ℤ)
    (he : coreArithmeticDef_150 e = 1) (core_arithmetic_eq_lem_4516 : coreArithmeticDef_812 e ≤ 4 * n) (hz : coreArithmeticDef_812 z ≤ 4 * n)
    (hmaps : ∀ p ∈ S, f p ∈ IsAbsNeZeroPred24 e z) :
    (S.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h1 : S.ncard ≤ (IsAbsNeZeroPred24 e z).ncard :=
    Set.ncard_le_ncard_of_injOn f hmaps hf (core_arithmetic_le_lem_768 e z)
  have h2 : ((IsAbsNeZeroPred24 e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact core_arithmetic_eq_lem_4516) (by push_cast; exact hz)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← mul_assoc] at h2
  exact le_trans (by exact_mod_cast h1) h2

private theorem core_arithmetic_eq_lem_6006 (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : coreArithmeticDef_2580 d n (fun p q r s => R p r s q) a = coreArithmeticDef_2580 d n R a := by
  unfold coreArithmeticDef_2580
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private theorem core_arithmetic_mem_lem_836 (hO : IsCoreArithmeticEqZeroPred) (hL : CoreArithmeticNs3362) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ coreArithmeticDef_496 4 n) (h₂ : x₂ ∈ coreArithmeticDef_496 4 n) (h₃ : x₃ ∈ coreArithmeticDef_496 4 n)
    (h₄ : x₄ ∈ coreArithmeticDef_496 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : IsCoreArithmeticNeZeroPred10 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ IsAbsNeZeroPred24 (coreArithmeticDef_130 (x₁ - x₄)) (x₁ + x₄) := by
  obtain ⟨hu, core_arithmetic_eq_lem_15176, hw, hvu, hwu⟩ := hl
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hz : x₁ + x₄ - (x₁ + x₂) = x₁ - x₃ := by
    rw [eq_sub_of_add_eq h.symm]; abel
  have d2 := (hL 4 (x₁ - x₄) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₁ - x₄) (x₁ - x₃)).2.2.2.2.2.1
  rw [dotProduct_comm] at polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400
  rw [IsAbsNeZeroPred24, Set.mem_ofPred_eq, hz]
  exact ⟨core_arithmetic_eq_lem_15176, hw, (d2.1 polynomial_rings_le_lem_1078).resolve_right hu, (d3.1 core_arithmetic_le_lem_1400).resolve_right hu, matrix_linear_le_lem_2040, hvu, hwu⟩

private theorem core_arithmetic_mem_lem_516 (hO : IsCoreArithmeticEqZeroPred) (hL : CoreArithmeticNs3362) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ coreArithmeticDef_496 4 n) (h₂ : x₂ ∈ coreArithmeticDef_496 4 n) (h₃ : x₃ ∈ coreArithmeticDef_496 4 n)
    (h₄ : x₄ ∈ coreArithmeticDef_496 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : IsCoreArithmeticNeZeroPred10 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ IsAbsNeZeroPred24 (coreArithmeticDef_130 (x₃ - x₂)) (x₂ + x₃) := by
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hd : x₁ - x₄ = x₃ - x₂ := sub_eq_sub_iff_add_eq_add.2 h
  rw [hd] at hl polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400
  obtain ⟨hu, core_arithmetic_eq_lem_15176, hw, hvu, hwu⟩ := hl
  have hz : x₂ + x₃ - (x₁ + x₂) = -(x₁ - x₃) := by abel
  have d2 := (hL 4 (x₃ - x₂) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₃ - x₂) (x₁ - x₃)).2.2.2.2.2.1
  have hneg := (hL 4 (x₁ - x₃) 0).2.2.2.2.1
  rw [dotProduct_comm] at polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400
  rw [IsAbsNeZeroPred24, Set.mem_ofPred_eq, hz, dotProduct_neg, dotProduct_neg, neg_eq_zero, neg_eq_zero, hneg]
  exact ⟨core_arithmetic_eq_lem_15176, neg_ne_zero.2 hw, (d2.1 polynomial_rings_le_lem_1078).resolve_right hu, (d3.1 core_arithmetic_le_lem_1400).resolve_right hu, matrix_linear_le_lem_2040, hvu, hwu⟩

theorem core_arithmetic_le_lem_2604 (hS : CoreArithmeticNs110) (hO : IsCoreArithmeticEqZeroPred) (hL : CoreArithmeticNs3362) : IsCoreArithmeticLePred432 := by
  intro C hP ε hε n a hn
  have hK : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε :=
    mul_nonneg (mul_nonneg (core_arithmetic_le_lem_1978 hP hL hε) (by positivity)) (by positivity)
  rw [← core_arithmetic_eq_lem_6006]
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    refine ncard_le_lem_92 hK fun ⟨_, _, _, _, h_ne_zero_hyp_608⟩ => ?_
    refine ncard_le_lem_28 hP hε hn (fun matrixLinearDef_666 => p + matrixLinearDef_666.1) ?_ (coreArithmeticDef_130 (p - q)) (p + q)
      ((hL 4 (p - q) 0).2.2.1 h_ne_zero_hyp_608.1).2
      (((hL 4 (p - q) 0).2.2.2.2.2.2).trans (core_arithmetic_le_lem_6226 hp hq).1) (core_arithmetic_le_lem_6226 hp hq).2 ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = mvpoly_poly_eq_lem_1986 := add_left_cancel hab
      subst h1
      exact Prod.ext rfl (add_right_cancel (ha.symm.trans hb))
    · rintro ⟨x₂, x₃⟩ ⟨h₂, h₃, h, hl⟩
      exact core_arithmetic_mem_lem_836 hO hL hp h₂ h₃ hq h hl
  · intro r hr s hs
    refine ncard_le_lem_92 hK fun ⟨_, _, _, h0, h_ne_zero_hyp_608⟩ => ?_
    have hsr : s - r ≠ 0 := by
      rw [← sub_eq_sub_iff_add_eq_add.2 h0]; exact h_ne_zero_hyp_608.1
    refine ncard_le_lem_28 hP hε hn (fun polynomialRingsDef_1072 => polynomialRingsDef_1072.1 + r) ?_ (coreArithmeticDef_130 (s - r)) (r + s)
      ((hL 4 (s - r) 0).2.2.1 hsr).2
      (((hL 4 (s - r) 0).2.2.2.2.2.2).trans (core_arithmetic_le_lem_6226 hs hr).1)
      (by rw [add_comm]; exact (core_arithmetic_le_lem_6226 hs hr).2) ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = mvpoly_poly_eq_lem_1986 := add_right_cancel hab
      subst h1
      exact Prod.ext rfl (add_left_cancel (ha.symm.trans hb))
    · rintro ⟨x₁, x₄⟩ ⟨h₁, h₄, h, hl⟩
      exact core_arithmetic_mem_lem_516 hO hL h₁ hr hs h₄ h hl

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

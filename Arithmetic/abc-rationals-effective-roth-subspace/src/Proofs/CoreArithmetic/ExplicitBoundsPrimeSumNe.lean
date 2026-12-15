import Proofs.CoreArithmetic.ExplicitBoundsLogStruct44
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart4
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs638SumLe740

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

def IsPrimeSumNePred2 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
  ∀ (a : σ × Fin n → ℝ≥0), IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) →
  ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (η : ℝ) (Λ : Finset ℝ)
    (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) (l : ℝ),
  𝒥.IsCardZmodLePred → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 η x ≤ l) → 2 * k + 8 ≤ p →
  IsPolynomialRingsEqPred228 (absDef_114 𝒥) (∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η) α γ a k
    (η * (n * ∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def IsSumNePred6 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs2022 d n),
  (∀ P ∈ primeDef_146 W.scale, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ ⌈W.scale ^ 10⌉₊ →
    IsPolynomialRingsEqPred228 (W.IsAbsExistsPred204 P) (ackermannBound W.scale W.logDef_68) α γ a k (W.cardDef_28 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.scale → 0 ≤ s → s ≤ W.scale →
    0 ≤ W.cardDef_28 k s ∧
      W.cardDef_28 k s ≤ n * ((IsConvexMeasureLePred94 W.val_fld_1092 W.scale : ℕ) : ℝ) ^ 2 / (2 * W.logDef_78 ^ 2)

def IsCoreArithmeticEqPred1252 : Prop := IsPrimeSumNePred2 → IsSumNePred6

theorem core_arithmetic_eq_lem_21604 : IsPrimeSumNePred2 := by
  intro n σ _ _ α γ coeff_ne_zero_of_val_lem a ha k p _ _ W η Λ 𝒥 l hK hη val_fld_128 hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, h_sum_hyp_258, parts⟩ := CombinatoricsGraphNs638.core_arithmetic_prop_of_sum_lem_94 coeff_ne_zero_of_val_lem ha
  have dep : ∀ (l : Λ) m, core_arithmetic_eq_of_matrix_lem_476 (fun j => CombinatoricsGraphNs638.MatrixLinearNs2798 η Λ a (α, l, j)) (m + 1) ≤
      core_arithmetic_eq_of_matrix_lem_476 (fun j => CombinatoricsGraphNs638.MatrixLinearNs2798 η Λ a (γ, l, j)) m := fun l m => by
    rw [CombinatoricsGraphNs638.convex_measure_eq_lem_3064, CombinatoricsGraphNs638.convex_measure_eq_lem_3064]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, absDef_114 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombinatoricsGraphNs638.poly_eq_lem_2 E α γ (zmodZmodDef_120 (N v))) (CombinatoricsGraphNs638.MatrixLinearNs2798 η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombinatoricsGraphNs638.zmod_ne_lem_94 (N v)
    simpa only [one_mul, CombinatoricsGraphNs638.convex_measure_eq_of_zmod_lem_128] using CombinatoricsGraphNs638.core_arithmetic_eq_of_zmod_lem_258 hE coeff_ne_zero_of_val_lem 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombinatoricsGraphNs638.convex_measure_prop_lem_20 hs
  simp only [label]
  rw [CombinatoricsGraphNs638.convex_measure_eq_of_zmod_lem_128, CombinatoricsGraphNs638.convex_measure_eq_of_zmod_lem_128, CombinatoricsGraphNs638.core_arithmetic_eq_of_zmod_lem_258 hE coeff_ne_zero_of_val_lem 𝒥 hβ hχ dep,
    CombinatoricsGraphNs638.sum_le_lem_372 𝒥 hE, h_sum_hyp_258,
    CombinatoricsGraphNs638.combinatorics_graph_eq_of_inj_zmod_lem hN fun t => 𝒥.comb (CombinatoricsGraphNs638.poly_eq_lem_2 E α γ t) (CombinatoricsGraphNs638.MatrixLinearNs2798 η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombinatoricsGraphNs638.combinatorics_graph_prop_of_card_sum_lem_4 𝒥 hE coeff_ne_zero_of_val_lem hK hη val_fld_128 hl (b := CombinatoricsGraphNs638.MatrixLinearNs2798 η Λ b)
    (fun l m => by simp only [CombinatoricsGraphNs638.abelian_heights_eq_lem_3072, CombinatoricsGraphNs638.convex_measure_eq_lem_3064, hb, sub_self]) hc (parts η Λ)
    (card.symm ▸ hp) s
  have size := (CombinatoricsGraphNs638.sum_le_of_zmod_lem_52 (Finset.univ.map ⟨_, hN⟩) _ s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      CombinatoricsGraphNs638.card_sum_le_lem_52 𝒥 (CombinatoricsGraphNs638.matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem t) hη val_fld_128 hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombinatoricsGraphNs638.log_exp_le_lem_174 hη val_fld_128)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombinatoricsGraphNs638.combinatorics_graph_le_lem_848 (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombinatoricsGraphNs638.card_le_lem_356 hη val_fld_128 hl) (size.trans_eq (nsmul_eq_mul _ _))
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

private theorem core_arithmetic_le_of_prime_lem_44 {J : ℝ} {P : Nat.Primes} (hP : P ∈ primeDef_146 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  unfold primeDef_146 at hP
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hP)).1
  exact ⟨h₁, Nat.ceil_le.mp h₁, (Nat.le_floor_iff (by positivity)).mp h₂⟩

private theorem core_arithmetic_le_lem_3856 {n k t J lam ackermannBound m s P : ℝ} (hn : 0 ≤ n) (hnt : n ≤ t)
    (ht : 20 ≤ t) (htJ : t ^ 7 ≤ J) (h_le_hyp_8318 : 0 ≤ ackermannBound) (h_le_hyp_4110 : ackermannBound ≤ 2 / 5 * lam ^ 2) (hm : 0 ≤ m)
    (hm' : m ≤ 2 * t ^ 2) (hk : 0 ≤ k) (hk' : k ≤ J) (hs : 0 ≤ s) (hs' : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * ackermannBound) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ∧
      t⁻¹ ^ 2 * (n * ackermannBound) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
        n * lam ^ 2 / (2 * t ^ 2) := by
  have ht₀ : 0 < t := by linarith
  have matrix_eq_zero_lem_168 : 20 ≤ J := ht.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans htJ)
  have hP₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ : 2 * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * (10 * t ^ 2) ≤ P :=
    calc _ ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) := by
          gcongr
          · nlinarith [mul_le_mul hnt hs' hs ht₀.le]
          · nlinarith
      _ = 540 * t ^ 7 * J ^ 2 := by ring
      _ ≤ 540 * J * J ^ 2 := by gcongr
      _ = 540 * J ^ 3 := by ring
      _ ≤ J ^ 7 * J ^ 3 := by
          gcongr
          calc (540 : ℝ) ≤ 20 ^ 7 := by norm_num
            _ ≤ J ^ 7 := by gcongr
      _ = J ^ 10 := by ring
      _ ≤ P := hP
  have h₁ : t⁻¹ ^ 2 * (n * ackermannBound) ≤ n * (2 / 5 * lam ^ 2) / t ^ 2 := by
    rw [inv_pow, ← div_eq_inv_mul]
    gcongr
  have h₂ : 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
      n * lam ^ 2 * (1 / (10 * t ^ 2)) := by
    rw [div_le_iff₀ hP₀, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ n * lam ^ 2)]
  have h₃ : n * (2 / 5 * lam ^ 2) / t ^ 2 + n * lam ^ 2 * (1 / (10 * t ^ 2)) =
      n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  exact ⟨by positivity, by linarith⟩

theorem core_arithmetic_eq_lem_22222 : IsCoreArithmeticEqPred1252 := by
  intro h_step_hyp_23234 A d n W
  have hT := W.val_fld_4452
  have hη := log_le_lem_1144 hT.abs_le_lem_2164
  obtain ⟨𝒥, h_measurable_hyp_16, -⟩ := hT.IsAbsExistsPred204
  have hl : ∀ x ∈ W.logDef_68, 0 < x ∧
      MatrixLinearNs370.polynomial_rings_prop_lem_12 (IsConvexMeasureLePred W.scale) x ≤ ((IsConvexMeasureLePred94 W.val_fld_1092 W.scale : ℕ) : ℝ) :=
    fun x hx => ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans convex_measure_le_lem_3932⟩
  refine ⟨fun P hP σ _ _ α γ a k coeff_ne_zero_of_val_lem ha hk => ?_, fun k s hk hs₀ hs => ?_⟩
  · obtain ⟨hc, h₁, h₂⟩ := core_arithmetic_le_of_prime_lem_44 hP
    obtain ⟨hK, hζ⟩ := h_measurable_hyp_16 P h₁ h₂
    have key := h_step_hyp_23234 coeff_ne_zero_of_val_lem a ha k P (A.res P) (IsConvexMeasureLePred W.scale) W.logDef_68 (𝒥 P h₁ h₂) _ hK hη.1 hη.2
      hl (hk.trans hc)
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    unfold CoreArithmeticNs2022.cardDef_28
    refine (key E N β χ s hE hN hβ hs).trans' (sub_le_sub_left (add_le_add le_rfl ?_) _)
    have hpos : (0 : ℝ) < ⌈W.scale ^ 10⌉₊ := by exact_mod_cast (by omega : 0 < ⌈W.scale ^ 10⌉₊)
    exact div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hc)
  · have hn : 11 * (n : ℝ) + 20 ≤ W.logDef_78 := W.abs_le_lem_2164.prop_fld_2310.2.1
    have htJ : W.logDef_78 ^ 7 ≤ W.scale :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans W.abs_le_lem_2164.prop_fld_2026
    obtain ⟨hκ, h_step_hyp_26200, -, hX⟩ := core_arithmetic_le_lem_2946 W
    exact core_arithmetic_le_lem_3856 (t := W.logDef_78) (by positivity) (by linarith) (by linarith) htJ
      ((by positivity : (0 : ℝ) ≤ _ / 3).trans hκ) (h_step_hyp_26200.trans hX) (by positivity) hT.card
      (by positivity) hk hs₀ hs (Nat.le_ceil _)

end ExplicitBounds

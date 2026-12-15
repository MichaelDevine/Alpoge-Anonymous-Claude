module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodEqPrime
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLogPart2
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart15

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {T MatrixLinearNs540 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace CoreArithmeticNs2536

def absDef_28 {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit) ≃ I where
  toFun
    | none => i
    | some (.inl x) => x.1
    | some (.inr _) => j
  invFun x := if h : x = i then none else if h' : x = j then some (.inr ()) else some (.inl ⟨x, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨x, hx1, hx2⟩ | ⟨⟩))
    · simp
    · simp [hx1, hx2]
    · simp [Ne.symm hij]
  right_inv := by
    intro x
    by_cases h : x = i
    · subst h; simp
    · by_cases h' : x = j
      · subst h'; simp [h]
      · simp [h, h']

theorem convex_measure_eq_of_zmod_lem_220 {κ I Γ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype Γ] (f : κ ≃ I) {E : I → towerBound → Γ}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) : MatrixLinearNs1134 fun ω α => E (f α) ω := by
  let g : (I → Γ) ≃ (κ → Γ) :=
    { toFun := fun h α => h (f α)
      invFun := fun h k => h (f.symm k)
      left_inv := fun h => by funext k; simp
      right_inv := fun h => by funext α; simp }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE g

theorem core_arithmetic_eq_of_zmod_lem_146 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → towerBound → ZMod m) (i j : σ) (c : ZMod m)
    (k : σ) (ω : towerBound) :
    zmodZmodDef_24 E i j c k ω = Function.update (fun α => E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i
  · subst h; simp [zmodZmodDef_24]
  · simp [zmodZmodDef_24, Function.update_of_ne h]

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) {i j : I}

theorem core_arithmetic_eq_of_zmod_lem_166 (hij : i ≠ j) (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (E : I → towerBound → ZMod (p ^ n))
    (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    zmodDef_344 S n (fun α => b (absDef_28 hij α)) (fun α => E (absDef_28 hij α)) none (some (.inr ())) =
      zmodDef_344 S n b E i j := by
  funext s
  unfold zmodDef_344
  have hU : MatrixLinearNs1134 fun ω k => zmodZmodDef_24 E i j (s : ZMod (p ^ n)) k ω := by
    have h := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898.matrix_linear_eq_lem_8256 hE hij 1 (s : ZMod (p ^ n))
    convert h using 2 with ω
    funext α
    rw [core_arithmetic_eq_of_zmod_lem_146]
    by_cases h' : α = i
    · subst h'; simp
    · simp [Function.update_of_ne h']
  rw [← Cone.core_arithmetic_eq_of_prime_zmod_lem_4 S (absDef_28 hij) hb hU]
  congr 1
  funext ω α
  rw [core_arithmetic_eq_of_zmod_lem_146, core_arithmetic_eq_of_zmod_lem_146]
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [absDef_28]
  · simp [absDef_28, hx1]
  · simp [absDef_28, Ne.symm hij]

theorem core_arithmetic_eq_lem_20184 (hij : i ≠ j) (α : Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) :
    absDef_28 hij (Equiv.swap none (some (.inr ())) α) = Equiv.swap i j (absDef_28 hij α) := by
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [absDef_28]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact (Equiv.swap_apply_of_ne_of_ne hx1 hx2).symm
  · simp [absDef_28]

theorem core_arithmetic_ne_zero_lem_268 {MatrixLinearNs540 : ℝ} {k : ℕ} (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (val_fld_2332 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ MatrixLinearNs540 ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) :
    ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      (min 1 MatrixLinearNs540 ≤ μ ∧ μ ≤ MatrixLinearNs540) ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ := by
  intro m μ h
  obtain ⟨h1, h2, h3⟩ := val_fld_2332 m μ h
  refine ⟨⟨?_, h1⟩, h2, h3⟩
  by_cases matrix_linear_eq_zero_lem_1390 : b i m μ = 0
  · have hj0 : b j m μ ≠ 0 := by
      intro hj0
      apply h
      simp [matrix_linear_eq_zero_lem_1390, hj0]
    exact (min_le_left _ _).trans (hsupp j m μ hj0).1.le
  · exact (min_le_left _ _).trans (hsupp i m μ matrix_linear_eq_zero_lem_1390).1.le

end CoreArithmeticNs2536

theorem core_arithmetic_prop_of_log_card_lem_28 (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ MatrixLinearNs540 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (h_le_hyp_5542 : 0 < MatrixLinearNs540) (E : I → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    let x := zmodDef_344 S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, norm_integral_eq_of_measurable_lem (x s) ^ 2 = sumPrimeSpectrumDef_2 p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumPrimeSpectrumDef_2 p n b - 2 * N.card * sumIntegralDef_4 p n (b i) (b j) ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N (IsPrimeExistsPred20 x) r) ^ 2) ∧
    ∀ s : ℤ, dist (zmodDef_6 p N (IsPrimeExistsPred20 x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * MatrixLinearNs540 * T := by
  have h_card_le_hyp_198 : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (CoreArithmeticNs2536.absDef_28 hij)]; exact hcard
  have h := core_arithmetic_prop_of_log_card_lem_4 S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 MatrixLinearNs540) (hi := MatrixLinearNs540) ()
    (fun α => b (CoreArithmeticNs2536.absDef_28 hij α)) N hW hT hn h_card_le_hyp_198 (fun α => hb _) (fun α => val_fld_3706 _) (fun α => hsupp _)
    hint h_step_hyp_51838 hk (CoreArithmeticNs2536.core_arithmetic_ne_zero_lem_268 b hsupp val_fld_2332) (lt_min one_pos h_le_hyp_5542) (min_le_right _ _) le_rfl
    (fun α => E (CoreArithmeticNs2536.absDef_28 hij α)) (CoreArithmeticNs2536.convex_measure_eq_of_zmod_lem_220 _ hE)
  have hnorm : sumPrimeSpectrumDef_2 p n (fun α => b (CoreArithmeticNs2536.absDef_28 hij α)) = sumPrimeSpectrumDef_2 p n b := by
    unfold sumPrimeSpectrumDef_2
    exact Fintype.sum_equiv (CoreArithmeticNs2536.absDef_28 hij) _ _ fun _ => rfl
  dsimp only at h ⊢
  rw [CoreArithmeticNs2536.core_arithmetic_eq_of_zmod_lem_166 S b hij hb E hE, hnorm] at h
  exact h

theorem core_arithmetic_prop_of_log_card_lem_2 (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ MatrixLinearNs540 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (h_le_hyp_5542 : 0 < MatrixLinearNs540) (E : I → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    dist (zmodDef_6 p N (IsPrimeExistsPred20 (zmodDef_344 S n b E i j)) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.ideal_mem_of_mvpoly_poly_lem S n b fun ω α => E (Equiv.swap i j α) ω) ≤ 2 * MatrixLinearNs540 * T := by
  have h_card_le_hyp_198 : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (CoreArithmeticNs2536.absDef_28 hij)]; exact hcard
  have h := core_arithmetic_prop_of_log_card_lem_14 S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 MatrixLinearNs540) (hi := MatrixLinearNs540) ()
    (fun α => b (CoreArithmeticNs2536.absDef_28 hij α)) N hW hT hn h_card_le_hyp_198 (fun α => hb _) (fun α => val_fld_3706 _) (fun α => hsupp _)
    hint h_step_hyp_51838 hk (CoreArithmeticNs2536.core_arithmetic_ne_zero_lem_268 b hsupp val_fld_2332) (lt_min one_pos h_le_hyp_5542) (min_le_right _ _) le_rfl
    (fun α => E (CoreArithmeticNs2536.absDef_28 hij α)) (CoreArithmeticNs2536.convex_measure_eq_of_zmod_lem_220 _ hE)
  have h_step_hyp_14074 : (Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => b (CoreArithmeticNs2536.absDef_28 hij α)) fun ω α =>
      E (CoreArithmeticNs2536.absDef_28 hij (Equiv.swap none (some (.inr ())) α)) ω) =
      Cone.ideal_mem_of_mvpoly_poly_lem S n b fun ω α => E (Equiv.swap i j α) ω := by
    rw [← Cone.core_arithmetic_eq_of_prime_zmod_lem_4 S (CoreArithmeticNs2536.absDef_28 hij) hb
      (CoreArithmeticNs2536.convex_measure_eq_of_zmod_lem_220 (Equiv.swap i j) hE)]
    congr 1
    funext ω α
    rw [CoreArithmeticNs2536.core_arithmetic_eq_lem_20184]
  rw [CoreArithmeticNs2536.core_arithmetic_eq_of_zmod_lem_166 S b hij hb E hE, h_step_hyp_14074] at h
  exact h

end AnalyticZeroFree.Field

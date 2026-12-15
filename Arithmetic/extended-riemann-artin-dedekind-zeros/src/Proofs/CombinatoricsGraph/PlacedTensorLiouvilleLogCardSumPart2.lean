module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclid2Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

namespace CoreArithmeticNs1708

def IsLogCardSumLePred4 (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (τ : CoreArithmeticNs2632 (2 * m * h) k)
    (μ : ConvexMeasureIncNs (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) (σ : ℝ), IsCoreArithmeticNePred F.d →
    (∀ α, F.val (core_arithmetic_eq_lem_4396 (L 0) (target α)) ≤ σ) →
    F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_of_matrix_lem L τ) fun e => coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) +
        h * k * q * Real.log (Fintype.card Q) * coreArithmeticDef_1420 F.d ≤
      ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev CoreArithmeticNs2162 (g k : ℕ) := {p : CoreArithmeticNs2632 g k × (ConvexMeasureIncNs g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def absDef_24 {g k : ℕ} (p : CoreArithmeticNs2162 g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem card_le_lem_156 (g : ℕ) : Fintype.card (ConvexMeasureIncNs g) = g ^ 2 := by
  simp

theorem sum_le_lem_1152 {g k : ℕ} (p : CoreArithmeticNs2162 g k) : absDef_24 p ≤ k * g ^ 2 := by
  refine (sum_le_card_nsmul _ _ k fun s _ => Nat.le_of_lt_succ (p.1.2 s).2).trans ?_
  rw [card_univ, card_le_lem_156, smul_eq_mul, mul_comm]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def combinatoricsGraphDef_182 (q : ℕ) (B : (TensorLiouvilleTellNs (2 * m * h) → Fin k → Q) → ℚ) :
    (CoreArithmeticNs2422 m → (TensorLiouvilleTellNs (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  tensorKronecker (push (fun e => coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) B) (prod_eq_lem_8 m (Fin (h * k * q) → Q))

noncomputable def IsCombinatoricsGraphLePred24 (ε : ℝ) (q : ℕ) (p : CoreArithmeticNs2162 (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - absDef_24 p) * 4 / (2 * m * h : ℕ) +
    (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem combinatorics_graph_le_lem_1026 (hε : 0 ≤ ε) (p : CoreArithmeticNs2162 (2 * m * h) k) : 0 ≤ IsCombinatoricsGraphLePred24 ε q p := by
  have : (absDef_24 p : ℝ) ≤ k * ((2 * m * h : ℕ) : ℝ) ^ 2 := by exact_mod_cast sum_le_lem_1152 p
  exact add_nonneg (div_nonneg (by nlinarith) (Nat.cast_nonneg _)) (by positivity)

theorem log_card_le_lem_34 [Nonempty Q] (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) (B : (TensorLiouvilleTellNs (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (core_arithmetic_eq_lem_4396 (combinatoricsGraphDef_182 q B) id) ≤
      F.val (core_arithmetic_eq_lem_4396 B fun e => coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) +
        h * k * q * Real.log (Fintype.card Q) * coreArithmeticDef_1420 F.d := by
  refine (F.tensor_liouville_le_lem_8 _ _ id).trans (le_of_eq ?_)
  rw [F.push', log_card_eq_lem_28, Function.id_comp, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.log_pow]
  push_cast
  ring

theorem log_sum_le_lem_202 {g : ℕ} (μ : ConvexMeasureIncNs g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  refine (sum_le_card_nsmul _ _ (k * Real.log 2) fun s _ => ?_).trans (by simp)
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s))
    (by exact_mod_cast Nat.choose_le_two_pow k (μ s))

theorem log_card_le_lem_78 [Nonempty Q] (hb : IsLogCardSumLePred4 ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ)
    (p : CoreArithmeticNs2162 (2 * m * h) k) (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) (σ : ℝ) (hF : IsCoreArithmeticNePred F.d)
    (hσ : ∀ α, F.val (core_arithmetic_eq_lem_4396 (L 0) (target α)) ≤ σ) :
    F.val (core_arithmetic_eq_lem_4396 (combinatoricsGraphDef_182 q (core_arithmetic_prop_of_matrix_lem L p.1.1)) id) ≤
      absDef_24 p / (2 * m * h : ℕ) * σ + IsCombinatoricsGraphLePred24 ε q p * Real.log (Fintype.card Q) := by
  have hb' := hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ
  have hd := log_card_le_lem_34 (q := q) F (core_arithmetic_prop_of_matrix_lem L p.1.1)
  have hc := log_sum_le_lem_202 (k := k) (fun s => (p.1.2 s : ℕ)) fun s =>
    Nat.le_of_lt_succ (p.1.2 s).2
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos two_pos hm) hh)
  have h4 : 4 * (∑ s, Real.log (k.choose (p.1.2 s))) / (2 * m * h : ℕ) ≤
      4 * (ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q)) := by
    rw [div_le_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left hu
      (by positivity : (0 : ℝ) ≤ ((2 * m * h : ℕ) : ℝ) ^ 2 * k)]
  simp only [IsCombinatoricsGraphLePred24, absDef_24, Nat.cast_sum]
  linear_combination hd + hb' + h4

theorem core_arithmetic_prop_of_sum_lem_52 [Nonempty Q] (hb : IsLogCardSumLePred4 ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ)
    {D : (CoreArithmeticNs2748 → Q) → ℚ} (hD : ∀ (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) y, F.val (core_arithmetic_eq_lem_4396 (L 0) y) ≤ F.val (core_arithmetic_eq_lem_4396 D y))
    (p : CoreArithmeticNs2162 (2 * m * h) k)
    (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)) :
    F.val (core_arithmetic_eq_lem_4396 (combinatoricsGraphDef_182 q (core_arithmetic_prop_of_matrix_lem L p.1.1)) id) ≤
      absDef_24 p / (2 * m * h : ℕ) * F.val (core_arithmetic_eq_lem_4396 (card_le_lem_4 m D) id) +
      IsCombinatoricsGraphLePred24 ε q p * F.val (core_arithmetic_eq_lem_4396 (expDef_2 (IsAbsIffPred6 m) IsTensorLiouvilleLtPred6 (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs0, artin_galois_eq_lem_3870, hsg⟩ := F.core_arithmetic_lt_of_matrix_lem (tensor_liouville_ne_zero_lem_46 hm)
  have hU := Real.log_natCast_nonneg (Fintype.card Q)
  have key : ∀ s' > s, F.val (core_arithmetic_eq_lem_4396 (combinatoricsGraphDef_182 q (core_arithmetic_prop_of_matrix_lem L p.1.1)) id) ≤ absDef_24 p / (2 * m * h : ℕ) *
      F.val (core_arithmetic_eq_lem_4396 (card_le_lem_4 m D) id) + IsCombinatoricsGraphLePred24 ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs0.trans_lt hs'
    have hi : 0 ≤ s'⁻¹ := inv_nonneg.2 h0.le
    have hoff := tensor_liouville_prop_lem_210 F h0 fun e he =>
      (artin_galois_eq_lem_3870 e he).trans (mul_le_mul_of_nonneg_right hs'.le (tensor_liouville_ne_zero_lem_46 hm e he).le)
    have := log_card_le_lem_78 hb hm hh hu L p (F.tensorLiouvilleDef_6 s'⁻¹ hi)
      (s'⁻¹ * F.val (core_arithmetic_eq_lem_4396 (card_le_lem_4 m D) id)) hoff
      fun α => by
        rw [LogPlacedTensorCost.tensor_liouville_le_lem_36]
        exact mul_le_mul_of_nonneg_left ((hD F _).trans (tensor_liouville_le_lem_144 F D α)) hi
    rw [LogPlacedTensorCost.tensor_liouville_le_lem_36, inv_mul_le_iff₀ h0, mul_add, mul_left_comm,
      mul_inv_cancel_left₀ h0.ne'] at this
    linarith
  refine (ge_of_tendsto (x := 𝓝[>] s)
    ((Continuous.tendsto (f := fun s' : ℝ => _ + _ * s') (by fun_prop) s).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun s' hs' => key s' hs')).trans ?_
  have := mul_le_mul_of_nonneg_left (hsg _ hU) (combinatorics_graph_le_lem_1026 (q := q) hε p)
  linarith

end CoreArithmeticNs1708

end PlacedTensorLiouville

module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNePart2
public import Proofs.ConvexMeasure.HeightsSumMemDisjointPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs638SumLe740Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
theorem sum_mem_lem_720 (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4)
    (hl : ∀ x ∈ Λ, 0 < x ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 η x ≤ l) :
    ZmodZmodStruct (absDef_114 𝒥) (∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η)
      (∑ x ∈ Λ, MatrixLinearNs370.lo η x * MatrixLinearNs370.absDef_16 η) l :=
  CombinatoricsGraphNs638.convex_measure_prop_lem_1608 𝒥 l hη hl
omit [Fact p.Prime] [NeZero p] in
theorem prime_sum_le_lem_16 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (a : σ × Fin n → ℝ≥0)
    (ha : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (η : ℝ) (Λ : Finset ℝ)
      (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) (l : ℝ),
      𝒥.IsCardZmodLePred → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 η x ≤ l) →
      2 * k + 8 ≤ p →
      IsPolynomialRingsEqPred228 (absDef_114 𝒥) (∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η) α γ a k
        (η * (n * ∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η) +
          c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := open CombinatoricsGraphNs638 in by
  obtain ⟨b, c, hc, hb, hm, hs⟩ := core_arithmetic_prop_of_sum_lem_94 coeff_ne_zero_of_val_lem ha
  refine ⟨2 * n * k * (2 + 2 * n + n * (∑ q, a q : ℝ)), ?_⟩
  intro p _ _ W η Λ 𝒥 l hK hη val_fld_128 hl hk E N β χ s hE hN hβ h_supp_hyp_2
  have h_step_hyp_24042 : ∀ x m, core_arithmetic_eq_of_matrix_lem_476 (fun j => MatrixLinearNs2798 η Λ a (α, x, j)) (m + 1) ≤
      core_arithmetic_eq_of_matrix_lem_476 (fun j => MatrixLinearNs2798 η Λ a (γ, x, j)) m := fun x m => by
    simp only [convex_measure_eq_lem_3064]
    exact mul_le_mul_of_nonneg_right (ha m).2.2 (by positivity)
  have key v : 𝒥.comb (Function.update E α fun ω => E α ω + N v * E γ ω) (MatrixLinearNs2798 η Λ a) =
      𝒥.comb (poly_eq_lem_2 E α γ (zmodZmodDef_120 (N v))) (MatrixLinearNs2798 η Λ a) := by
    obtain ⟨χ', h'⟩ := zmod_ne_lem_94 (N v)
    simpa using core_arithmetic_eq_of_zmod_lem_258 hE coeff_ne_zero_of_val_lem 𝒥 isUnit_one h' h_step_hyp_24042
  obtain ⟨χ', h'⟩ := convex_measure_prop_lem_20 h_supp_hyp_2
  set T := Finset.univ.map ⟨fun v => zmodZmodDef_120 (N v), hN⟩
  have hT : T.card = k := by simp [T]
  have MatrixLinearNs1958 := combinatorics_graph_prop_of_card_sum_lem_4 𝒥 hE coeff_ne_zero_of_val_lem hK hη val_fld_128 hl
    (fun x m => by simp only [abelian_heights_eq_lem_3072, convex_measure_eq_lem_3064, hb, sub_self]) hc (hs η Λ) (T := T) (hT ▸ hk) s
  simp only [hT] at MatrixLinearNs1958
  have := combinatorics_graph_le_lem_848 (n := n) (k := k) (p := p) (by positivity : (0 : ℝ) ≤ ∑ q, (a q : ℝ))
    (card_le_lem_356 hη val_fld_128 hl) ((sum_le_of_zmod_lem_52 T _ s).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      card_sum_le_lem_52 𝒥 (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem t) hη val_fld_128 hl a).trans_eq (by rw [nsmul_eq_mul, hT])))
  have core_arithmetic_mem_lem_832 : ∑ j, (c j : ℝ) ≤ n :=
    (Finset.sum_le_card_nsmul _ _ 1 fun j _ => by exact_mod_cast hc j).trans_eq (by simp)
  have := mul_le_mul_of_nonneg_right core_arithmetic_mem_lem_832 (mul_nonneg hη.le
    (Finset.sum_nonneg (s := Λ) fun x _ =>
      mul_nonneg (sq_nonneg (MatrixLinearNs370.lo η x)) (log_exp_le_lem_174 hη val_fld_128)))
  simp only [convex_measure_eq_of_zmod_lem_128, key]
  refine le_of_le_of_eq ?_ (congrArg₂ CoreArithmeticNs3666.tensorLiouvilleDef_126 (combinatorics_graph_eq_of_inj_zmod_lem hN
    (fun t => 𝒥.comb (poly_eq_lem_2 E α γ t) (MatrixLinearNs2798 η Λ a)) s) (core_arithmetic_eq_of_zmod_lem_258 hE coeff_ne_zero_of_val_lem 𝒥 hβ h' h_step_hyp_24042)).symm
  rw [sum_le_lem_372 𝒥 hE, hm]
  linarith
end PlacedTensorLiouville.Heights

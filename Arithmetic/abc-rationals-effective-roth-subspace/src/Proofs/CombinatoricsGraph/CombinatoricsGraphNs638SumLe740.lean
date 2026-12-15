module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs638InjZmodEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
open CoreArithmeticNs3666 MatrixLinearNs370 Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω δ => E δ ω)
include hE

theorem sum_le_lem_740 {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 h (𝒥.comb E b) + ∑ x ∈ S, CoreArithmeticNs3666.tensorLiouvilleDef_126 h (𝒥.comb E (P x)) ≤
      CoreArithmeticNs3666.tensorLiouvilleDef_126 h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_left_comm b, 𝒥.combinatorics_graph_eq_lem_6112 E (P x) _ hE]
    linarith [convex_measure_le_lem_3684 h (𝒥.comb E (P x)) (𝒥.comb E (b + ∑ x ∈ S, P x))]

theorem card_le_of_zmod_lem_32 (coeff_ne_zero_of_val_lem : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, abelian_heights_eq_lem_3072 α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * sum_eq_lem_32 η b w ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) w) s) (𝒥.comb (poly_eq_lem_2 E α γ s) b) := by
  have const : ∀ t, 𝒥.comb (poly_eq_lem_2 E α γ t) b = 𝒥.comb E b := fun t =>
    core_arithmetic_eq_of_zmod_lem_68 hE coeff_ne_zero_of_val_lem 𝒥 t fun l m => NNReal.coe_le_coe.1 (sub_nonpos.1 (hb l m).le)
  refine le_trans (le_of_eq ?_) (sum_le_of_zmod_lem_4 T _ s _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [const s, ← const v, sum_eq_lem_1476 𝒥 (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem v), sum_mem_lem_1064]

theorem combinatorics_graph_prop_of_card_sum_lem_4 (coeff_ne_zero_of_val_lem : α ≠ γ) (hK : 𝒥.IsCardZmodLePred) (hη : 0 < η) (val_fld_128 : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ polynomial_rings_prop_lem_12 η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, abelian_heights_eq_lem_3072 α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • val_exists_lem α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) w) s
    T.card * sum_eq_lem_32 η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * absDef_16 η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * L) / p) ≤
      CoreArithmeticNs3666.tensorLiouvilleDef_126 h (𝒥.comb (poly_eq_lem_2 E α γ s) w) := by
  intro h
  set P := fun x : Λ × Fin n => c x.2 • (lo η x.1).toNNReal • val_exists_lem α γ x.1 x.2
  have parts : ∀ x, T.card * sum_eq_lem_32 η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * absDef_16 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * L) / p ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 h (𝒥.comb (poly_eq_lem_2 E α γ s) (P x)) := by
    intro x
    have split : P x + (b + ∑ y ∈ Finset.univ.erase x, P y) = w := by
      rw [hw, add_left_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have IsCombinatoricsGraphLtPred14 : ∀ l m, abelian_heights_eq_lem_3072 α γ (b + ∑ y ∈ Finset.univ.erase x, P y) l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [convex_measure_eq_of_disjoint_lem_38, hb, sum_mem_lem_292, P, core_arithmetic_eq_lem_20648, core_arithmetic_eq_lem_2638 coeff_ne_zero_of_val_lem, zero_add]
    have := combinatorics_graph_prop_of_card_zmod_lem_2 𝒥 hE coeff_ne_zero_of_val_lem hK hη val_fld_128 x.1 x.2 (hl _ x.1.2) (hc x.2) (fun l m => by rw [IsCombinatoricsGraphLtPred14]; positivity)
      (by
        rw [IsCombinatoricsGraphLtPred14]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [ite_eq_right fun e => Finset.ne_of_mem_erase hy (Prod.ext e.1.symm (Fin.ext e.2.symm))]
        simp) hT s
    dsimp only at this
    rwa [split] at this
  have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => parts x
  have norm : sum_eq_lem_32 η w w = sum_eq_lem_32 η b w + ∑ x, sum_eq_lem_32 η (P x) w := by
    nth_rw 1 [hw]
    rw [core_arithmetic_eq_lem_11610, sum_mem_lem_2008]
  have deg : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * absDef_16 η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * absDef_16 η) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul, ← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have PolynomialRingsNs1186 := sum_le_lem_740 𝒥 (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem s) Finset.univ b P h
  rw [← hw] at PolynomialRingsNs1186
  have := card_le_of_zmod_lem_32 𝒥 hE coeff_ne_zero_of_val_lem hb w T s
  rw [norm, mul_add]
  linarith

theorem card_sum_le_lem_52 (hη : 0 < η) (val_fld_128 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ polynomial_rings_prop_lem_12 η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (𝒥.comb E (MatrixLinearNs2798 η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (sum_le_lem_504 𝒥 hE (log_exp_le_lem_174 hη val_fld_128) (convex_measure_le_lem_4110 hη val_fld_128) _).trans ?_
  gcongr
  have core_arithmetic_prop_of_inj_lem_46 : ∑ l : Λ, lo η l ≤ Λ.card * L := by
    rw [Finset.sum_coe_sort Λ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (convex_measure_le_lem_3348 hη (hl x hx).1).trans (hl x hx).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left core_arithmetic_prop_of_inj_lem_46 (by positivity))
  simp only [Fintype.sum_prod_type, MatrixLinearNs2798, NNReal.coe_mul, sum_le_lem_178 val_fld_128 fun x hx => (hl x hx).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit hE

theorem card_le_lem_356 (hη : 0 < η) (val_fld_128 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ polynomial_rings_prop_lem_12 η x ≤ L) :
    0 ≤ Λ.card * L := by
  rw [← nsmul_eq_mul]
  refine (Finset.sum_nonneg fun x hx => (convex_measure_le_lem_4258 val_fld_128 (hl x hx).1).le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (convex_measure_le_lem_3348 hη (hl x hx).1).trans (hl x hx).2

theorem combinatorics_graph_le_lem_848 {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (h_log_supp_eq_hyp_4 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ p.cast_nonneg
  calc _ = 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + H * (m * L)) := by ring
    _ ≤ 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + k * (n * (S * (m * L))) * (m * L)) := by gcongr
    _ = 2 * n * k * ((2 + 2 * n) * m + n * S * m ^ 2) * L ^ 2 := by ring
    _ ≤ 2 * n * k * ((2 + 2 * n) * (m + 1) ^ 2 + n * S * (m + 1) ^ 2) * L ^ 2 := by
      gcongr <;> nlinarith
    _ = _ := by ring

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs638

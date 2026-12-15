module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs638InjZmodEqPart2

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
  induction S using Finset.cons_induction generalizing b with
  | empty => simp
  | cons i S hi ih =>
    have step := CoreArithmeticNs3666.convex_measure_le_lem_3684 h (𝒥.comb E b) (𝒥.comb E (P i))
    rw [← 𝒥.combinatorics_graph_eq_lem_6112 E _ _ hE] at step
    have := ih (b + P i)
    rw [Finset.sum_cons, Finset.sum_cons, ← add_assoc b]
    linarith

theorem card_le_of_zmod_lem_32 (coeff_ne_zero_of_val_lem : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, abelian_heights_eq_lem_3072 α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * sum_eq_lem_32 η b w ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) w) s) (𝒥.comb (poly_eq_lem_2 E α γ s) b) := by
  have hle : ∀ l m, core_arithmetic_eq_of_matrix_lem_476 (fun j => b (α, l, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => b (γ, l, j)) m := fun l m => by
    have e := hb l m
    rw [abelian_heights_eq_lem_3072, sub_eq_zero] at e
    exact NNReal.coe_le_coe.1 e.le
  have key : ∀ t, CoreArithmeticNs3666.tensorLiouvilleDef_126 (𝒥.comb (poly_eq_lem_2 E α γ t) w) (𝒥.comb (poly_eq_lem_2 E α γ s) b) = sum_eq_lem_32 η b w :=
    fun t => by
      rw [core_arithmetic_eq_of_zmod_lem_68 hE coeff_ne_zero_of_val_lem 𝒥 s hle, ← core_arithmetic_eq_of_zmod_lem_68 hE coeff_ne_zero_of_val_lem 𝒥 t hle,
        sum_eq_lem_1476 𝒥 (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem t), sum_mem_lem_1064]
  refine le_trans (le_of_eq ?_) (sum_le_of_zmod_lem_4 T _ s _)
  simp only [key, Finset.sum_const, nsmul_eq_mul]

theorem combinatorics_graph_prop_of_card_sum_lem_4 (coeff_ne_zero_of_val_lem : α ≠ γ) (hK : 𝒥.IsCardZmodLePred) (hη : 0 < η) (val_fld_128 : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ polynomial_rings_prop_lem_12 η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, abelian_heights_eq_lem_3072 α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • val_exists_lem α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) w) s
    T.card * sum_eq_lem_32 η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * absDef_16 η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h * L) / p) ≤
      CoreArithmeticNs3666.tensorLiouvilleDef_126 h (𝒥.comb (poly_eq_lem_2 E α γ s) w) := by
  dsimp only
  obtain ⟨P, hP⟩ : ∃ P : Λ × Fin n → σ × Λ × Fin n → ℝ≥0,
      P = fun x => c x.2 • (lo η x.1).toNNReal • val_exists_lem α γ x.1 x.2 := ⟨_, rfl⟩
  have hw' : w = b + ∑ x, P x := by rw [hw, hP]
  have part : ∀ x : Λ × Fin n,
      (T.card : ℝ) * sum_eq_lem_32 η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * absDef_16 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 +
        CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) w) s) * L) / p ≤
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) w) s) (𝒥.comb (poly_eq_lem_2 E α γ s) (P x)) := by
    intro x
    obtain ⟨R, hR⟩ : ∃ R, R = b + ∑ y ∈ Finset.univ.erase x, P y := ⟨_, rfl⟩
    have split : c x.2 • (lo η x.1).toNNReal • val_exists_lem α γ x.1 x.2 + R = w := by
      rw [hw', hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hP]
      abel
    have matrixDef_32 : ∀ l m, abelian_heights_eq_lem_3072 α γ R l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [hR, hP, convex_measure_eq_of_disjoint_lem_38, sum_mem_lem_292, core_arithmetic_eq_lem_20648, core_arithmetic_eq_lem_2638 coeff_ne_zero_of_val_lem, hb, zero_add]
    have pb := combinatorics_graph_prop_of_card_zmod_lem_2 𝒥 hE coeff_ne_zero_of_val_lem hK hη val_fld_128 x.1 x.2 (hl x.1 x.1.2) (hc x.2) (R := R)
      (fun l m => by rw [matrixDef_32]; exact Finset.sum_nonneg fun y _ => by positivity)
      (by
        rw [matrixDef_32]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        have hc0 : ¬ (x.1 = y.1 ∧ (x.2 : ℕ) = y.2) := fun e =>
          hyx (Prod.ext e.1.symm (Fin.ext e.2.symm))
        simp only [hc0, ↓reduceIte, mul_zero]) hT s
    dsimp only at pb
    rw [split] at pb
    have hPx : P x = c x.2 • (lo η x.1).toNNReal • val_exists_lem α γ x.1 x.2 := by rw [hP]
    rw [hPx, core_arithmetic_eq_lem_20946, core_arithmetic_eq_lem_20946]
    rw [core_arithmetic_eq_lem_20946, core_arithmetic_eq_lem_20946] at pb
    linarith
  have parts := sum_le_lem_740 𝒥 (matrix_linear_prop_of_zmod_lem_22 hE coeff_ne_zero_of_val_lem s) Finset.univ b P
    (sumDef_12 T (fun v => 𝒥.comb (poly_eq_lem_2 E α γ v) w) s)
  rw [← hw'] at parts
  have IsAbelianHeightsLePred24 := card_le_of_zmod_lem_32 𝒥 hE coeff_ne_zero_of_val_lem hb w T s
  have tot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => part x
  have IsProdLePred14 : sum_eq_lem_32 η (b + ∑ x, P x) w = sum_eq_lem_32 η b w + ∑ x, sum_eq_lem_32 η (P x) w := by
    rw [core_arithmetic_eq_lem_11610, sum_mem_lem_2008]
  rw [← hw'] at IsProdLePred14
  have cs : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * absDef_16 η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * absDef_16 η) := by
    rw [← Finset.sum_coe_sort Λ, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cs, Finset.sum_const,
    Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul] at tot
  rw [IsProdLePred14, mul_add]
  push_cast at tot ⊢
  linarith

theorem card_sum_le_lem_52 (hη : 0 < η) (val_fld_128 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ polynomial_rings_prop_lem_12 η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (𝒥.comb E (MatrixLinearNs2798 η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (sum_le_lem_504 𝒥 hE (log_exp_le_lem_174 hη val_fld_128) (convex_measure_le_lem_4110 hη val_fld_128) _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hlo : ∀ l : Λ, ((lo η l).toNNReal : ℝ) ≤ L := fun l => by
    rw [sum_le_lem_178 val_fld_128 (fun x hx => (hl x hx).1)]
    exact (convex_measure_le_lem_3348 hη (hl l l.2).1).trans (hl l l.2).2
  calc ∑ q, (MatrixLinearNs2798 η Λ a q : ℝ) ≤ ∑ q : σ × Λ × Fin n, (a (q.1, q.2.2) : ℝ) * L :=
        Finset.sum_le_sum fun q _ => by
          simp only [MatrixLinearNs2798, NNReal.coe_mul]
          exact mul_le_mul_of_nonneg_left (hlo q.2.1) (a _).2
    _ = (∑ q, (a q : ℝ)) * (Λ.card * L) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

omit hE

theorem card_le_lem_356 (hη : 0 < η) (val_fld_128 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ polynomial_rings_prop_lem_12 η x ≤ L) :
    0 ≤ Λ.card * L := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _)
      ((convex_measure_le_lem_4258 val_fld_128 (hl x hx).1).le.trans ((convex_measure_le_lem_3348 hη (hl x hx).1).trans (hl x hx).2))

theorem combinatorics_graph_le_lem_848 {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (h_log_supp_eq_hyp_4 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hL : 0 ≤ L := by
    by_contra hL
    nlinarith
  have h1 : H * L ≤ k * (n * (S * (m * L))) * L := mul_le_mul_of_nonneg_right hH hL
  rw [← mul_div_assoc]
  gcongr ?_ / _
  have key : 0 ≤ (2 * n * k * L ^ 2 : ℝ) * ((2 + 2 * n) * (m ^ 2 + m + 1) + n * S * (2 * m + 1)) :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hS) (by positivity)))
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hmn]

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs638

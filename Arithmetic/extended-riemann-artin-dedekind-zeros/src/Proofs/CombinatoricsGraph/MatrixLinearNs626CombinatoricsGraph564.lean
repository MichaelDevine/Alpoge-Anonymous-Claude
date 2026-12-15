module
public import Proofs.CombinatoricsGraph.MatrixLinearNs626MatrixLinearNs972
public import Proofs.CoreArithmetic.MatrixLinearNs626ConvexMeasure860
public import Proofs.MatrixLinear.MatrixLinearNs626MatrixLePred28
public import Proofs.CombinatoricsGraph.MatrixLinearNs626LogExpCard

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ArtinDedekindLSeries.Filter.MatrixLinearNs626

def combinatoricsGraphDef_564 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (κ : ℕ) (s : ℝ)
    (a : Fin κ → Fin (i + 1) → ℤ) : ℝ :=
  ∑ k, (∑ m, (matrix_linear_exists_lem r v h *ᵥ fun l => (a k l : ℝ)) m ^ 2) / (2 * s ^ 2)

theorem sum_lt_lem_142 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : 0 < sd r v l :=
  lt_of_lt_of_le (by positivity) (matrix_linear_le_lem_732 r v l)

theorem sum_eq_lem_968 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (a : α → ℝ)
    (f : α → β → γ → ℝ) :
    ∑ x, a x * ∑ y, ∑ z, f x y z = ∑ z, ∑ x, a x * ∑ y, f x y z := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem log_le_lem_1128 {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    Real.log (N * x + 1) ≤ Real.log N + Real.log x + 1 / x := by
  have val_fld_4070 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 := hx.ne'
  have h_abs_le_hyp_118 : 0 ≤ (N : ℝ) * x := mul_nonneg (by linarith) hx.le
  have h1 : Real.log (N * x + 1) ≤ Real.log (N * (x + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have h2 : Real.log (N * (x + 1)) = Real.log N + Real.log (x + 1) :=
    Real.log_mul (by positivity) (by linarith)
  have h3 : Real.log ((x + 1) / x) ≤ (x + 1) / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) hx)
  rw [Real.log_div (by linarith) hx0] at h3
  have h4 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
  linarith

theorem log_le_of_abs_lem_22 {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r κ : ℕ}
    (T : Ω → Fin κ → Fin (r + 1) → ℤ) {s : ℝ} (hs : 0 < s) (v : Fin 3) {i : ℕ}
    (h : i + 1 ≤ r + 1) :
    PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω => fun (k : Fin κ) (m : Fin (i + 1)) => wittSubspaceDef_30 v (T ω k) (Fin.castLE h m)) ≤
      (∑ ω, ∑ k, (∑ m : Fin (i + 1),
        ((MatrixLinearNs298 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE h m) ^ 2) / (2 * s ^ 2)) /
        Fintype.card Ω +
      κ * ∑ m : Fin (i + 1),
        Real.log (s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1) := by
  classical
  set Y : Ω → Fin κ → Fin (i + 1) → ℤ :=
    fun ω => fun (k : Fin κ) (m : Fin (i + 1)) => wittSubspaceDef_30 v (T ω k) (Fin.castLE h m) with hY
  have hΦ : ∀ ω, combinatoricsGraphDef_564 r v h κ s (Y ω) = ∑ k, (∑ m : Fin (i + 1),
      ((MatrixLinearNs298 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE h m) ^ 2) / (2 * s ^ 2) := by
    intro ω
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : (fun l => ((Y ω k l : ℤ) : ℝ)) =
        fun l => wittSubspaceDef_30 v (fun j => (T ω k j : ℝ)) (Fin.castLE h l) := by
      funext l
      exact matrix_linear_eq_lem_3926 v (T ω k) (Fin.castLE h l)
    rw [e, matrix_linear_eq_lem_5244]
  have hdiag : ∀ m, matrix_linear_exists_lem r v h m m ≠ 0 := fun m => by
    rw [matrix_linear_eq_lem_11902]
    exact one_div_ne_zero (sum_lt_lem_142 r v _).ne'
  have hfac : ∀ m : Fin (i + 1), s / |matrix_linear_exists_lem r v h m m| * Real.sqrt (2 * Real.pi) + 1 =
      s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1 := by
    intro m
    rw [matrix_linear_eq_lem_11902, abs_of_pos (one_div_pos.2 (sum_lt_lem_142 r v _)), div_div_eq_mul_div, div_one]
  have h_le_hyp_11566 : ∀ m : Fin (i + 1), 0 < s / |matrix_linear_exists_lem r v h m m| * Real.sqrt (2 * Real.pi) + 1 := by
    intro m
    have : 0 ≤ s / |matrix_linear_exists_lem r v h m m| * Real.sqrt (2 * Real.pi) :=
      mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  set S := Finset.univ.image Y with h_step_hyp_43226
  have hS : ∀ ω, Y ω ∈ S := fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hG := log_exp_card_le_lem_42 Y S hS (combinatoricsGraphDef_564 r v h κ s)
  have matrix_linear_eq_lem_5150 : ∀ a, Real.exp (-combinatoricsGraphDef_564 r v h κ s a) = ∏ k, convexMeasureDef_860 (matrix_linear_exists_lem r v h) s (a k) := by
    intro a
    unfold combinatoricsGraphDef_564 convexMeasureDef_860
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [neg_div]
  set B := ∏ m, (s / |matrix_linear_exists_lem r v h m m| * Real.sqrt (2 * Real.pi) + 1) with hB
  have hsum : ∑ a ∈ S, Real.exp (-combinatoricsGraphDef_564 r v h κ s a) ≤ B ^ κ := by
    calc ∑ a ∈ S, Real.exp (-combinatoricsGraphDef_564 r v h κ s a) = ∑ a ∈ S, ∏ k, convexMeasureDef_860 (matrix_linear_exists_lem r v h) s (a k) :=
          Finset.sum_congr rfl fun a _ => matrix_linear_eq_lem_5150 a
      _ ≤ ∑ a ∈ Fintype.piFinset (fun k => S.image (fun a => a k)),
            ∏ k, convexMeasureDef_860 (matrix_linear_exists_lem r v h) s (a k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha
            rw [Fintype.mem_piFinset]
            exact fun k => Finset.mem_image_of_mem _ ha
          · intro a _ _
            exact Finset.prod_nonneg fun k _ => (Real.exp_pos _).le
      _ = ∏ k, ∑ b ∈ S.image (fun a => a k), convexMeasureDef_860 (matrix_linear_exists_lem r v h) s b :=
          (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _k : Fin κ, B :=
          Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun b _ => (Real.exp_pos _).le)
            fun k _ => sqrt_abs_le_of_matrix_lem_4 (matrix_linear_exists_lem r v h) (fun k l artin_galois_exists_lem_838 => matrix_linear_eq_zero_lem_188 r v h artin_galois_exists_lem_838) hdiag hs _
      _ = B ^ κ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < ∑ a ∈ S, Real.exp (-combinatoricsGraphDef_564 r v h κ s a) := by
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    exact Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y ω, hS ω⟩
  have diff_on_diff_exists_lem_8 : Real.log (∑ a ∈ S, Real.exp (-combinatoricsGraphDef_564 r v h κ s a)) ≤
      κ * ∑ m : Fin (i + 1),
        Real.log (s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1) := by
    calc Real.log (∑ a ∈ S, Real.exp (-combinatoricsGraphDef_564 r v h κ s a)) ≤ Real.log (B ^ κ) :=
          Real.log_le_log hpos hsum
      _ = κ * Real.log B := Real.log_pow _ _
      _ = _ := by
          rw [hB, Real.log_prod fun m _ => (h_le_hyp_11566 m).ne']
          congr 1
          exact Finset.sum_congr rfl fun m _ => by rw [hfac m]
  rw [Finset.sum_congr rfl fun ω _ => hΦ ω] at hG
  linarith

theorem log_prop_of_card_sum_lem {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r κ : ℕ}
    (T : Ω → Fin κ → Fin (r + 1) → ℤ) {s : ℝ} (hs : 0 < s) :
    ∑ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin r, PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω => fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
        wittSubspaceDef_30 v (T ω k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
      r * ((∑ ω, MatrixLinearNs972 r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) / Fintype.card Ω) +
      κ * ∑ v, polynomial_rings_exists_lem_10 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
        Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1) := by
  set c : ℝ := (Fintype.card Ω : ℝ) with hc
  let X : Fin 3 → Fin r → Ω → ℝ := fun v i ω => ∑ k, (∑ m : Fin ((i : ℕ) + 1),
      ((MatrixLinearNs298 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE (Nat.succ_le_succ i.2.le) m) ^ 2) /
        (2 * s ^ 2)
  have core_arithmetic_exists_lem_630 : ∀ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin r, PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω => fun (k : Fin κ)
      (l : Fin ((i : ℕ) + 1)) => wittSubspaceDef_30 v (T ω k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
      polynomial_rings_exists_lem_10 v * ∑ i : Fin r, ((∑ ω, X v i ω) / c + κ * ∑ m : Fin ((i : ℕ) + 1),
        Real.log (s * sd r v (Fin.castLE (Nat.succ_le_succ i.2.le) m) *
          Real.sqrt (2 * Real.pi) + 1)) := by
    intro v
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => log_le_of_abs_lem_22 T hs v (Nat.succ_le_succ i.2.le)) (abs_le_lem_52 v).le
  refine (Finset.sum_le_sum fun v _ => core_arithmetic_exists_lem_630 v).trans (le_of_eq ?_)
  have matrix_linear_exists_lem_288 : ∀ ω, ∑ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin r, X v i ω =
      r * (MatrixLinearNs972 r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) := by
    intro ω
    simp only [X]
    rw [sum_eq_lem_968]
    unfold MatrixLinearNs972
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∀ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin r, (∑ m : Fin ((i : ℕ) + 1),
        ((MatrixLinearNs298 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE (Nat.succ_le_succ i.2.le) m) ^ 2) /
          (2 * s ^ 2) = polynomial_rings_exists_lem_10 v * (∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
            ((MatrixLinearNs298 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) l ^ 2) / (2 * s ^ 2) := by
      intro v
      rw [← Finset.sum_div,
        sum_eq_lem_1376 r (fun l => ((MatrixLinearNs298 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) l ^ 2), mul_div_assoc]
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, matrix_linear_eq_of_sum_lem_6]
    ring
  have h_eq_hyp_8354 : ∑ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin r, (∑ ω, X v i ω) / c =
      r * ((∑ ω, MatrixLinearNs972 r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) / c) := by
    have e : ∀ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin r, (∑ ω, X v i ω) / c =
        (polynomial_rings_exists_lem_10 v * ∑ i : Fin r, ∑ ω, X v i ω) / c := by
      intro v
      rw [← Finset.sum_div, mul_div_assoc]
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, sum_eq_lem_968 polynomial_rings_exists_lem_10 X,
      Finset.sum_congr rfl fun ω _ => matrix_linear_exists_lem_288 ω, ← Finset.mul_sum, mul_div_assoc]
  have e2 : ∀ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin r, ((∑ ω, X v i ω) / c + κ * ∑ m : Fin ((i : ℕ) + 1),
      Real.log (s * sd r v (Fin.castLE (Nat.succ_le_succ i.2.le) m) *
        Real.sqrt (2 * Real.pi) + 1)) =
      polynomial_rings_exists_lem_10 v * ∑ i : Fin r, (∑ ω, X v i ω) / c + κ * (polynomial_rings_exists_lem_10 v * ∑ l : Fin (r + 1),
        ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1)) := by
    intro v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_eq_lem_1376 r (fun l => Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1))]
    ring
  rw [Finset.sum_congr rfl fun v _ => e2 v, Finset.sum_add_distrib, h_eq_hyp_8354, ← Finset.mul_sum]

end ArtinDedekindLSeries.Filter.MatrixLinearNs626

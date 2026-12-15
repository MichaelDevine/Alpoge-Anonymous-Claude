module
public import Proofs.MatrixLinear.MatrixLinearNs344NormLe12Part2
public import Proofs.MatrixLinear.MatrixLinearNs344MatrixLinearMemPart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs344CombinatoricsGraphEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleConvexMeasureEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906Part2

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs2026 ConvexMeasureNs826 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem core_arithmetic_eq_lem_13674 {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = convexMeasureDef_578 K (-1) (-1) n H := by
  have hQ : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have log_height_le_lem_26 : (i : ℤ) / (p ^ q : ℕ) = -H - 1 + (p ^ J * k : ℕ) :=
    le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hQ).2 (by linarith)))
      ((Int.le_ediv_iff_mul_le hQ).2 (by linarith))
  rw [← Int.cast_natCast, ← Ring.choose_natCast, combinatorics_graph_eq_lem_2512 K p, log_height_le_lem_26, combinatorics_graph_eq_lem_3716 K p _ hn]
  simp only [convexMeasureDef_578]
  ring_nf

variable (T : MatrixLinearNs1560 M) (G : CoreArithmeticNs506 M) {CoreArithmeticNs3500 : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem core_arithmetic_le_lem_6406 (h₁ : ∀ i, G.core_arithmetic_le_lem_36 i ≤ CoreArithmeticNs3500 i) (h₂ : ∀ i, CoreArithmeticNs3500 i ≤ G.core_arithmetic_le_lem_36 (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (IsSumExistsPred28 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.suppSumProdDef (H + 1))
    (h_lt_hyp_576 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ CoreArithmeticNs3500 H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ ArtinGaloisNs2700 G CoreArithmeticNs3500 N := by
  rw [CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_532]
  intro x hx
  rw [matrix_linear_iff_lem_936] at hx ⊢
  obtain ⟨f, hf, hs⟩ := sum_iff_lem_72.1 hx
  rw [matrix_linear_mem_lem_2462] at hf
  have hR' : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by simp [hR]
  have key := sum_mem_lem_668 G h₁ h₂ (f := f) (c := convexMeasureDef_578 K (-1) (-1) n) (T := N)
    (b := fun j : Fin (2 * T.R + d) => (((j : ℕ).choose (p ^ q * n) : ℕ) : K)) fun H hH j => by
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1)) with h | h
      · refine .inl (matrix_linear_le_lem_818 ((T.x₀.anti ?_).trans (IsSumExistsPred28 H hH)) (hf.1 j).1)
        exact_mod_cast (by linarith : ((p ^ q : ℕ) * (H + 1) : ℤ) ≤ T.R - ((j : ℕ) : ℤ))
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) with h' | h'
      · exact .inr (.inr (core_arithmetic_eq_lem_13674 p hn h h'))
      refine .inr (.inl (matrix_linear_le_lem_818 ((T.x'.anti ?_).trans (h_lt_hyp_576 H hH)) (hf.1 j).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) := by
        have e : ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) = 2 * T.R + d - 1 - (j : ℕ) := by have := j.isLt; omega
        linarith
      exact_mod_cast this
  rw [← hs, ← add_sub_cancel (co (p ^ q * n) f) ((G.polynomial_rings_eq_lem_74 _).1 _)]
  exact add_mem (matrix_linear_le_lem_818 le_sup_left (hf.2 _)) (matrix_linear_le_lem_818 le_sup_right key)
end Integer

theorem card_le_lem_862 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.matrixLinearDef_58 f ≤ P' ⊔ B) :
    ConvexMeasureNs2062.rel (P.matrixLinearDef_58 f : M.Sub Unit) P' ≤ matrixLinearDef_900 P - matrixLinearDef_900 Y + matrixLinearDef_900 B := by
  have h_step_hyp_31808 : Y.matrixLinearDef_58 f ≤ P.matrixLinearDef_58 f := (CoreArithmeticNs170.Sub.submodule_eq_lem_330 f).monotone_l hY
  have h₁ : ConvexMeasureNs2062.rel (P.matrixLinearDef_58 f : M.Sub Unit) (Y.matrixLinearDef_58 f) = matrixLinearDef_900 (P.matrixLinearDef_58 f) - matrixLinearDef_900 (Y.matrixLinearDef_58 f) := by
    rw [ConvexMeasureNs2062.rel, inf_eq_right.2 h_step_hyp_31808]; rfl
  have h₂ : ConvexMeasureNs2062.rel (Y.matrixLinearDef_58 f : M.Sub Unit) P' ≤ matrixLinearDef_900 B := by
    refine (ConvexMeasureNs2062.convex_measure_le_lem_2076 h P').trans ?_
    rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, sup_right_comm, sup_idem, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]
    linarith [core_arithmetic_le_lem_4348 P' B]
  linarith [ConvexMeasureNs2062.convex_measure_le_lem_2974 (P.matrixLinearDef_58 f : M.Sub Unit) (Y.matrixLinearDef_58 f) P', core_arithmetic_prop_lem_1832 f hY]

theorem convex_measure_eq_lem_3178 (R : ℕ) (z : M.F) (m : ℤ) :
    (convex_measure_eq_lem_3002 R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  simp [convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
  norm_cast

theorem core_arithmetic_le_lem_552 {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (convex_measure_eq_lem_3002 R z).step m ≤ z.step m := by
  rw [convex_measure_eq_lem_3178]
  split_ifs <;> simp_all; omega

theorem core_arithmetic_le_lem_1256 {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (convex_measure_eq_lem_3002 R z).step m := by
  rw [convex_measure_eq_lem_3178]
  split_ifs <;> simp

structure ConvexMeasureNs860 (M : ConvexMeasureNs826.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : CoreArithmeticNs506 M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.suppSumProdDef i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.core_arithmetic_le_lem_36 i = L'.step (-(i * h))

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 M)

theorem abs_eq_lem_942 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((convex_measure_eq_lem_3002 R (Λ • S.L₀)).step m) ((convex_measure_eq_lem_3002 R ((Λ • S.L').convex_measure_eq_lem_126 1)).step (1 - m)) := by
  try rw [show (1 : ℝ) - m = ((1 - m : ℤ) : ℝ) by push_cast; ring]
  rw [convex_measure_eq_lem_3178, convex_measure_eq_lem_3178]
  split_ifs <;> first | exact isCompl_top_bot | exact isCompl_bot_top | omega | skip
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 hΛ, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 hΛ]
  convert S.compl ((m : ℝ) / Λ) using 3
  push_cast; ring

def convexMeasureDef_462 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : MatrixLinearNs1560 M :=
  ⟨convex_measure_eq_lem_3002 R (Λ • S.L₀), convex_measure_eq_lem_3002 R ((Λ • S.L').convex_measure_eq_lem_126 1), convex_measure_eq_lem_3002 R (Λ • S.L₁), R, convex_measure_eq_lem_1544 _ _,
    convex_measure_eq_lem_1544 _ _, convex_measure_eq_lem_1544 _ _, S.abs_eq_lem_942 hΛ R⟩

def CoreArithmeticNs3500 (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem combinatorics_graph_le_lem_2180 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (h_step_hyp_49882 : 0 < W) (h_le_hyp_7042 : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ConvexMeasureNs2062.rel ((S.L₁.step β).matrixLinearDef_58 (S.G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (norm_integral_eq_of_measurable_lem (S.convexMeasureDef_462 hΛ R).x₁ ^ 2 - norm_integral_eq_of_measurable_lem ((S.convexMeasureDef_462 hΛ R).matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 v) ^ 2) / 2 / W ^ 2 + matrixLinearDef_900 (ArtinGaloisNs2700 S.G (S.CoreArithmeticNs3500 θ) N) := by
  set T := S.convexMeasureDef_462 hΛ R
  have h_le_hyp_13046 : (0 : ℝ) < Λ := by positivity
  have hθ : 0 < θ := pos_of_mul_pos_right (by rw [← hW]; exact_mod_cast h_step_hyp_49882) h_le_hyp_13046.le
  have h_log_height_hyp_22 : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast h_le_hyp_7042) h_le_hyp_13046
  have h_le_hyp_2478 : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast h_le_hyp_7042
  have h₁ : ∀ i, S.G.core_arithmetic_le_lem_36 i ≤ S.CoreArithmeticNs3500 θ i := fun i => (S.lt i).le.trans (S.L'.anti (by linarith))
  have h₂ : ∀ i, S.CoreArithmeticNs3500 θ i ≤ S.G.core_arithmetic_le_lem_36 (i + 1) := fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge
  have IsSumExistsPred28 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ S.G.suppSumProdDef (H + 1) := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Finset.mem_Ico.1 hH).1 (Int.natCast_nonneg (p ^ q))
    refine (core_arithmetic_le_lem_552 (R := R) (Λ • S.L₀) (by linarith)).trans_eq ?_
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  have h_lt_hyp_576 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ S.CoreArithmeticNs3500 θ H := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt (Finset.mem_Ico.1 hH).2) (Int.natCast_nonneg (p ^ q))
    refine (core_arithmetic_le_lem_552 (R := R) ((Λ • S.L').convex_measure_eq_lem_126 1) (by linarith)).trans_eq ?_
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 hΛ, ConvexMeasureNs860.CoreArithmeticNs3500]
    congr 1
    push_cast
    rw [← Nat.cast_pow, hQ, hW]
    field_simp
    ring
  set F := ⌊(Λ : ℝ) * β⌋
  have h_finite_hyp_214 : (F : ℝ) ≤ Λ * β := Int.floor_le _
  have h_mem_hyp_2596 : (Λ : ℝ) * β < F + 1 := Int.lt_floor_add_one _
  have := abs_le.1 (le_refl |F|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - F := ⟨_, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨a, ha, u, hu, hc⟩ := T.matrix_linear_exists_lem_944 core_arithmetic_eq_lem_15176 (s₀ := s₀) h_step_hyp_49882 (show s₀ + 2 * W ≤ 4 * R by omega)
  have hl : (T.R : ℤ) - ((s₀ + a : ℕ) : ℤ) = F - a := by show (R : ℤ) - _ = _; push_cast; omega
  rw [MatrixLinearNs1560.suppSumDef, hl] at hc
  have h_lt_hyp_12 : S.L₁.step β ≤ T.P (F - a) := by
    refine (S.L₁.anti ?_).trans ((FilteredRingGrading.convex_measure_eq_lem_7182 hΛ S.L₁ _).symm.le.trans (core_arithmetic_le_lem_1256 _ (by omega)))
    rw [div_le_iff₀ h_le_hyp_13046]
    push_cast
    linarith [a.cast_nonneg (α := ℝ)]
  have h_eq_hyp_7050 : T.P (F - a - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
    refine (core_arithmetic_le_lem_552 (R := R) (Λ • S.L₁) (by omega)).trans ?_
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 hΛ]
    refine S.L₁.anti ?_
    rw [le_div_iff₀ h_le_hyp_13046, show (β - n * S.h - θ) * Λ = Λ * β - n * (Λ * S.h) - Λ * θ by ring, ← hQ, ← hW]
    have : (a : ℝ) + 1 ≤ W := by exact_mod_cast ha
    push_cast
    linarith
  have hY := core_arithmetic_le_lem_6406 p T S.G h₁ h₂ hn hR IsSumExistsPred28 h_lt_hyp_576 (d := u + 1) (by omega) (F - a)
  have key := card_le_lem_862 _ (matrix_linear_le_lem_1492 _ _) (hY.trans (sup_le_sup_right h_eq_hyp_7050 _))
  have mono := ConvexMeasureNs2062.convex_measure_le_lem_2076 ((CoreArithmeticNs170.Sub.submodule_eq_lem_330 (S.G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n))).monotone_l h_lt_hyp_12)
    (S.L₁.step (β - n * S.h - θ))
  have hcol := (le_div_iff₀' (by positivity)).2 hc
  linarith

end ConvexMeasureNs860
end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344

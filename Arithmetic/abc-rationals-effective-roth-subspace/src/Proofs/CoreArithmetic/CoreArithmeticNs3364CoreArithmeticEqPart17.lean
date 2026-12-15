import Proofs.CombinatoricsGraph.CoreArithmeticNs3364WeightsAbsLe1072Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CombinatoricsGraphEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart19
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CoreArithmeticLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLe
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIff

open scoped NNReal
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_eq_lem_14262 {σ : Type} [DecidableEq σ] (Z : σ → convexMeasureDef_228) (α γ : σ) :
    convexMeasureDef_582 Z α γ 1 0 = Z := by
  simp [convexMeasureDef_582]

private theorem core_arithmetic_prop_lem_3808 {σ : Type} [Finite σ] [DecidableEq σ] {Z Z' : σ → convexMeasureDef_228} {p : ℝ}
    (IsConvexMeasureExistsPred82 : IsConvexMeasureExistsPred96 Z Z' p) (α γ : σ) (b c : ℤ) : IsConvexMeasureExistsPred96 (convexMeasureDef_582 Z α γ b c) (convexMeasureDef_582 Z' α
             γ b c) p := by
  have := Fintype.ofFinite σ
  convert convex_measure_eq_lem_3636 Z Z' p IsConvexMeasureExistsPred82 (fun x v => if x = α then b * v α + c * v γ else v x) using 1 <;>
    funext x ω <;> by_cases hx : x = α <;> simp [convexMeasureDef_582, hx]

private theorem core_arithmetic_exists_lem_1068 {σ : Type} (g : SchemesCurvesNs400) (Z : σ → convexMeasureDef_228) : convexMeasureDef_894 g⁻¹ (convexMeasureDef_894 g
    Z) = Z :=
  funext fun α => MatrixLinearNs370.ConvexMeasureNs182.core_arithmetic_eq_lem_12090 g (Z α)

private theorem core_arithmetic_eq_lem_21376 {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ β₀ : WittSubspaceNs122 dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β₀ = l ∧ G.WittSubspaceNs122.coreArithmeticDef_96 β₀ = 0 ∧ ∀ β : WittSubspaceNs122 dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l → β = β₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj0 : j = 0 := by change j < dep l' at hj; omega
  subst hj0
  rfl

private theorem core_arithmetic_eq_lem_20396 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : MatrixLinearNs1586 dep → convexMeasureDef_228)
    (z : ι → ℤ) (l : ι) (β₀ : WittSubspaceNs122 dep) (hl : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β₀ = l)
    (huniq : ∀ β : WittSubspaceNs122 dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l → β = β₀) :
    convexMeasureDef_582 (G.matrix_linear_exists_lem dep z F) (β₀, false) (β₀, true) 1 (-z l) =
      G.matrix_linear_exists_lem dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [convexMeasureDef_582, G.matrix_linear_exists_lem]
  | false =>
    by_cases hβ : β = β₀
    · subst hβ
      simp [convexMeasureDef_582, G.matrix_linear_exists_lem, hl]
    · have h_integrable_hyp_10 : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ≠ l := fun h => hβ (huniq β h)
      simp [convexMeasureDef_582, G.matrix_linear_exists_lem, hβ, h_integrable_hyp_10]

namespace CoreArithmeticLawsNs2.CoreArithmeticNs64
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : CoreArithmeticLawsNs2 K dep τ}
  (V : a.CoreArithmeticNs64)

theorem log_le_lem_1318 (h : K.CombinatoricsGraphNs192) (hs : CardStruct94 K dep τ) (z : ι → ℤ) (l : ι) (u : ℕ)
    (g b : ℝ) (s : WittSubspaceNs122 dep → ℝ≥0) (hz : a.MatrixLinearNs106 z) (hl : dep l = 1) (h_log_height_finrank_le_hyp : 0 < z l)
    (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (h_step_hyp_18892 : g ≤ K.Q)
    (polynomial_rings_eq_lem_5442 : ∀ β, s β = if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l then 1 else 0) :
    CoreArithmeticNs2860.logSumDef_28 A u (g * K.coreArithmeticDef_1074) (V.matrixDef_172 ⟨z, s, 0, b⟩) (V.matrixDef_172 ⟨0, s, 0, b
        - g⟩) ≤
      3 * K.mvpolyPolyFinrankDef 2 * K.J := by
  have hN := h.core_arithmetic_eq_lem_8706
  obtain ⟨β₀, h_step_hyp_32578, h_step_hyp_7334, h_step_hyp_56394⟩ := core_arithmetic_eq_lem_21376 hl
  have h_supp_hyp_2 : ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ : β = β₀
    · subst hβ
      simp [polynomial_rings_eq_lem_5442, h_step_hyp_32578]
    · have h_integrable_hyp_10 : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ≠ l := fun h' => hβ (h_step_hyp_56394 β h')
      simp [polynomial_rings_eq_lem_5442, hβ, h_integrable_hyp_10]
  have hst : ∀ β, s β ≤ 1 ∧ (0 : WittSubspaceNs122 dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [h_supp_hyp_2]; split_ifs <;> simp, by simp⟩
  have hw : IsCoreArithmeticExistsPred78 s 0 := ⟨hst, β₀, Or.inl (by simp [h_supp_hyp_2])⟩
  obtain ⟨h_tendsto_hyp_20, hrep, hD, -, -⟩ := V.rep_spec s 0 hst
  have artin_galois_eq_lem_4524 : IsConvexMeasureLePred8 (fun j : Fin n => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert core_arithmetic_prop_lem_220 hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, coreArithmeticDef_1952, h_step_hyp_7334, h_supp_hyp_2]
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (sum_le_lem_398 hN hs 1 s 0 hst).2
    have h₂ : (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 28 := hN.core_arithmetic_le_lem_2596 (by norm_num)
    nlinarith [hN.core_arithmetic_le_lem_5358]
  have h_step_hyp_41566 := convex_measure_eq_lem_5084 a.frame a.infPlaceAbsInfPlaceDef 0 a.val_fld_160 (a.move z)
  have h_mem_hyp_2010 : K.CoreArithmeticStruct166 (convexMeasureDef_894 (a.move z) a.frame) a.infPlaceAbsInfPlaceDef (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { val_fld_160 := h_step_hyp_41566
      matrix_linear_mem_of_mvpoly_poly_lem_134 := fun δ => (a.size δ).2
      card := (card_le_lem_654 hN hs).2.2
      ne := by simp
      abelian_heights_eq_lem_3072 := a.abelian_heights_eq_lem_3072 β₀
      card_eq_lem_318 := h_tendsto_hyp_20.smul hN _ (V.prop_fld_796 s 0)
      rep := hrep.smul hN _ a.val_fld_160.1
      abs_lt_lem_508 := artin_galois_eq_lem_4524
      sum_le := hsum }
  obtain ⟨f, h_step_hyp_26934, hcon⟩ := h.combinatorics_graph_prop_lem_1380 _ _ _ _ _ _ h_mem_hyp_2010
  have h_exp_le_hyp_46 : (z l : ℝ) ≤ Real.exp (3 * K.J) := by
    have hq : (0 : ℝ) < (a.q : ℕ) := by exact_mod_cast a.q.2.pos
    have h₁ : ((a.q : ℕ) : ℝ) ^ a.val_fld_5054 l = Real.exp (a.val_fld_5054 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.log_le_fld_40 l).2
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.core_arithmetic_le_lem_4924.le (hN.core_arithmetic_le_lem_3050 12)
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.val_fld_5054 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := hz l
      _ = Real.exp (a.val_fld_5054 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg h_log_height_finrank_le_hyp.le⟩
  have h_lt_hyp_1524 : 0 < s₀ := by omega
  have h_dvd_hyp_86 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact_mod_cast hu
  have h_exp_le_hyp_4 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := by
    have : (s₀ : ℝ) = (z l : ℝ) := by exact_mod_cast hs₀
    linarith
  have h_log_hyp_118 : Real.log u ≤ 3 * K.J := by
    have : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd h_lt_hyp_1524 h_dvd_hyp_86
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos h_dvd_hyp_86 h_lt_hyp_1524)]
    linarith
  have h_lt_hyp_660 : 0 < K.k := by have := hN.nodes.1; omega
  have h_le_hyp_14672 : (0 : ℝ) < K.k := by exact_mod_cast h_lt_hyp_660
  obtain ⟨hC₁, hC₂, h_lt_hyp_366, -⟩ := hN.core_arithmetic_le_lem_824
  have hφ : 0 ≤ g * K.coreArithmeticDef_1074 := mul_nonneg hg hN.core_arithmetic_le_lem_4260.le
  have h_le_hyp_13420 : 1 ≤ K.mvpolyPolyFinrankDef 4 := hN.core_arithmetic_le_lem_5662 (by norm_num)
  have h_le_hyp_3844 : (K.k : ℝ) * (2 * K.mvpolyPolyFinrankDef 60) ≤ K.k * K.mvpolyPolyFinrankDef 52 := by
    have := hN.core_arithmetic_le_lem_548 (i := 52) (j := 60) (by norm_num)
    have := hN.core_arithmetic_le_lem_6698 60
    gcongr
    linarith
  have h_le_hyp_10024 : (K.k : ℝ) * (2 * K.mvpolyPolyFinrankDef 60) ≤ K.k * K.mvpolyPolyFinrankDef 50 :=
    h_le_hyp_3844.trans (by gcongr; exact hN.core_arithmetic_le_lem_1632 (by norm_num))
  have h_le_hyp_9270 : 2 ≤ K.Q ^ 10 := by
    have := hN.core_arithmetic_le_lem_5590 (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  have h_step_hyp_62746 : 100 ≤ K.Q ^ 9 := by
    have := hN.core_arithmetic_le_lem_5590 (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  obtain ⟨c, hc₁, hc₂, prop_fld_2202⟩ := hcon s₀ u ⌈g * K.coreArithmeticDef_1074⌉₊ (K.k * ⌈K.mvpolyPolyFinrankDef 4⌉₊)
    (K.k * V.level s 0 b - (K.k * ⌈K.mvpolyPolyFinrankDef 4⌉₊ : ℕ)) h_lt_hyp_1524 h_dvd_hyp_86 (Nat.mul_pos h_lt_hyp_660 h_lt_hyp_366)
  have h_lt_hyp_2020 : (K.k : ℝ) * V.level s 0 b - K.k * ⌈K.mvpolyPolyFinrankDef 4⌉₊ < c := by
    have : (K.k : ℤ) * V.level s 0 b - K.k * ⌈K.mvpolyPolyFinrankDef 4⌉₊ < c := by
      push_cast at hc₁
      linarith
    exact_mod_cast this
  have h_le_hyp_12288 : (c : ℝ) ≤ K.k * V.level s 0 b := by
    have : c ≤ (K.k : ℤ) * V.level s 0 b := by
      push_cast at hc₂
      linarith
    exact_mod_cast this
  have h_le_hyp_8960 : (V.level s 0 b : ℝ) - ⌈K.mvpolyPolyFinrankDef 4⌉₊ ≤ c / K.k := by
    rw [le_div_iff₀ h_le_hyp_14672]
    linarith
  have h_le_hyp_12010 : (c : ℝ) / K.k ≤ V.level s 0 b := by
    rw [div_le_iff₀ h_le_hyp_14672]
    linarith
  have hw₁ := V.prop_fld_656 s 0 b
  have hw₂ := V.prop_fld_656 s 0 (b - g)
  have hG₁ : g * K.coreArithmeticDef_1074 ≤ ⌈g * K.coreArithmeticDef_1074⌉₊ := Nat.le_ceil _
  have hG₂ : (⌈g * K.coreArithmeticDef_1074⌉₊ : ℝ) < g * K.coreArithmeticDef_1074 + 1 := Nat.ceil_lt_add_one hφ
  have hd₁ : |(c : ℝ) / K.k - V.level s 0 b| ≤ 2 * K.mvpolyPolyFinrankDef 4 := by
    rw [abs_le]
    constructor <;> linarith
  have h_eq_hyp_2946 : ((c - ⌈g * K.coreArithmeticDef_1074⌉₊ * K.k : ℤ) : ℝ) = c - ⌈g * K.coreArithmeticDef_1074⌉₊ * K.k := by
    push_cast
    ring
  have hd₂ : |((c - ⌈g * K.coreArithmeticDef_1074⌉₊ * K.k : ℤ) : ℝ) / K.k - V.level s 0 (b - g)| ≤
      5 * K.mvpolyPolyFinrankDef 4 := by
    rw [h_eq_hyp_2946, sub_div, mul_div_cancel_right₀ _ h_le_hyp_14672.ne', abs_le]
    constructor <;> linarith
  have hf₀ := h_step_hyp_26934 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, core_arithmetic_eq_lem_14262] at hf₀
  have h_step_hyp_16062 : K.CoreArithmeticNs3568 (G.matrix_linear_exists_lem dep z a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k * K.mvpolyPolyFinrankDef 52) 90 2 :=
    (hf₀.matrix_linear_eq_lem_8810 (i := 97) hN (a.combinatorics_graph_eq_lem_1886 z hz)).mono hN h_le_hyp_3844 (by norm_num) le_rfl
  have h_step_hyp_16948 := hf₀.smul hN (a.move z)⁻¹ h_step_hyp_41566.1
  rw [core_arithmetic_exists_lem_1068] at h_step_hyp_16948
  have hHL := a.core_arithmetic_le_lem_5156 hN hs K.k s 0 _ h_lt_hyp_660 hst (h_step_hyp_16948.mono hN h_le_hyp_10024 (by norm_num) h_le_hyp_9270)
  rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_12692 _ hf₀.1.1] at hHL
  rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_12692 _ (V.prop_fld_796 s 0)] at prop_fld_2202
  have matrix_eq_lem_1888 := (h_step_hyp_26934 s₀ h_exp_le_hyp_4).matrix_linear_eq_lem_8810 (i := 97) hN (core_arithmetic_prop_lem_3808 (a.combinatorics_graph_eq_lem_1886 z hz) _ _ 1 _)
  rw [hs₀, core_arithmetic_eq_lem_20396 a.frame z l β₀ h_step_hyp_32578 h_step_hyp_56394] at matrix_eq_lem_1888
  have h_diff_on_diff_eventually_hyp : ∀ β, s β ≤ (0 : WittSubspaceNs122 dep → ℝ≥0) β ∨ Function.update z l 0 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = 0 := by
    intro β
    by_cases hβ : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l
    · right
      simp [hβ]
    · left
      simp [polynomial_rings_eq_lem_5442, hβ]
  have h_eq_hyp_2608 : K.CoreArithmeticNs3568 (G.matrix_linear_exists_lem dep (0 : ι → ℤ) a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k * K.mvpolyPolyFinrankDef 52) 90 2 := by
    rw [CombinatoricsGraphNs514.combinatorics_graph_iff_lem_40 a.frame (0 : ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [CombinatoricsGraphNs514.combinatorics_graph_iff_lem_40 a.frame (Function.update z l 0) s 0 _ _ _ _ _ h_diff_on_diff_eventually_hyp] at matrix_eq_lem_1888
    exact matrix_eq_lem_1888.mono hN h_le_hyp_3844 (by norm_num) le_rfl
  have ts₁ := a.combinatorics_graph_prop_of_abs_lem_40 hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b) (2 * K.mvpolyPolyFinrankDef 4) h_lt_hyp_660 hw
    h_step_hyp_16062 hd₁
  have ts₂ := a.combinatorics_graph_prop_of_abs_lem_40 hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g * K.coreArithmeticDef_1074⌉₊ * K.k)
    (V.level s 0 (b - g)) (5 * K.mvpolyPolyFinrankDef 4) h_lt_hyp_660 hw h_eq_hyp_2608 hd₂
  rw [h_eq_hyp_2946] at ts₂
  have h_step_hyp_52470 : a.MatrixLinearNs106 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_eq_hyp_6614 := (combinatorics_graph_prop_lem_600 hN hs V ⟨z, s, 0, b⟩ ⟨hz, hw⟩).1
  have h_eq_hyp_3878 := (combinatorics_graph_prop_lem_600 hN hs V ⟨0, s, 0, b - g⟩ ⟨h_step_hyp_52470, hw⟩).1
  have dA := h_eq_hyp_6614.combinatorics_graph_le_lem_2000 hN hs ts₁ (by omega)
  have h_le_hyp_2858 := ts₂.combinatorics_graph_le_lem_2000 hN hs h_eq_hyp_3878 (by omega)
  have hmid : CoreArithmeticNs2860.logSumDef_28 A u ⌈g * K.coreArithmeticDef_1074⌉₊ ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.coreArithmeticDef_1074⌉₊ * K.k)) ≤ 5 * K.mvpolyPolyFinrankDef 5 * K.J := by
    have hX := (CoreArithmeticNs2860.log_eq_lem_142 A u (⌈g * K.coreArithmeticDef_1074⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.coreArithmeticDef_1074⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ K.k * K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast h_lt_hyp_660)
        (hN.core_arithmetic_le_lem_5662 (by norm_num))) hN.core_arithmetic_le_lem_2964
    have matrix_eq_zero_lem_168 := le_mul_of_one_le_left hN.core_arithmetic_le_lem_4924.le schemes_curves_mem_lem_272
    have h_le_hyp_4054 : (K.k : ℝ) * (K.mvpolyPolyFinrankDef 60 * K.coreArithmeticDef_152 * K.J) ≤
        K.k * (K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 * K.J) := by
      have := hN.core_arithmetic_le_lem_1632 (i := 9) (j := 60) (by norm_num)
      have := hN.core_arithmetic_le_lem_2562
      have := hN.core_arithmetic_le_lem_4924
      gcongr
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ h_le_hyp_14672.le) hX
    have hB := mul_le_mul_of_nonneg_left hD h_le_hyp_14672.le
    have e : (K.k : ℝ) * K.mvpolyPolyFinrankDef 4 * (5 * K.mvpolyPolyFinrankDef 5 * K.J) =
        5 * (K.k * K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 * K.J) := by
      linear_combination (5 * K.k * K.J) * K.core_arithmetic_eq_lem_14398 4 5
    push_cast at prop_fld_2202
    refine le_of_mul_le_mul_left ?_ (mul_pos h_le_hyp_14672 (hN.core_arithmetic_le_lem_6698 4))
    linarith
  have hmono := (CoreArithmeticNs2618.core_arithmetic_eq_lem_19266 A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have hσ : K.coreArithmeticDef_1074 ≤ K.coreArithmeticDef_152 := by
    linarith [hN.core_arithmetic_le_lem_5518.2, hN.core_arithmetic_le_lem_2562]
  have h_step_hyp_62598 : g * K.coreArithmeticDef_1074 ≤ K.Q * K.coreArithmeticDef_152 :=
    mul_le_mul h_step_hyp_18892 hσ hN.core_arithmetic_le_lem_4260.le hN.core_arithmetic_le_lem_6550.le
  have h_eq_hyp_2176 := hN.core_arithmetic_le_lem_2876 zero_le_one (i := 4) (j := 32) (by norm_num)
  have h_eq_hyp_332 := hN.core_arithmetic_le_lem_2876 zero_le_one (i := 4) (j := 60) (by norm_num)
  have h_ne_zero_hyp_608 := hN.core_arithmetic_le_lem_2562.ne'
  have hq4 := (hN.core_arithmetic_le_lem_914 4).ne'
  have hr₁ : 2 * (2 * K.mvpolyPolyFinrankDef 4) / K.coreArithmeticDef_152 = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_1796]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.mvpolyPolyFinrankDef 4) / K.coreArithmeticDef_152 = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_1796]
    field_simp
    ring
  rw [hr₁] at dA
  rw [hr₂] at h_le_hyp_2858
  have h_step_hyp_57284 := ConvexMeasureNs2062.convex_measure_le_lem_3808 ((f 0).step c) (V.matrixDef_172 ⟨z, s, 0, b⟩)
  have h_eq_hyp_5518 := ConvexMeasureNs2062.convex_measure_le_lem_3808 (V.matrixDef_172 ⟨0, s, 0, b - g⟩)
    ((f s₀).step ((c : ℝ) - ⌈g * K.coreArithmeticDef_1074⌉₊ * K.k))
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906] at dA h_le_hyp_2858
  have hrel : ConvexMeasureNs2062.rel (V.matrixDef_172 ⟨z, s, 0, b⟩) ((f 0).step c) +
      ConvexMeasureNs2062.rel ((f s₀).step ((c : ℝ) - ⌈g * K.coreArithmeticDef_1074⌉₊ * K.k))
        (V.matrixDef_172 ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    have := hN.core_arithmetic_le_lem_914 4
    have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have h_mem_hyp_1056 : Real.log u * (g * K.coreArithmeticDef_1074) * (ConvexMeasureNs2062.rel (V.matrixDef_172 ⟨z, s, 0, b⟩)
      ((f 0).step c) + ConvexMeasureNs2062.rel ((f s₀).step ((c : ℝ) - ⌈g * K.coreArithmeticDef_1074⌉₊ * K.k))
        (V.matrixDef_172 ⟨0, s, 0, b - g⟩)) ≤ 90 * K.mvpolyPolyFinrankDef 3 * K.J := by
    have matrix_eq_zero_lem_168 := hN.core_arithmetic_le_lem_4924
    have h₁ : Real.log u * (g * K.coreArithmeticDef_1074) ≤ 3 * K.J * (K.Q * K.coreArithmeticDef_152) :=
      mul_le_mul h_log_hyp_118 h_step_hyp_62598 hφ (by linarith)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _))
      (by have := hN.core_arithmetic_le_lem_6550; have := hN.core_arithmetic_le_lem_2562; positivity)
    have e : 3 * K.J * (K.Q * K.coreArithmeticDef_152) * (30 * (1 / (K.Q : ℝ) ^ 4)) =
        90 * K.mvpolyPolyFinrankDef 3 * K.J := by
      have := hN.core_arithmetic_le_lem_6550.ne'
      rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_1796]
      field_simp
      ring
    linarith
  have hfin : 90 * K.mvpolyPolyFinrankDef 3 * K.J + 5 * K.mvpolyPolyFinrankDef 5 * K.J ≤ 3 * K.mvpolyPolyFinrankDef 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hN.core_arithmetic_le_lem_548 (i := 2) (j := 3) (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have h₂ := mul_le_mul_of_nonneg_right
      (hN.core_arithmetic_le_lem_548 (i := 2) (j := 5) (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have h₃ := mul_pos (hN.core_arithmetic_le_lem_6698 2) hN.core_arithmetic_le_lem_4924
    linarith
  have t₁ := CoreArithmeticNs2860.core_arithmetic_eq_lem_5800 A u _ (V.matrixDef_172 ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.matrixDef_172 ⟨0, s, 0, b - g⟩) hφ
  have t₂ := CoreArithmeticNs2860.core_arithmetic_eq_lem_5800 A u _ ((f 0).step c)
    ((f s₀).step ((c : ℝ) - ⌈g * K.coreArithmeticDef_1074⌉₊ * K.k)) (V.matrixDef_172 ⟨0, s, 0, b - g⟩) hφ
  have l₁ := (CoreArithmeticNs2860.log_eq_lem_142 A u _ (V.matrixDef_172 ⟨z, s, 0, b⟩) ((f 0).step c)
      hφ).2
  have l₂ := (CoreArithmeticNs2860.log_eq_lem_142 A u _ ((f s₀).step ((c : ℝ) - ⌈g * K.coreArithmeticDef_1074⌉₊ *
      K.k))
    (V.matrixDef_172 ⟨0, s, 0, b - g⟩) hφ).2
  linarith

end CoreArithmeticLawsNs2.CoreArithmeticNs64

end ExplicitBounds.CoreArithmeticNs3364

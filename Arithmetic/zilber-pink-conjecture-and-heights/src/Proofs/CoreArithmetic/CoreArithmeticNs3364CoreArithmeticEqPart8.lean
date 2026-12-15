import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLePart2
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CoreArithmeticNs2788

theorem core_arithmetic_eq_lem_14262 {σ : Type} [DecidableEq σ] (Z : σ → convexMeasureDef_52) (α γ : σ) : convexMeasureDef_476 Z α γ 1 0 = Z := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [convexMeasureDef_476]
  · simp [convexMeasureDef_476, Function.update_of_ne hx]

theorem core_arithmetic_eq_lem_21592 {σ : Type} [DecidableEq σ] (Z : σ → convexMeasureDef_52) (α γ : σ) (β χ : ℤ) :
    convexMeasureDef_476 Z α γ β χ = fun x ω =>
      (fun (x : σ) (v : σ → ℤ) => if x = α then β * v α + χ * v γ else v x) x fun y => Z y ω := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [convexMeasureDef_476]
  · simp [convexMeasureDef_476, hx, Function.update_of_ne hx]

theorem core_arithmetic_exists_lem_1068 {σ : Type} (g : SchemesCurvesNs400) (Z : σ → convexMeasureDef_52) : convexMeasureDef_90 g⁻¹ (convexMeasureDef_90 g Z) = Z := by
  funext α
  exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182.core_arithmetic_eq_lem_12090 g (Z α)

theorem core_arithmetic_eq_lem_21376 {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : WittSubspaceNs122 dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 b₀ = l ∧ G.WittSubspaceNs122.coreArithmeticDef_96 b₀ = 0 ∧ ∀ β : WittSubspaceNs122 dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by show 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

theorem core_arithmetic_eq_lem_20396 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : MatrixLinearNs1586 dep → convexMeasureDef_52) (z : ι → ℤ) (l : ι)
    (b₀ : WittSubspaceNs122 dep) (hb₀ : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 b₀ = l) (huniq : ∀ β : WittSubspaceNs122 dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l → β = b₀) :
    convexMeasureDef_476 (G.matrix_linear_exists_lem dep z F) (b₀, false) (b₀, true) 1 (-z l) = G.matrix_linear_exists_lem dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [convexMeasureDef_476, G.matrix_linear_exists_lem]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp [convexMeasureDef_476, G.matrix_linear_exists_lem, hb₀]
    · have hl : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ≠ l := fun h => hβ (huniq β h)
      simp [convexMeasureDef_476, G.matrix_linear_exists_lem, hβ, hl]

end CoreArithmeticNs2788

theorem core_arithmetic_eq_lem_11806 : IsCoreArithmeticEqPred2506 := by
  intro core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_1808 val_fld_2398 val_fld_4656 val_fld_5810 val_fld_5406
  intro A d n ι _ _ K dep τ a submodule_eq_lem_354 shape V z l u g b s hz h_lin_indep_not_hyp h_log_height_finrank_le_hyp hu hg0 h_step_hyp_18892 hs
  have hN : K.CoreArithmeticNs1444 := submodule_eq_lem_354.num
  obtain ⟨b₀, h_step_hyp_29620, h_step_hyp_47570, h_step_hyp_50046⟩ := CoreArithmeticNs2788.core_arithmetic_eq_lem_21376 h_lin_indep_not_hyp
  have finrank_le_lem_260 : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [h_step_hyp_29620]
    · have h_integrable_hyp_10 : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ≠ l := fun h => hβ (h_step_hyp_50046 β h)
      simp [hβ, h_integrable_hyp_10]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : WittSubspaceNs122 dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [finrank_le_lem_260 β]
    constructor
    · split_ifs <;> simp
    · simp
  have h_step_hyp_38296 : IsCoreArithmeticExistsPred358 s (0 : WittSubspaceNs122 dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [finrank_le_lem_260 b₀, if_pos rfl]; norm_num)⟩
  have mk := core_arithmetic_eq_lem_6156 K hN
  have rk := val_fld_5506 K hN (MatrixLinearNs1586 dep)
  have matrix_linear_iff_lem_120 := val_fld_5784 K dep τ hN shape
  have convexMeasureDef_662 := val_fld_3550 K dep τ hN shape
  obtain ⟨-, -, convex_measure_eq_lem_2830, -, convex_measure_eq_lem_6200, -⟩ := core_arithmetic_prop_lem_3032.var
  obtain ⟨e1, e2, -⟩ := core_arithmetic_prop_lem_3032.steps
  have matrix_linear_prop_lem_1706 := core_arithmetic_prop_lem_3032.exact.matrix_linear_prop_lem_1706
  obtain ⟨h_tendsto_hyp_20, hrp, hD, -, -⟩ := V.rep s 0 hwk
  have artin_galois_eq_lem_4524 : IsConvexMeasureLePred8 (fun j : Fin n => G.wt dep s 0 ((b₀, false), j))
      (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) := by
    have e₁ : (fun j : Fin n => G.wt dep s 0 ((b₀, false), j)) = IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 b₀) (0 + 1) := by
      funext j
      simp [G.wt, IsWittSubspaceLePred124, h_step_hyp_47570, finrank_le_lem_260]
    have e₀ : (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) = IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 b₀) 0 := by
      funext j
      simp [G.wt, IsWittSubspaceLePred124, h_step_hyp_47570]
    rw [e₁, e₀]
    exact matrix_linear_iff_lem_120.abs_lt_lem_508 b₀ 0
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (convexMeasureDef_662.prop_fld_1080 1 s 0 hwk).2
    have h₂ := hN.witt_subspace_le_of_submodule_lem_4 (i := 1) (j := 28) (by norm_num)
    have h₃ := hN.core_arithmetic_le_lem_6550
    rw [pow_one] at h₂
    linarith
  have h_mem_hyp_2010 : K.CoreArithmeticStruct466 (convexMeasureDef_90 (a.mv z) a.F) a.IsMatrixLinearExistsPred640 (b₀, false) (b₀, true) (G.wt dep s 0) (a.mv z • V.x s 0) :=
    { val_fld_160 := convex_measure_eq_lem_2830 a.F a.IsMatrixLinearExistsPred640 0 a.val_fld_160 (a.mv z)
      matrix_linear_mem_of_mvpoly_poly_lem_134 := fun δ => (a.size δ).2
      card := matrix_linear_iff_lem_120.card.2.2
      ne := by simp
      abelian_heights_eq_lem_3072 := a.abelian_heights_eq_lem_3072 b₀
      card_eq_lem_318 := (mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).2.2.2.1 h_tendsto_hyp_20
      IsMvpolyPolyCoeffEventuallyPred := rk.mv a.F _ _ _ _ _ (a.mv z) a.val_fld_160.1 hrp
      absDef_184 := artin_galois_eq_lem_4524
      sum := hsum }
  obtain ⟨h, hrep, hcon⟩ := submodule_eq_lem_354.con _ _ _ _ _ _ h_mem_hyp_2010
  have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have h_exp_le_hyp_46 : ((z l : ℤ) : ℝ) ≤ Real.exp (3 * K.J) := by
    have h₁ := hz l
    have h₂ : ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l = Real.exp (a.CombinatoricsGraphNs978 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₃ : a.CombinatoricsGraphNs978 l * Real.log (a.q : ℕ) ≤ 2 * K.J := (a.IsMatrixLinearLePred76 l).2
    have h₄ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.core_arithmetic_le_lem_4924.le (hN.convex_measure_le_lem_26 12)
    calc ((z l : ℤ) : ℝ) ≤ |((z l : ℤ) : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := h₁
      _ = Real.exp (a.CombinatoricsGraphNs978 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by rw [h₂, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg h_log_height_finrank_le_hyp.le⟩
  have h_lt_hyp_1524 : 0 < s₀ := by omega
  have h_dvd_hyp_86 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact Int.natCast_dvd_natCast.mp hu
  have h_eq_hyp_2384 : (s₀ : ℝ) = ((z l : ℤ) : ℝ) := by
    rw [← hs₀]
    simp
  have h_exp_le_hyp_4 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := h_eq_hyp_2384 ▸ h_exp_le_hyp_46
  have h_log_le_hyp_888 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have h_log_hyp_118 : Real.log u ≤ 3 * K.J := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · rw [hu0, Nat.cast_zero, Real.log_zero]
      linarith [hN.core_arithmetic_le_lem_4924]
    · have hle : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd h_lt_hyp_1524 h_dvd_hyp_86
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hu0)]
      linarith
  have core_arithmetic_eq_lem_1694 : 2 ≤ K.k := hN.nodes.1
  have h_lt_hyp_660 : 0 < K.k := by omega
  have h_le_hyp_14672 : (0 : ℝ) < K.k := by exact_mod_cast h_lt_hyp_660
  obtain ⟨hC₁, hC₂, h_lt_hyp_366, -⟩ := hN.core_arithmetic_le_lem_2290
  have h_ne_zero_hyp_34 : 0 ≤ g * K.sig := mul_nonneg hg0 hN.combinatorics_graph_le_lem_2554.le
  have h_le_hyp_13420 : 1 ≤ K.coreArithmeticDef_1504 4 := hN.core_arithmetic_le_lem_5704 (by norm_num)
  have h_le_hyp_3844 : (K.k : ℝ) * (2 * K.coreArithmeticDef_1504 60) ≤ K.k * K.coreArithmeticDef_1504 52 := by
    have h₁ := hN.core_arithmetic_le_lem_574 (i := 59) (j := 60) (by norm_num)
    have h₂ := hN.convex_measure_le_lem_3740 (i := 52) (j := 59) (by norm_num)
    have h₃ := hN.convex_measure_lt_lem_126 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_14672.le
  have h_le_hyp_10024 : (K.k : ℝ) * (2 * K.coreArithmeticDef_1504 60) ≤ K.k * K.coreArithmeticDef_1504 50 := by
    have h₁ := hN.convex_measure_le_lem_3740 (i := 50) (j := 52) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ h_le_hyp_14672.le
    linarith
  have h_le_hyp_9270 : 2 ≤ K.Q ^ 10 := by
    have := hN.core_arithmetic_le_lem_4868 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have h_step_hyp_62746 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.core_arithmetic_le_lem_4868 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  obtain ⟨c, hc₁, hc₂, prop_fld_2202⟩ := hcon s₀ u ⌈g * K.sig⌉₊ (K.k * ⌈K.coreArithmeticDef_1504 4⌉₊)
    ((K.k : ℤ) * V.core_arithmetic_eq_of_matrix_lem_476 s 0 b - ((K.k * ⌈K.coreArithmeticDef_1504 4⌉₊ : ℕ) : ℤ)) h_lt_hyp_1524 h_dvd_hyp_86 (Nat.mul_pos h_lt_hyp_660 h_lt_hyp_366)
  have h_lt_hyp_970 : (K.k : ℤ) * V.core_arithmetic_eq_of_matrix_lem_476 s 0 b - (K.k : ℤ) * (⌈K.coreArithmeticDef_1504 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have h_le_hyp_6228 : c ≤ (K.k : ℤ) * V.core_arithmetic_eq_of_matrix_lem_476 s 0 b := by
    push_cast at hc₂
    linarith
  have h_lt_hyp_2020 : (K.k : ℝ) * (V.core_arithmetic_eq_of_matrix_lem_476 s 0 b : ℝ) - (K.k : ℝ) * (⌈K.coreArithmeticDef_1504 4⌉₊ : ℝ) < c := by exact_mod_cast h_lt_hyp_970
  have h_le_hyp_12288 : (c : ℝ) ≤ (K.k : ℝ) * (V.core_arithmetic_eq_of_matrix_lem_476 s 0 b : ℝ) := by exact_mod_cast h_le_hyp_6228
  have h_step_hyp_44340 : -(⌈K.coreArithmeticDef_1504 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.core_arithmetic_eq_of_matrix_lem_476 s 0 b ∧ (c : ℝ) / K.k - V.core_arithmetic_eq_of_matrix_lem_476 s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.core_arithmetic_eq_of_matrix_lem_476 s 0 b = ((c : ℝ) - K.k * V.core_arithmetic_eq_of_matrix_lem_476 s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ h_le_hyp_14672]
      linarith
    · rw [div_le_iff₀ h_le_hyp_14672]
      linarith
  have h_abs_hyp_32 : |(c : ℝ) / K.k - V.core_arithmetic_eq_of_matrix_lem_476 s 0 b| ≤ 2 * K.coreArithmeticDef_1504 4 := by
    rw [abs_le]
    constructor <;> linarith [h_step_hyp_44340.1, h_step_hyp_44340.2]
  have hw₁ := V.coreArithmeticDef_804 s 0 b
  have hw₂ := V.coreArithmeticDef_804 s 0 (b - g)
  have hG₁ : g * K.sig ≤ (⌈g * K.sig⌉₊ : ℝ) := Nat.le_ceil _
  have hG₂ : (⌈g * K.sig⌉₊ : ℝ) < g * K.sig + 1 := Nat.ceil_lt_add_one h_ne_zero_hyp_34
  have h_eq_hyp_2946 : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - (⌈g * K.sig⌉₊ : ℝ) * (K.k : ℝ) := by
    push_cast
    ring
  have h_abs_hyp_168 : |(((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.core_arithmetic_eq_of_matrix_lem_476 s 0 (b - g)| ≤ 5 * K.coreArithmeticDef_1504 4 := by
    have e : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - ⌈g * K.sig⌉₊ := by
      rw [h_eq_hyp_2946]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    constructor <;> linarith [h_step_hyp_44340.1, h_step_hyp_44340.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  have h_exp_eq_hyp := hrep 0 (by rw [Nat.cast_zero]; exact (Real.exp_pos _).le)
  rw [Nat.cast_zero, neg_zero, CoreArithmeticNs2788.core_arithmetic_eq_lem_14262] at h_exp_eq_hyp
  have h_step_hyp_16062 : K.CoreArithmeticNs3162 (G.matrix_linear_exists_lem dep z a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h 0) (K.k * K.coreArithmeticDef_1504 52) 90 2 :=
    rk.mono _ _ _ _ _ _ _ _ _ (rk.off _ _ _ _ _ 97 _ (a.prop_fld_1470 z hz) h_exp_eq_hyp) h_le_hyp_3844 (by norm_num) le_rfl
  have h_step_hyp_16948 := rk.mv _ _ _ _ _ _ (a.mv z)⁻¹ h_mem_hyp_2010.val_fld_160.1 h_exp_eq_hyp
  rw [CoreArithmeticNs2788.core_arithmetic_exists_lem_1068] at h_step_hyp_16948
  have hHL := val_fld_2398 a hN shape K.k s 0 ((a.mv z)⁻¹ • h 0) h_lt_hyp_660 hwk
    (rk.mono _ _ _ _ _ _ _ _ _ h_step_hyp_16948 h_le_hyp_10024 (by norm_num) h_le_hyp_9270)
  rw [(mk.mv (a.mv z)⁻¹ (h 0) h_exp_eq_hyp.1.1).1] at hHL
  rw [(mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).1] at prop_fld_2202
  have h_step_hyp_32732 : MatrixLinearNs2764 (convexMeasureDef_476 (convexMeasureDef_90 (a.mv z) a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ)))
      (convexMeasureDef_476 (G.matrix_linear_exists_lem dep z a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ))) K.π := by
    rw [CoreArithmeticNs2788.core_arithmetic_eq_lem_21592, CoreArithmeticNs2788.core_arithmetic_eq_lem_21592]
    exact convex_measure_eq_lem_6200 _ _ _ (a.prop_fld_1470 z hz)
      (fun x v => if x = (b₀, false) then 1 * v (b₀, false) + -(s₀ : ℤ) * v (b₀, true) else v x)
  have h_eq_hyp_2608 := rk.off _ _ _ _ _ 97 _ h_step_hyp_32732 (hrep s₀ h_exp_le_hyp_4)
  rw [hs₀, CoreArithmeticNs2788.core_arithmetic_eq_lem_20396 a.F z l b₀ h_step_hyp_29620 h_step_hyp_50046] at h_eq_hyp_2608
  have h_diff_on_diff_eventually_hyp : ∀ β, s β ≤ (0 : WittSubspaceNs122 dep → ℝ≥0) β ∨ Function.update z l 0 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = 0 := by
    intro β
    by_cases hβ : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β, if_neg hβ]
      simp
  have h_step_hyp_14670 : K.CoreArithmeticNs3162 (G.matrix_linear_exists_lem dep (0 : ι → ℤ) a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h s₀) (K.k * (2 * K.coreArithmeticDef_1504 60)) 97 2 := by
    rw [val_fld_1808 K a.F (0 : ι → ℤ) s 0 _ _ _ _ _ (fun _ => Or.inr rfl)]
    rwa [val_fld_1808 K a.F (Function.update z l 0) s 0 _ _ _ _ _ h_diff_on_diff_eventually_hyp] at h_eq_hyp_2608
  have ts₁ := val_fld_4656 a hN shape K.k 2 z s 0 (h 0) c (V.core_arithmetic_eq_of_matrix_lem_476 s 0 b) (2 * K.coreArithmeticDef_1504 4) h_lt_hyp_660 h_step_hyp_38296 h_step_hyp_16062 h_abs_hyp_32
  have ts₂ := val_fld_4656 a hN shape K.k 2 0 s 0 (h s₀) (c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ)) (V.core_arithmetic_eq_of_matrix_lem_476 s 0 (b - g))
    (5 * K.coreArithmeticDef_1504 4) h_lt_hyp_660 h_step_hyp_38296 (rk.mono _ _ _ _ _ _ _ _ _ h_step_hyp_14670 h_le_hyp_3844 (by norm_num) le_rfl) h_abs_hyp_168
  rw [h_eq_hyp_2946] at ts₂
  have h_step_hyp_52470 : a.ConvexMeasureNs1540 0 := fun l' => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_eq_hyp_6614 := ((val_fld_5406 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, h_step_hyp_38296⟩).1
  have h_eq_hyp_3878 := ((val_fld_5406 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨h_step_hyp_52470, h_step_hyp_38296⟩).1
  have dA := (val_fld_5810 a hN shape).2 _ _ (a.abs_sum_eq_lem_10 z s 0 (V.core_arithmetic_eq_of_matrix_lem_476 s 0 b)) _ _ _ _ h_eq_hyp_6614 ts₁ h_step_hyp_62746.1
  have h_le_hyp_2858 := (val_fld_5810 a hN shape).2 _ _ (a.abs_sum_eq_lem_10 0 s 0 (V.core_arithmetic_eq_of_matrix_lem_476 s 0 (b - g))) _ _ _ _ ts₂ h_eq_hyp_3878 h_step_hyp_62746.2
  have prop_fld_1538 := (e1 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
    ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (Nat.cast_nonneg _)).1
  have hmid : CoreArithmeticNs908.logSumDef_22 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
      ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ 5 * K.coreArithmeticDef_1504 5 * K.J := by
    have mvpoly_poly_tot_deg_le_lem_206 : K.coreArithmeticDef_1504 4 * K.coreArithmeticDef_1504 5 = K.coreArithmeticDef_1504 9 * K.lam := by
      rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_2972]
    have h_lt_hyp_160 : K.J ≤ K.k * K.coreArithmeticDef_1504 9 * K.lam * K.J := by
      have h₁ : (1 : ℝ) ≤ K.k := by exact_mod_cast h_lt_hyp_660
      have h₂ : (1 : ℝ) ≤ K.k * K.coreArithmeticDef_1504 9 * K.lam :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (hN.core_arithmetic_le_lem_5704 (by norm_num)))
          hN.convex_measure_eventually_lem_86
      exact le_mul_of_one_le_left hN.core_arithmetic_le_lem_4924.le h₂
    have h_le_hyp_4054 : (K.k : ℝ) * (K.coreArithmeticDef_1504 60 * K.lam * K.J) ≤ K.k * (K.coreArithmeticDef_1504 9 * K.lam * K.J) := by
      have h₁ := hN.convex_measure_le_lem_3740 (i := 9) (j := 60) (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.tendsto_eventually_lem_46.le) hN.core_arithmetic_le_lem_4924.le
      exact mul_le_mul_of_nonneg_left h₂ h_le_hyp_14672.le
    have h_eq_hyp_7178 := mul_le_mul_of_nonneg_left hD h_le_hyp_14672.le
    have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ h_le_hyp_14672.le) prop_fld_1538
    push_cast at prop_fld_2202
    have key : (K.k : ℝ) * K.coreArithmeticDef_1504 4 * CoreArithmeticNs908.logSumDef_22 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
        ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ (K.k : ℝ) * K.coreArithmeticDef_1504 4 * (5 * K.coreArithmeticDef_1504 5 * K.J) := by
      have e : (K.k : ℝ) * K.coreArithmeticDef_1504 4 * (5 * K.coreArithmeticDef_1504 5 * K.J) = 5 * (K.k * K.coreArithmeticDef_1504 9 * K.lam * K.J) := by
        rw [show (K.k : ℝ) * K.coreArithmeticDef_1504 4 * (5 * K.coreArithmeticDef_1504 5 * K.J) = 5 * (K.k * (K.coreArithmeticDef_1504 4 * K.coreArithmeticDef_1504 5) * K.J) by ring, mvpoly_poly_tot_deg_le_lem_206]
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left key (mul_pos h_le_hyp_14672 (hN.convex_measure_lt_lem_126 4))
  have hmono := (matrix_linear_prop_lem_1706 A d a.q _ _ ts₁.1 ts₂.1).1 u (g * K.sig) _ h_ne_zero_hyp_34 hG₁
  have h_le_hyp_1992 : K.sig ≤ K.lam := by linarith [hN.core_arithmetic_le_lem_5902.2, hN.tendsto_eventually_lem_46]
  have h_step_hyp_62598 : g * K.sig ≤ K.Q * K.lam := mul_le_mul h_step_hyp_18892 h_le_hyp_1992 hN.combinatorics_graph_le_lem_2554.le hN.core_arithmetic_le_lem_6550.le
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.core_arithmetic_le_lem_16 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.core_arithmetic_le_lem_16 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have h_ne_zero_hyp_608 := hN.tendsto_eventually_lem_46.ne'
  have hq4 := (hN.core_arithmetic_le_lem_4584 4).ne'
  have hq3 := (hN.core_arithmetic_le_lem_4584 3).ne'
  have hr₁ : 2 * (2 * K.coreArithmeticDef_1504 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.coreArithmeticDef_1504 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    field_simp
    ring
  have hd : ConvexMeasureNs2062.convexMeasureDef_34 (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ConvexMeasureNs2062.convexMeasureDef_34 ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [hr₁] at dA
    rw [hr₂] at h_le_hyp_2858
    refine (add_le_add dA h_le_hyp_2858).trans ?_
    have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have hd₁ : ConvexMeasureNs2062.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) ≤ ConvexMeasureNs2062.convexMeasureDef_34 (V.val ⟨z, s, 0, b⟩) ((h 0).step c) := by
    rw [ConvexMeasureNs2062.convex_measure_le_lem_906]
    linarith [ConvexMeasureNs2062.convex_measure_le_lem_3808 ((h 0).step c) (V.val ⟨z, s, 0, b⟩)]
  have hd₂ : ConvexMeasureNs2062.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ ConvexMeasureNs2062.convexMeasureDef_34 ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) := by
    rw [ConvexMeasureNs2062.convex_measure_le_lem_906]
    linarith [ConvexMeasureNs2062.convex_measure_le_lem_3808 (V.val ⟨0, s, 0, b - g⟩) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k))]
  have hrel : ConvexMeasureNs2062.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ConvexMeasureNs2062.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    linarith
  have h_sum_mem_hyp_86 : 0 ≤ ConvexMeasureNs2062.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ConvexMeasureNs2062.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) :=
    add_nonneg (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)
  have h_mem_hyp_1056 : Real.log u * (g * K.sig) * (ConvexMeasureNs2062.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ConvexMeasureNs2062.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) ≤
      90 * K.coreArithmeticDef_1504 3 * K.J := by
    have h₁ : Real.log u * (g * K.sig) ≤ 3 * K.J * (K.Q * K.lam) :=
      mul_le_mul h_log_hyp_118 h_step_hyp_62598 h_ne_zero_hyp_34 (by linarith [hN.core_arithmetic_le_lem_4924])
    have h₂ := mul_le_mul h₁ hrel h_sum_mem_hyp_86
      (by have := hN.core_arithmetic_le_lem_4924; have := hN.core_arithmetic_le_lem_6550; have := hN.tendsto_eventually_lem_46; positivity)
    have e : 3 * K.J * (K.Q * K.lam) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.coreArithmeticDef_1504 3 * K.J := by
      rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
      field_simp
      ring
    linarith
  have hfin : 90 * K.coreArithmeticDef_1504 3 * K.J + 5 * K.coreArithmeticDef_1504 5 * K.J ≤ 3 * K.coreArithmeticDef_1504 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.core_arithmetic_le_lem_574 (i := 2) (j := 3) (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have h₂ := mul_le_mul_of_nonneg_right (hN.core_arithmetic_le_lem_574 (i := 2) (j := 5) (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have h₃ := mul_pos (hN.convex_measure_lt_lem_126 2) hN.core_arithmetic_le_lem_4924
    linarith
  calc CoreArithmeticNs908.logSumDef_22 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩)
      ≤ CoreArithmeticNs908.logSumDef_22 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + CoreArithmeticNs908.logSumDef_22 A u (g * K.sig) ((h 0).step c) (V.val ⟨0, s, 0, b - g⟩) :=
        e2 A u (g * K.sig) _ _ _ h_ne_zero_hyp_34
    _ ≤ CoreArithmeticNs908.logSumDef_22 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (CoreArithmeticNs908.logSumDef_22 A u (g * K.sig) ((h 0).step c) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) + CoreArithmeticNs908.logSumDef_22 A u (g * K.sig) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add le_rfl (e2 A u (g * K.sig) _ _ _ h_ne_zero_hyp_34)
    _ ≤ Real.log u * (g * K.sig) * ConvexMeasureNs2062.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (5 * K.coreArithmeticDef_1504 5 * K.J + Real.log u * (g * K.sig) * ConvexMeasureNs2062.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add (e1 A u (g * K.sig) _ _ h_ne_zero_hyp_34).2
          (add_le_add (hmono.trans hmid) (e1 A u (g * K.sig) _ _ h_ne_zero_hyp_34).2)
    _ = Real.log u * (g * K.sig) * (ConvexMeasureNs2062.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ConvexMeasureNs2062.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) +
        5 * K.coreArithmeticDef_1504 5 * K.J := by ring
    _ ≤ 90 * K.coreArithmeticDef_1504 3 * K.J + 5 * K.coreArithmeticDef_1504 5 * K.J := by linarith
    _ ≤ 3 * K.coreArithmeticDef_1504 2 * K.J := hfin

end Arithmetic2.E.CoreArithmeticNs3364

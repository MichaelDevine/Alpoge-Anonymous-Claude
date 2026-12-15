import Proofs.CoreArithmetic.CoreArithmeticNs3364ExtendSumEqInjPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart17
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CombinatoricsGraphEqPart3

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem core_arithmetic_le_lem_958 (h : K.CombinatoricsGraphNs1010) {ℓ N X₀ h_step_hyp_61914 : ℝ} (hN : 1 ≤ N)
    (h_le_hyp_7132 : ℓ ≤ K.coreArithmeticDef_2540) (h_step_hyp_40824 : 0 ≤ X₀)
    (h_le_hyp_4282 : K.coreArithmeticDef_2540 * X₀ ≤ (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J / 2) (h_le_hyp_9394 : 0 ≤ h_step_hyp_61914)
    (h_le_hyp_12756 : h_step_hyp_61914 ≤ N * (K.Q * K.coreArithmeticDef_152)) :
    ℓ * (N * K.mvpolyPolyFinrankDef 50 * X₀ + K.mvpolyPolyFinrankDef 60 * (h_step_hyp_61914 + 2 * (N * K.mvpolyPolyFinrankDef 50)) + 1) ≤
      N * ((K.mvpolyPolyFinrankDef 9 - 2 * K.mvpolyPolyFinrankDef 10) * K.coreArithmeticDef_152 * K.J) := by
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have val_fld_4140 := h.core_arithmetic_le_lem_2562
  have val_fld_4070 : 0 ≤ N := zero_le_one.trans hN
  set P := N * (K.coreArithmeticDef_152 * K.J) with hP
  have hP0 : 0 ≤ P := by positivity
  have h_eq_hyp_4058 : (K.Q : ℝ) ^ 8 * K.mvpolyPolyFinrankDef 50 = K.mvpolyPolyFinrankDef 42 := h.core_arithmetic_eq_lem_7064 rfl
  have h_eq_hyp_7632 : (K.Q : ℝ) ^ 31 * K.mvpolyPolyFinrankDef 73 = K.mvpolyPolyFinrankDef 42 := h.core_arithmetic_eq_lem_7064 rfl
  have eL : K.coreArithmeticDef_2540 * K.mvpolyPolyFinrankDef 60 = K.mvpolyPolyFinrankDef 73 * K.J := K.core_arithmetic_eq_lem_19818 60
  have h_le_hyp_7904 := (h.core_arithmetic_le_lem_6698 50).le
  have h_le_hyp_4054 := (h.core_arithmetic_le_lem_6698 60).le
  have b₁ : ℓ * (N * K.mvpolyPolyFinrankDef 50 * X₀) ≤ K.mvpolyPolyFinrankDef 42 * P / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J / 2 :=
      (mul_le_mul_of_nonneg_right h_le_hyp_7132 h_step_hyp_40824).trans h_le_hyp_4282
    calc ℓ * (N * K.mvpolyPolyFinrankDef 50 * X₀) = N * K.mvpolyPolyFinrankDef 50 * (ℓ * X₀) := by ring
      _ ≤ N * K.mvpolyPolyFinrankDef 50 * ((K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J / 2) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg val_fld_4070 h_le_hyp_7904)
      _ = K.mvpolyPolyFinrankDef 42 * P / 2 := by rw [← h_eq_hyp_4058]; ring
  have b₂ : ℓ * (K.mvpolyPolyFinrankDef 60 * (h_step_hyp_61914 + 2 * (N * K.mvpolyPolyFinrankDef 50))) ≤ K.mvpolyPolyFinrankDef 42 * P := by
    have h_le_hyp_5594 : K.mvpolyPolyFinrankDef 50 ≤ K.coreArithmeticDef_152 := K.core_arithmetic_eq_lem_9314 ▸ h.core_arithmetic_le_lem_1632 (by norm_num)
    have h_le_hyp_5894 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have := h.core_arithmetic_le_lem_3370 (i := 1) (j := 31) (by norm_num)
      linarith [h.core_arithmetic_le_lem_3718, pow_one (K.Q : ℝ)]
    calc ℓ * (K.mvpolyPolyFinrankDef 60 * (h_step_hyp_61914 + 2 * (N * K.mvpolyPolyFinrankDef 50)))
        ≤ K.coreArithmeticDef_2540 * (K.mvpolyPolyFinrankDef 60 * (N * (K.Q * K.coreArithmeticDef_152) + 2 * (N * K.coreArithmeticDef_152))) :=
          mul_le_mul h_le_hyp_7132 (mul_le_mul_of_nonneg_left (by nlinarith) h_le_hyp_4054)
            (mul_nonneg h_le_hyp_4054 (add_nonneg h_le_hyp_9394 (mul_nonneg zero_le_two (mul_nonneg val_fld_4070 h_le_hyp_7904))))
            h.core_arithmetic_lt_lem_26.le
      _ = K.mvpolyPolyFinrankDef 73 * ((K.Q : ℝ) + 2) * P := by
          linear_combination (K.Q + 2) * (N * K.coreArithmeticDef_152) * eL
      _ ≤ K.mvpolyPolyFinrankDef 73 * (K.Q : ℝ) ^ 31 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_5894 (h.core_arithmetic_le_lem_6698 73).le) hP0
      _ = K.mvpolyPolyFinrankDef 42 * P := by rw [← h_eq_hyp_7632]; ring
  have b₃ : ℓ ≤ K.mvpolyPolyFinrankDef 42 * P := by
    have h_coeff_eq_hyp_4 : K.coreArithmeticDef_2540 ≤ K.J := div_le_self matrix_eq_zero_lem_168.le (h.core_arithmetic_le_lem_3050 13)
    have h1 : 1 ≤ K.mvpolyPolyFinrankDef 42 * N * K.coreArithmeticDef_152 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.core_arithmetic_le_lem_5662 (by norm_num)) hN) h.core_arithmetic_le_lem_2964
    calc ℓ ≤ K.J := h_le_hyp_7132.trans h_coeff_eq_hyp_4
      _ ≤ K.mvpolyPolyFinrankDef 42 * N * K.coreArithmeticDef_152 * K.J := le_mul_of_one_le_left matrix_eq_zero_lem_168.le h1
      _ = K.mvpolyPolyFinrankDef 42 * P := by ring
  have hm : 2 * K.mvpolyPolyFinrankDef 10 + 3 * K.mvpolyPolyFinrankDef 42 ≤ K.mvpolyPolyFinrankDef 9 := by
    have c₁ := h.core_arithmetic_le_lem_548 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.core_arithmetic_le_lem_548 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.core_arithmetic_le_lem_1632 (i := 9) (j := 41) (by norm_num)
    linarith [h.core_arithmetic_le_lem_6698 10, h.core_arithmetic_le_lem_6698 42]
  have h_eq_hyp_7688 := mul_le_mul_of_nonneg_right hm hP0
  have h_le_hyp_5064 := mul_nonneg (h.core_arithmetic_le_lem_6698 42).le hP0
  clear_value P
  subst hP
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_1230 {σ : Type} [Finite σ] (Z : σ → convexMeasureDef_228) (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  have := Fintype.ofFinite σ
  (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82).comp f

omit [Fintype ι] [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_5484 (z : ι → ℤ) (E : MatrixLinearNs1586 dep → convexMeasureDef_228) (α : MatrixLinearNs1586 dep) (ω : towerBound) :
    G.matrix_linear_exists_lem dep z E α ω = G.matrix_linear_exists_lem dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem convex_measure_eq_of_zmod_lem_38 (z : ι → ℤ) (E : MatrixLinearNs1586 dep → convexMeasureDef_228) :
    G.matrix_linear_exists_lem dep z E = fun α ω => G.matrix_linear_exists_lem dep z (fun α' => E α' ω) α :=
  funext₂ (core_arithmetic_eq_lem_5484 z E)

omit [Fintype ι] [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_6358 (g : SchemesCurvesNs400) (z : ι → ℤ) (E : MatrixLinearNs1586 dep → convexMeasureDef_228) :
    convexMeasureDef_894 g (G.matrix_linear_exists_lem dep z E) = G.matrix_linear_exists_lem dep z (convexMeasureDef_894 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

namespace CoreArithmeticNs1506
variable {R : CoreArithmeticLawsNs4 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem core_arithmetic_prop_lem_670 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (hg : CoreArithmeticNs1506 R q m) :
    IsLogLePred16 K q (R.submodule_eq_lem_8 q m) R.matrixDef_10 (absDef_426 K dep ∘ absAbsDef_20 K dep τ) := by
  intro N s t y hN hst hy
  have diff_on_diff_exists_lem_8 := Real.log_natCast_nonneg (q : ℕ)
  have hℓ : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := mul_nonneg m.cast_nonneg diff_on_diff_exists_lem_8
  have h_le_hyp_7132 : (m : ℝ) * Real.log (q : ℕ) ≤ K.coreArithmeticDef_2540 := hg.hi.trans (by linarith [h.abelian_heights_le_lem_248.1])
  obtain ⟨a, h_step_hyp_1920, h_step_hyp_40300, h_step_hyp_8954, h_step_hyp_55284⟩ :=
    core_arithmetic_eq_zero_lem_612 h hs N s t (m * Real.log (q : ℕ)) hst hg.lo
  have hya : K.CoreArithmeticNs3568 R.Z a y (N * K.mvpolyPolyFinrankDef 50) 10 (K.Q ^ 10) :=
    hy.polynomial_rings_prop_of_inj_lem h (inj_eq_lem_442 hs) h_step_hyp_1920 h_step_hyp_40300
  have sumDef_588 := (K.core_arithmetic_prop_of_card_lem_42 h (Z' := R.Z) 1 R.val_fld_160 (fun x => (core_arithmetic_le_lem_182 h x).2)
    (card_le_lem_654 h hs).1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have := h.core_arithmetic_le_lem_5590 (i := 10) (j := 59) (by norm_num)
    have := h.core_arithmetic_le_lem_418 10
    omega
  have hip := (abs_le.1 (hya.abs_le_lem_2208 h sumDef_588 R.val_fld_4074 le_rfl (by norm_num) hc).2.1).1
  have h_eq_hyp_3518 := ((A.pl q).convex_measure_eq_zero_lem_526 y ((m : ℝ≥0) • R.y₀)).1
  rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_5064, NNReal.coe_natCast] at h_eq_hyp_3518
  have h_sum_hyp_8 := core_arithmetic_le_lem_958 h (Nat.one_le_cast.2 hN) h_le_hyp_7132 (X₀ := CoreArithmeticNs3958.coreArithmeticDef_1642 K.level
      (absDef_320 K dep τ) 0)
    (Real.sqrt_nonneg _) (combinatorics_graph_le_lem_1258 h hs) (h_step_hyp_61914 := CoreArithmeticNs3958.coreArithmeticDef_1642
        K.level a 0)
    (Real.sqrt_nonneg _) h_step_hyp_8954
  have := mul_le_mul_of_nonneg_left h_eq_hyp_3518 diff_on_diff_exists_lem_8
  have := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 hip) hℓ
  unfold CoreArithmeticLawsNs4.submodule_eq_lem_8
  linarith

theorem core_arithmetic_eq_lem_25358 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (hg : CoreArithmeticNs1506 R q m) :
    IsLogExistsPred36 K q (fun l => m * absDef_128 K τ l) (R.submodule_eq_lem_8 q m) R.matrixDef_10 := by
  obtain ⟨-, -, -, -, h_step_hyp_26678, -, -, -, -, h_step_hyp_61678, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_38768,
    h_step_hyp_54214, -, -, -, -, -⟩ := core_arithmetic_eq_lem_20226
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨contDef_50, h_step_hyp_41970, h_eq_hyp_5348⟩ := hg.core_arithmetic_prop_lem_474 h hs
  have IsConvexMeasureExistsPred82 : ∀ α, Loc (R.Z α) := R.val_fld_160.1
  have hπ := h.normDef_24.1
  have h_step_hyp_9082 : IsPrimeInjNePred (fun β : WittSubspaceNs122 dep => (.inr (β, false) : CoreArithmeticStruct32 K dep))
      fun β => .inr (β, true) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_step_hyp_17684 : ∀ β : WittSubspaceNs122 dep, |((y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ℝ)| *
      Real.exp (absDef_426 K dep (.inr (β, true)) + K.val_fld_3760) ≤
        Real.exp (absDef_426 K dep (.inr (β, false))) := by
    intro β
    calc |((y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ℝ)| * Real.exp (K.val_fld_3760 + K.val_fld_3760)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.val_fld_3760 + K.val_fld_3760) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.val_fld_3760) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp K.val_fld_486 := Real.exp_le_exp.2 h.abelian_heights_le_lem_248.2.2.2.1
  obtain ⟨IsConvexMeasureExistsPred54, h_integral_le_hyp_12⟩ := h.combinatorics_graph_prop_of_exp_card_lem (fun β => y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) h_step_hyp_9082
    hs.card_le_fld_12 R.val_fld_160 h_step_hyp_17684
  change IsConvexMeasureExistsPred96 _ (coreArithmeticDef_2882 (coreArithmeticDef_2176 K dep y) R.Z) _ at h_integral_le_hyp_12
  have h_step_hyp_1702 : IsConvexMeasureExistsPred96 (convexMeasureDef_894 IsConvexMeasureExistsPred54 (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) (K.π / 4) := by
    have := h_step_hyp_26678 _ _ _ h_integral_le_hyp_12 fun (x : CoreArithmeticStruct266 K dep) v => v (.inl x)
    simp only [coreArithmeticDef_2882, core_arithmetic_eq_lem_11570] at this
    exact this
  have h_nat_deg_eq_hyp : dist (IsConvexMeasureExistsPred54 • R.submodule_eq_lem_8 q m) (R.submodule_eq_lem_8 q m) ≤ m * (3 * K.mvpolyPolyFinrankDef 60) :=
    hg.core_arithmetic_le_lem_5602 h hs IsConvexMeasureExistsPred54 (h_step_hyp_1702.trans (by linarith))
  refine ⟨contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50, ?_, ?_⟩
  ·
    set Λ := R.submodule_eq_lem_8 q m
    have hdist : dist ((contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) • Λ) Λ ≤ 2 * dist (contDef_50 • Λ) Λ + dist (IsConvexMeasureExistsPred54 • Λ) Λ := by
      calc dist ((contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) • Λ) Λ = dist (IsConvexMeasureExistsPred54 • contDef_50 • Λ) (contDef_50 • Λ) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul contDef_50, smul_inv_smul]
        _ ≤ dist (IsConvexMeasureExistsPred54 • contDef_50 • Λ) (IsConvexMeasureExistsPred54 • Λ) + dist (IsConvexMeasureExistsPred54 • Λ) Λ + dist Λ (contDef_50 • Λ) :=
            dist_triangle4 _ _ _ _
        _ = 2 * dist (contDef_50 • Λ) Λ + dist (IsConvexMeasureExistsPred54 • Λ) Λ := by
            rw [_root_.dist_smul, dist_comm Λ]; ring
    have h_log_hyp_228 : (m : ℝ) * Real.log (q : ℕ) ≤ K.coreArithmeticDef_2540 :=
      hg.hi.trans (by linarith [h.abelian_heights_le_lem_248.1])
    have h_eq_hyp_3380 : K.coreArithmeticDef_2540 * ((K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) = K.mvpolyPolyFinrankDef 11 * K.J := by
      have h1 := K.core_arithmetic_eq_lem_19818 0
      have h2 : (K.Q : ℝ) ^ 2 * K.mvpolyPolyFinrankDef 13 = K.mvpolyPolyFinrankDef 11 := h.core_arithmetic_eq_lem_7064 rfl
      rw [K.core_arithmetic_eq_lem_9314] at h1
      linear_combination (K.Q : ℝ) ^ 2 * h1 + K.J * h2
    have h_eq_hyp_7632 := K.core_arithmetic_eq_lem_19818 60
    have h_le_hyp_2322 : K.mvpolyPolyFinrankDef 73 ≤ K.mvpolyPolyFinrankDef 11 := h.core_arithmetic_le_lem_1632 (by norm_num)
    have h_step_hyp_13094 : 100 * K.mvpolyPolyFinrankDef 11 ≤ K.mvpolyPolyFinrankDef 10 := h.core_arithmetic_le_lem_548 (by norm_num)
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) + 3 * K.mvpolyPolyFinrankDef 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (h.core_arithmetic_le_lem_914 2).le h.core_arithmetic_le_lem_2562.le))
        (mul_nonneg (by norm_num) (h.core_arithmetic_le_lem_6698 60).le)
    calc Real.log (q : ℕ) * dist ((contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) • Λ) Λ
        ≤ Real.log (q : ℕ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152)) +
            m * (3 * K.mvpolyPolyFinrankDef 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) (Real.log_natCast_nonneg _)
      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) + 3 * K.mvpolyPolyFinrankDef 60) := by
          ring
      _ ≤ K.coreArithmeticDef_2540 * (4 * ((K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) + 3 * K.mvpolyPolyFinrankDef 60) :=
          mul_le_mul_of_nonneg_right h_log_hyp_228 hB
      _ = (4 * K.mvpolyPolyFinrankDef 11 + 3 * K.mvpolyPolyFinrankDef 73) * K.J := by
          linear_combination 4 * h_eq_hyp_3380 + 3 * h_eq_hyp_7632
      _ ≤ K.mvpolyPolyFinrankDef 10 * K.J :=
          mul_le_mul_of_nonneg_right (by linarith [h.core_arithmetic_le_lem_6698 11]) h.core_arithmetic_le_lem_4924.le
  ·
    set u : ℤ := ((q : ℕ) : ℤ) ^ m with hu
    have CoreArithmeticNs3744 : IsConvexMeasureExistsPred96 (convexMeasureDef_894 contDef_50 R.matrixDef_10)
        (fun α ω => IsConvexMeasureLePred18 K dep τ u (fun α' => R.Z α' ω) (absAbsDef_20 K dep τ α)) (K.π / 4) :=
      h_step_hyp_26678 _ _ _ h_step_hyp_41970 fun α v => v (absAbsDef_20 K dep τ α)
    have h_step_hyp_1564 : ∀ α, Loc (convexMeasureDef_894 contDef_50 R.matrixDef_10 α) := fun α => (IsConvexMeasureExistsPred82 _).convex_measure_eq_lem_1760 contDef_50
    have h_step_hyp_62470 : ∀ α, Loc ((fun α ω => IsConvexMeasureLePred18 K dep τ u (fun α' => R.Z α' ω)
        (absAbsDef_20 K dep τ α) : MatrixLinearNs1586 dep → convexMeasureDef_228) α) :=
      fun α => core_arithmetic_eq_lem_1230 R.Z IsConvexMeasureExistsPred82 fun v => IsConvexMeasureLePred18 K dep τ u v (absAbsDef_20 K dep τ α)
    have E2 := h_step_hyp_61678 _ _ _ IsConvexMeasureExistsPred54 h_step_hyp_1564 h_step_hyp_62470 CoreArithmeticNs3744
    have CoreArithmeticNs2568 : IsConvexMeasureExistsPred96 (convexMeasureDef_894 IsConvexMeasureExistsPred54
        fun α ω => IsConvexMeasureLePred18 K dep τ u (fun α' => R.Z α' ω) (absAbsDef_20 K dep τ α))
        (fun α ω => IsConvexMeasureLePred18 K dep τ u (coreArithmeticDef_2176 K dep y fun α' => R.Z α' ω) (absAbsDef_20 K dep τ α))
        (K.π / 4) :=
      h_step_hyp_26678 _ _ _ h_integral_le_hyp_12 fun α v => IsConvexMeasureLePred18 K dep τ u v (absAbsDef_20 K dep τ α)
    have ArtinGaloisNs896 : (fun α (ω : towerBound) => IsConvexMeasureLePred18 K dep τ u (coreArithmeticDef_2176 K dep y fun α' => R.Z α' ω)
          (absAbsDef_20 K dep τ α)) =
        G.matrix_linear_exists_lem dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * absDef_128 K τ l))
          (fun α ω => IsConvexMeasureLePred18 K dep τ u (fun α' => R.Z α' ω) (absAbsDef_20 K dep τ α)) := by
      funext α ω
      rw [core_arithmetic_eq_lem_5484]
      simp only [pow_mul, ← hu]
      exact congrFun (core_arithmetic_eq_lem_4240 hs u y fun α' => R.Z α' ω) α
    rw [ArtinGaloisNs896] at CoreArithmeticNs2568
    have E6 := h_step_hyp_26678 _ _ _ (h_step_hyp_38768 _ _ _ CoreArithmeticNs3744) fun α v =>
      G.matrix_linear_exists_lem dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * absDef_128 K τ l)) v α
    rw [← convex_measure_eq_of_zmod_lem_38, ← convex_measure_eq_of_zmod_lem_38] at E6
    have T := h_step_hyp_54214 _ _ _ _ _ (h_step_hyp_54214 _ _ _ _ _ E2 CoreArithmeticNs2568) E6
    have h_step_hyp_16726 : ∀ α, Loc (convexMeasureDef_894 IsConvexMeasureExistsPred54 (convexMeasureDef_894 contDef_50 R.matrixDef_10) α) :=
        fun α => ((IsConvexMeasureExistsPred82 _).convex_measure_eq_lem_1760 contDef_50).convex_measure_eq_lem_1760 IsConvexMeasureExistsPred54
    have h_step_hyp_51300 : ∀ α, Loc (G.matrix_linear_exists_lem dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * absDef_128 K τ l))
        (convexMeasureDef_894 contDef_50 R.matrixDef_10) α) := by
      intro α
      rw [convex_measure_eq_of_zmod_lem_38]
      exact core_arithmetic_eq_lem_1230 (convexMeasureDef_894 contDef_50 R.matrixDef_10) h_step_hyp_1564 fun v =>
        G.matrix_linear_exists_lem dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * absDef_128 K τ l)) v α
    have E7 := h_step_hyp_61678 _ _ _ contDef_50⁻¹ h_step_hyp_16726 h_step_hyp_51300 T
    have hInv : convexMeasureDef_894 contDef_50⁻¹ (convexMeasureDef_894 contDef_50 R.matrixDef_10) = R.matrixDef_10 := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : convexMeasureDef_894 (contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) R.matrixDef_10 = convexMeasureDef_894 contDef_50⁻¹ (convexMeasureDef_894 IsConvexMeasureExistsPred54 (convexMeasureDef_894 contDef_50
        R.matrixDef_10)) := by
      rw [hComp, hComp]
    rw [core_arithmetic_eq_lem_6358, hInv, ← hH] at E7
    exact E7.trans (by linarith)

end CoreArithmeticNs1506

end ExplicitBounds.CoreArithmeticNs3364

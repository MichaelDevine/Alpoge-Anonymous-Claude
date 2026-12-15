module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12Part4
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart14
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart22

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem measurable_le_of_prime_lem {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W) (hp : 7 ≤ p)
    {η l : ℝ} (h_lt_hyp_1032 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) (h_le_hyp_860 : MatrixLinearNs370.coreArithmeticDef_804 η l ⊆ Set.Ico 1 (p : ℝ))
    {U : ℝ → ℝ≥0} (hU : ConvexMeasureNs1140 p U) (val_fld_4958 : ∀ μ, U μ ≤ 1) (h_eq_hyp_8038 : ∀ μ ∈ MatrixLinearNs370.coreArithmeticDef_804 η l, U μ = 1) :
    ∃ h_step_hyp_16430 γ₂ : ℝ → ℝ≥0, Measurable h_step_hyp_16430 ∧ Measurable γ₂ ∧ (∀ μ, (h_step_hyp_16430 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧ (∀ μ ∈ Set.Ico 1 (p : ℝ), h_step_hyp_16430 μ - MatrixLinearNs370.matrixLinearDef_20 η l = MatrixLinearNs370.IsSuppAbsLePred η l μ) ∧
      ∀ e₁ e₂ : towerBound → ZMod p, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) →
        IsConvexMeasureExistsPred82 p (fun i => ((convexMeasureDef_106 i : ℕ) : ℤ)) (fun v => D.zmod_eq_of_measurable_lem_2 (l.toNNReal • U) fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod p) * e₂ ω) 6 =
          D.zmod_eq_of_measurable_lem_2 h_step_hyp_16430 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ D.zmod_eq_of_measurable_lem_2 γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  classical
  have h_step_hyp_60138 : MatrixLinearNs370.lo η l = l * (1 - η / 4) := rfl
  have h_step_hyp_43346 : MatrixLinearNs370.polynomial_rings_prop_lem_12 η l = l * (1 + η / 2) := rfl
  have h_exp_hyp_76 : MatrixLinearNs370.lo η l < MatrixLinearNs370.polynomial_rings_prop_lem_12 η l := by rw [h_step_hyp_60138, h_step_hyp_43346]; nlinarith
  have h_le_hyp_3136 : 1 ≤ MatrixLinearNs370.lo η l := by
    by_contra h
    push_neg at h
    have hx : (MatrixLinearNs370.lo η l + min 1 (MatrixLinearNs370.polynomial_rings_prop_lem_12 η l)) / 2 ∈ MatrixLinearNs370.coreArithmeticDef_804 η l := by
      constructor
      · have := lt_min h h_exp_hyp_76; linarith
      · have := min_le_right 1 (MatrixLinearNs370.polynomial_rings_prop_lem_12 η l); have := lt_min h h_exp_hyp_76; linarith
    have := (h_le_hyp_860 hx).1
    have := min_le_left 1 (MatrixLinearNs370.polynomial_rings_prop_lem_12 η l)
    have := lt_min h h_exp_hyp_76
    linarith
  have h_le_hyp_762 : MatrixLinearNs370.polynomial_rings_prop_lem_12 η l ≤ p := by
    by_contra h
    push_neg at h
    have hx : (max (p : ℝ) (MatrixLinearNs370.lo η l) + MatrixLinearNs370.polynomial_rings_prop_lem_12 η l) / 2 ∈ MatrixLinearNs370.coreArithmeticDef_804 η l := by
      constructor
      · have := max_lt h h_exp_hyp_76; have := le_max_right (p : ℝ) (MatrixLinearNs370.lo η l); linarith
      · have := max_lt h h_exp_hyp_76; linarith
    have := (h_le_hyp_860 hx).2
    have := le_max_left (p : ℝ) (MatrixLinearNs370.lo η l)
    have := max_lt h h_exp_hyp_76
    linarith
  set N : Finset (OnePoint (ZMod p)) := zmodDef_28 p with hN
  set core_arithmetic_eq_lem_5898 : OnePoint (ZMod p) := ((6 : ZMod p) : OnePoint (ZMod p)) with h_lt_hyp_2168
  set t2 : OnePoint (ZMod p) := ((2 : ZMod p) : OnePoint (ZMod p)) with polynomial_rings_eq_lem_2624
  set γ : ℝ → ℝ≥0 := l.toNNReal • U with h_step_hyp_14522
  have hγ : ConvexMeasureNs1140 p γ := hU.smul _
  have hcard : N.card = 3 := ConvexMeasureFrameNs.card_zmod_ne_lem_8 hp
  set a : ℝ → ℝ≥0 := ConvexMeasureFrameNs.hom (ConvexMeasureFrameNs.ArtinGaloisStruct12 N) γ with h_step_hyp_7092
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => ConvexMeasureFrameNs.hom (ConvexMeasureFrameNs.abelian_heights_eq_lem_3072 N core_arithmetic_eq_lem_5898 t) γ with h_step_hyp_47810
  have ha : ConvexMeasureNs1140 p a := (ConvexMeasureFrameNs.card_prop_lem_12 N).convex_measure_eq_lem_3674 hγ
  have hb : ∀ t, ConvexMeasureNs1140 p (b t) := fun t => (ConvexMeasureFrameNs.card_prop_lem_16 N core_arithmetic_eq_lem_5898 t).convex_measure_eq_lem_3674 hγ
  have h_ne_zero_hyp_1462 : ∀ μ, (γ μ : ℝ) ≤ l := by
    intro μ
    have h1 : (U μ : ℝ) ≤ 1 := by exact_mod_cast val_fld_4958 μ
    have h0 : (0 : ℝ) ≤ U μ := (U μ).2
    simp only [h_step_hyp_14522, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith
  have hsum : ∀ μ, 0 < μ → ∀ t, ((a + b t) μ : ℝ) =
      μ * ((3 * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) - zmodZmodDef_264 N (γ μ / μ.toNNReal)) / 2) +
        μ * (ConvexMeasureFrameNs.abelian_heights_eq_lem_3072 N core_arithmetic_eq_lem_5898 t (γ μ / μ.toNNReal) : ℝ) := by
    intro μ hμ t
    simp only [Pi.add_apply, NNReal.coe_add, h_step_hyp_7092, h_step_hyp_47810, ConvexMeasureFrameNs.convex_measure_le_lem_1304 hμ.le,
      ConvexMeasureFrameNs.card_eq_lem_176, hcard]
    push_cast
    ring
  have h_step_hyp_17218 : ∀ t ω, (ConvexMeasureFrameNs.abelian_heights_eq_lem_3072 N core_arithmetic_eq_lem_5898 t ω : ℝ) ≤ zmodZmodDef_264 N ω := by
    intro t ω
    unfold ConvexMeasureFrameNs.abelian_heights_eq_lem_3072
    split_ifs <;> simp
  have h_le_hyp_6468 : ∀ ω : ℝ≥0, (zmodZmodDef_264 N ω : ℝ) ≤ 3 * ω := by
    intro ω
    have := ConvexMeasureFrameNs.card_eq_zero_lem_22 N ω
    rw [hcard] at this
    exact_mod_cast this
  have h_lt_hyp_14 : ∀ μ, 0 < μ → μ * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) = γ μ := by
    intro μ hμ
    rw [ConvexMeasureFrameNs.convex_measure_eq_zero_lem_240 hμ.le]
    field_simp
  have hbound : ∀ t μ, ((a + b t) μ : ℝ) ≤ 3 * l := by
    intro t μ
    rcases le_or_gt μ 0 with hμ | hμ
    · have : μ.toNNReal = 0 := Real.toNNReal_of_nonpos hμ
      simp [h_step_hyp_7092, h_step_hyp_47810, ConvexMeasureFrameNs.hom, this]
      nlinarith
    · rw [hsum μ hμ t]
      have h1 := h_step_hyp_17218 t (γ μ / μ.toNNReal)
      have h2 := h_le_hyp_6468 (γ μ / μ.toNNReal)
      have h3 := h_lt_hyp_14 μ hμ
      have h4 := h_ne_zero_hyp_1462 μ
      have m1 := mul_le_mul_of_nonneg_left h1 hμ.le
      have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left h2 hμ.le
      nlinarith
  refine ⟨a + b core_arithmetic_eq_lem_5898, a + b t2, (ha.add (hb core_arithmetic_eq_lem_5898)).1, (ha.add (hb t2)).1, fun μ => hbound core_arithmetic_eq_lem_5898 μ,
    fun μ => hbound t2 μ, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨hμ1, hμp⟩ := hμ
    have hμ0 : 0 < μ := by linarith
    have core_arithmetic_eq_lem_15176 := hsum μ hμ0 core_arithmetic_eq_lem_5898
    have h_step_hyp_30160 := h_lt_hyp_14 μ hμ0
    set ω : ℝ≥0 := γ μ / μ.toNNReal with hω
    have hθ : (MatrixLinearNs370.matrixLinearDef_20 η l : ℝ) = l * (2 - η / 2) := Real.coe_toNNReal _ (by nlinarith)
    by_cases hw : μ ∈ MatrixLinearNs370.coreArithmeticDef_804 η l
    · have h_eq_hyp_5566 : U μ = 1 := h_eq_hyp_8038 μ hw
      have h_le_hyp_7870 : (γ μ : ℝ) = l := by simp [h_step_hyp_14522, h_eq_hyp_5566, Real.coe_toNNReal _ hl.le]
      have h_step_hyp_17872 : μ * (ω : ℝ) = l := by rw [h_step_hyp_30160, h_le_hyp_7870]
      obtain ⟨hW, h_step_hyp_25648⟩ := core_arithmetic_eq_lem_13486 hp h_lt_hyp_1032 hη hl hw h_step_hyp_17872
      rw [← hN] at hW h_step_hyp_25648
      have val_fld_2332 : (ConvexMeasureFrameNs.abelian_heights_eq_lem_3072 N core_arithmetic_eq_lem_5898 core_arithmetic_eq_lem_5898 ω : ℝ) = zmodZmodDef_264 N ω := by
        unfold ConvexMeasureFrameNs.abelian_heights_eq_lem_3072; rw [if_pos (h_step_hyp_25648 core_arithmetic_eq_lem_5898)]
      have zmodDef_48 : ((a + b core_arithmetic_eq_lem_5898) μ : ℝ) = min (3 * l - μ) (2 * μ) := by
        rw [core_arithmetic_eq_lem_15176, val_fld_2332, ← hW]; ring
      obtain ⟨h1, h2⟩ := hw
      rw [h_step_hyp_60138] at h1
      rw [h_step_hyp_43346] at h2
      have m1 := mul_le_mul_of_nonneg_left hη hl.le
      have IsSumExistsPred28 : MatrixLinearNs370.matrixLinearDef_20 η l ≤ (a + b core_arithmetic_eq_lem_5898) μ := by
        rw [← NNReal.coe_le_coe, hθ, zmodDef_48]; apply le_min <;> nlinarith
      apply NNReal.eq
      rw [NNReal.coe_sub IsSumExistsPred28, hθ, zmodDef_48]
      unfold MatrixLinearNs370.IsSuppAbsLePred
      rw [Real.coe_toNNReal _ (by rw [h_step_hyp_60138, h_step_hyp_43346]; apply le_min <;> nlinarith), h_step_hyp_60138, h_step_hyp_43346,
        ← min_sub_sub_right]
      congr 1 <;> ring
    · have hψ : MatrixLinearNs370.IsSuppAbsLePred η l μ = 0 := by
        unfold MatrixLinearNs370.IsSuppAbsLePred
        apply Real.toNNReal_of_nonpos
        simp only [MatrixLinearNs370.coreArithmeticDef_804, Set.mem_Ioo, not_and_or, not_lt] at hw
        rcases hw with h | h
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by linarith)
      rw [hψ]
      apply tsub_eq_zero_of_le
      rw [← NNReal.coe_le_coe, hθ, core_arithmetic_eq_lem_15176]
      have hle := core_arithmetic_le_lem_1718 hp h_lt_hyp_1032 hη hl h_le_hyp_3136 h_le_hyp_762 hμ1 hμp hw (ω := ω) (by rw [h_step_hyp_30160]; exact h_ne_zero_hyp_1462 μ)
      rw [← hN] at hle
      have h1 := h_step_hyp_17218 core_arithmetic_eq_lem_5898 ω
      have m1 := mul_le_mul_of_nonneg_left h1 hμ0.le
      nlinarith
  · have val_fld_5684 : ∀ i, ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 (D.B (Function.Embedding.refl ℕ)) γ (CoreArithmeticNs2200.coreArithmeticDef_22 p ((convexMeasureDef_106 i : ℕ) : ℤ)) =
        D.zmod_eq_of_measurable_lem_2 γ fun ω => artinGaloisDef_50 p 0 ω + ((convexMeasureDef_106 i : ℕ) : ZMod p) * artinGaloisDef_50 p 1 ω := by
      intro i
      have := zmod_eq_lem_902 D hγ ((convexMeasureDef_106 i : ℕ) : ZMod p)
      simp only [CoreArithmeticNs2200.coreArithmeticDef_22, Int.cast_natCast]
      exact this
    have h0 : ∀ u, u ≠ core_arithmetic_eq_lem_5898 → u ≠ t2 → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0 := by
      intro u hu1 hu2 μ _
      simp only [h_step_hyp_47810, ConvexMeasureFrameNs.hom]
      rw [(ConvexMeasureFrameNs.zmod_eq_zero_lem_74 hp _).2 u hu1 hu2, mul_zero]
    have h_step_hyp_46074 : IsConvexMeasureExistsPred82 p (fun i => ((convexMeasureDef_106 i : ℕ) : ℤ))
        (fun v => D.zmod_eq_of_measurable_lem_2 γ fun ω => artinGaloisDef_50 p 0 ω + ((convexMeasureDef_106 v : ℕ) : ZMod p) * artinGaloisDef_50 p 1 ω) 6 =
        D.zmod_eq_of_measurable_lem_2 (a + b core_arithmetic_eq_lem_5898) (fun ω => artinGaloisDef_50 p 0 ω + 6 * artinGaloisDef_50 p 1 ω) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (a + b t2) (fun ω => artinGaloisDef_50 p 0 ω + 2 * artinGaloisDef_50 p 1 ω) := by
      calc _ = zmodDef_6 p (CoreArithmeticNs2200.convexMeasureDef_14 p fun i => ((convexMeasureDef_106 i : ℕ) : ℤ)) (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 (D.B (Function.Embedding.refl ℕ)) γ)
              (CoreArithmeticNs2200.coreArithmeticDef_22 p 6) := CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 val_fld_5684 6
        _ = zmodDef_6 p N (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 (D.B (Function.Embedding.refl ℕ)) γ) core_arithmetic_eq_lem_5898 := by
              rw [CoreArithmeticNs2200.combinatorics_graph_eq_lem_990]; simp only [CoreArithmeticNs2200.coreArithmeticDef_22, Int.cast_ofNat]; rfl
        _ = ConvexMeasureFrameNs.polynomial_rings_prop_of_mvpoly_poly_lem_412 (D.B (Function.Embedding.refl ℕ)) N core_arithmetic_eq_lem_5898 γ := ConvexMeasureFrameNs.convex_measure_eq_lem_5394 _ N core_arithmetic_eq_lem_5898 hγ
        _ = ConvexMeasureFrameNs.field (D.B (Function.Embedding.refl ℕ)) a b := rfl
        _ = ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 (D.B (Function.Embedding.refl ℕ)) (a + b core_arithmetic_eq_lem_5898) core_arithmetic_eq_lem_5898 ⊞₂
              ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 (D.B (Function.Embedding.refl ℕ)) (a + b t2) t2 :=
            (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 N core_arithmetic_eq_lem_5898 hγ).convex_measure_eq_lem_4650 _ (ConvexMeasureFrameNs.zmod_ne_lem_30 hp) h0
        _ = _ := congrArg₂ (· ⊞₂ ·) (zmod_eq_lem_902 D (ha.add (hb core_arithmetic_eq_lem_5898)) 6) (zmod_eq_lem_902 D (ha.add (hb t2)) 2)
    intro e₁ e₂ he
    obtain ⟨g, hg1, hg2⟩ := MatrixLinearNs1134.combinatorics_graph_eq_lem_380 convex_measure_eq_lem_6372 he
    have h1 : ∀ ω, artinGaloisDef_50 p 0 (g.1.symm ω) = e₁ ω := fun ω => congrFun hg1 ω
    have h2 : ∀ ω, artinGaloisDef_50 p 1 (g.1.symm ω) = e₂ ω := fun ω => congrFun hg2 ω
    have h_step_hyp_45128 : ∀ {γ' : ℝ → ℝ≥0}, ConvexMeasureNs1140 p γ' → ∀ c : ZMod p,
        g • D.zmod_eq_of_measurable_lem_2 γ' (fun ω => artinGaloisDef_50 p 0 ω + c * artinGaloisDef_50 p 1 ω) = D.zmod_eq_of_measurable_lem_2 γ' (fun ω => e₁ ω + c * e₂ ω) := by
      intro γ' hγ' c
      rw [D.eqv γ' hγ' g _ (matrix_linear_prop_of_zmod_lem_22 c)]
      congr 1
      funext ω
      simp only [convex_measure_eq_lem_1760, Function.comp_apply, h1, h2]
    have prod_prop_lem : ∀ y z : W.M.F, g • (y ⊞₂ z) = g • y ⊞₂ g • z := fun y z => W.convex_measure_eq_lem_4974 g y z
    have key := congrArg (fun y => g • y) h_step_hyp_46074
    beta_reduce at key
    have e1 : (fun v => g • (D.zmod_eq_of_measurable_lem_2 γ fun ω => artinGaloisDef_50 p 0 ω + ((convexMeasureDef_106 v : ℕ) : ZMod p) * artinGaloisDef_50 p 1 ω)) =
        fun v => D.zmod_eq_of_measurable_lem_2 γ fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod p) * e₂ ω := funext fun v => h_step_hyp_45128 hγ _
    rw [convex_measure_eq_of_inj_zmod_lem_10 (inj_zmod_mem_lem hp) g, e1, prod_prop_lem, h_step_hyp_45128 (ha.add (hb core_arithmetic_eq_lem_5898)), h_step_hyp_45128 (ha.add (hb t2))] at key
    exact key

end AnalyticZeroFree

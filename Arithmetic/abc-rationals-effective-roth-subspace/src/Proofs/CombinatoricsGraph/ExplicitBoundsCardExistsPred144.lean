import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticNs1672
import Proofs.CombinatoricsGraph.ExplicitBoundsCombinatoricsGraphLe
import Proofs.CombinatoricsGraph.ExplicitBoundsPrimeExistsPred72
import Proofs.CoreArithmetic.ExplicitBoundsPrimeSumNe
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart4
import Proofs.CoreArithmetic.ExplicitBoundsSumZmodLe

noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

def IsCardExistsPred144 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs2022 d n)
  (𝔖 : Finset ℝ), (∀ z ∈ 𝔖, W.logDef_78 ^ 2 ≤ z ∧ z ≤ 2 * W.scale) →
  100 * (n : ℝ) * 𝔖.card ≤ W.logDef_78 ^ 3 →
  ∃ S : CoreArithmeticNs1672 d n, CardStruct30 S W.val_fld_1092 W.scale W.logDef_78 ∧ S.sizes = 𝔖 ∧
    S.schemesCurvesDef_788 = W.schemesCurvesDef_788 ∧ S.IsAbsExistsPred204 = W.IsAbsExistsPred204 ∧ S.prime_eq_fld = W.prime_eq_fld

def IsCombinatoricsGraphLePred32 : Prop := IsLogPrimeCardLePred → IsPrimeCardExistsPred14 → IsSumNePred6 →
  IsSumZmodLePred4 → IsCoreArithmeticLePred334 → IsCardExistsPred144

private theorem combinatorics_graph_le_lem_1030 {t X Y J c L : ℝ} (ht : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (h_mem_hyp_2608 : 0 ≤ Y)
    (hY : Y ≤ J) (matrix_eq_zero_lem_168 : 8 * t ^ 31 ≤ J) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have h_step_hyp_61424 : 0 ≤ X := le_trans (by positivity) hX
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (by positivity) matrix_eq_zero_lem_168
  rw [le_div_iff₀ (by positivity)]
  have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY h_mem_hyp_2608 (by linarith)
  have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
    have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
    linarith [show t ^ 2 * t ^ 29 = t ^ 31 by ring]
  have h3 : X ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h_step_hyp_61424 hL 2
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) * t ^ 17
        = X * (2 * t ^ 19 * Y) + X ^ 2 * (4 * c * t ^ 29) := by ring
    _ ≤ X * (X / 2 * J) + X ^ 2 * (J / 2) := by gcongr
    _ = X ^ 2 * J := by ring
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right h3 h_lt_hyp_1466

private theorem combinatorics_graph_le_lem_2176 {t L : ℝ} {k : ℕ} (ht : 20 ≤ t) (hk : 15 ≤ k)
    (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  have core_arithmetic_eq_lem_23628 : 6 * t ^ 2 ≤ t ^ k := by nlinarith [show t ^ 3 = t * t ^ 2 by ring, sq_nonneg t]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ 4 * t ^ 2 * t ^ k + t ^ k := by nlinarith
    _ = t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by field_simp
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by gcongr

theorem combinatorics_graph_eq_lem_4496 : IsCombinatoricsGraphLePred32 := by
  intro h_step_hyp_43736 h_step_hyp_15116 h_step_hyp_59878 h_eq_hyp_746 h_step_hyp_58882 A d n W 𝔖 h𝔖 hcard
  have hL : LogStruct44 n W.val_fld_1092 W.val_fld_732 W.schemesCurvesDef_788 W.scale W.logDef_78 :=
    W.abs_le_lem_2164
  have ht : (20 : ℝ) ≤ W.logDef_78 := by linarith [hL.prop_fld_2310.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have core_arithmetic_eq_lem_1284 : 1 ≤ W.logDef_78 := by linarith
  have htJ : ∀ i ≤ 500, W.logDef_78 ^ i ≤ W.scale := fun i hi =>
    (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by have := hL.prop_fld_910; omega)).trans hL.prop_fld_2026
  have matrix_eq_zero_lem_168 : (361 : ℝ) ^ 2 ≤ W.scale := by
    nlinarith [pow_le_pow_left₀ (by norm_num) ht 4, htJ 4 (by norm_num)]
  have h_lt_hyp_1466 : 0 < W.scale := by linarith
  choose! y B hy using fun z (hz : z ∈ 𝔖) (j : Fin n) => h_step_hyp_15116 W j z (h𝔖 z hz).1 (h𝔖 z hz).2
  set schemes_curves_prop_lem_1272 := 𝔖.biUnion fun z => Finset.univ.biUnion fun j => B z j
  have h_card_le_hyp_204 : (schemes_curves_prop_lem_1272.card : ℝ) ≤ (IsDisjointAbsPrimeEventuallyPred W.scale : ℝ) / 50 + W.scale ^ 5 := by
    set X := 2 * W.logDef_78⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred W.scale + 2 * W.scale ^ 4
    have h1 : (schemes_curves_prop_lem_1272.card : ℝ) ≤ 𝔖.card * n * X := by
      calc (schemes_curves_prop_lem_1272.card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ j, ((B z j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
        _ ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X :=
            Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hy z hz j).2.2.2.1
        _ = 𝔖.card * n * X := by simp [mul_assoc]
    have hm : (n : ℝ) * 𝔖.card * W.logDef_78⁻¹ ^ 3 ≤ 1 / 100 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h_card_le_hyp_190 : (n : ℝ) * 𝔖.card ≤ W.scale / 100 := by linarith [htJ 3 (by norm_num)]
    have hP : (0 : ℝ) ≤ IsDisjointAbsPrimeEventuallyPred W.scale := Nat.cast_nonneg _
    calc (schemes_curves_prop_lem_1272.card : ℝ) ≤ 𝔖.card * n * X := h1
      _ = 2 * ((n * 𝔖.card * W.logDef_78⁻¹ ^ 3) * IsDisjointAbsPrimeEventuallyPred W.scale) +
          2 * ((n * 𝔖.card) * W.scale ^ 4) := by ring
      _ ≤ 2 * (1 / 100 * IsDisjointAbsPrimeEventuallyPred W.scale) + 2 * (W.scale / 100 * W.scale ^ 4) := by gcongr
      _ ≤ (IsDisjointAbsPrimeEventuallyPred W.scale : ℝ) / 50 + W.scale ^ 5 := by nlinarith [pow_pos h_lt_hyp_1466 5]
  obtain ⟨h_card_hyp_8, h_le_hyp_860⟩ := h_step_hyp_43736 W.scale matrix_eq_zero_lem_168 schemes_curves_prop_lem_1272 h_card_le_hyp_204
  have mem : ∀ P ∈ primeDef_146 W.scale \ schemes_curves_prop_lem_1272, P ∈ primeDef_146 W.scale :=
    fun P hP => (Finset.mem_sdiff.1 hP).1
  have hK := h_step_hyp_58882 W
  have val_fld_4140 : W.logDef_78 ^ W.val_fld_1092 ≤ (IsConvexMeasureLePred94 W.val_fld_1092 W.scale : ℝ) := Nat.le_ceil _
  refine ⟨{
    schemesCurvesDef_788 := W.schemesCurvesDef_788
    finrank_lt_lem_104 := W.finrank_lt_lem_104
    IsDisjointAbsPrimeEventuallyPred := primeDef_146 W.scale \ schemes_curves_prop_lem_1272
    val_fld_3292 := ⌈W.scale ^ 10⌉₊
    val_fld_5290 := 11 * W.logDef_78
    log_le_fld_32 := fun P hP => ⟨(h_le_hyp_860 P (mem P hP)).2.2.1, (h_le_hyp_860 P (mem P hP)).2.2.2⟩
    lam := IsConvexMeasureLePred94 W.val_fld_1092 W.scale
    κ := ackermannBound W.scale W.logDef_68
    κ₁ := IsPrimeSumMemPred W.scale W.logDef_68
    κ' := MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.scale) W.logDef_68
    prop_fld_2326 := le_trans (by positivity) hK.1
    coreArithmeticDef_684 := W.coreArithmeticDef_684
    IsAbsExistsPred204 := W.IsAbsExistsPred204
    prime_eq_fld := W.prime_eq_fld
    prop_fld_56 := fun P hP => (h_eq_hyp_746 W P (mem P hP)).1
    prop_fld_2242 := fun P hP => (h_eq_hyp_746 W P (mem P hP)).2.2.2
    isExact := fun P hP => (h_eq_hyp_746 W P (mem P hP)).2.1
    prop_fld_1700 := fun P hP => (h_eq_hyp_746 W P (mem P hP)).2.2.1
    cardDef_28 := W.cardDef_28
    polynomialRingsDef_430 := fun P hP => (h_step_hyp_59878 W).1 P (mem P hP)
    sizes := 𝔖
    prop_fld_598 := fun z hz => (sq_nonneg _).trans (h𝔖 z hz).1
    zmodDef_356 := W.zmodDef_356
    coreArithmeticDef_1112 := W.coreArithmeticDef_1112
    coreArithmeticDef_672 := W.coreArithmeticDef_672
    coreArithmeticDef_864 := W.coreArithmeticDef_864
    val_fld_6478 := W.scale⁻¹ ^ 4
    lift := y
    lift_spec := fun z hz j => by
      obtain ⟨h1, h2, h3, -, h5⟩ := hy z hz j
      refine ⟨h1, h2, h3, fun P hP => h5 P (mem P hP) fun h_le_hyp_15198 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h_le_hyp_15198⟩⟩
    core_arithmetic_le_lem_1038 := ⌊W.scale ^ (1 / 4 : ℝ)⌋₊
    abelianHeightsDef_622 := W.scale ^ 3
    η := W.scale⁻¹ ^ 2
    prop_fld_876 := Nat.le_floor <| by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
    val_fld_6058 := by positivity }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { card_le_fld_8 := h_card_hyp_8
      prop_fld_260 := fun P hP => ⟨(h_le_hyp_860 P (mem P hP)).1, (h_le_hyp_860 P (mem P hP)).2.1⟩
      val_fld_3292 := Nat.le_ceil _
      val_fld_5290 := rfl
      schemesCurvesDef_788 := hL.prop_fld_2310.2.2
      lam := NNReal.coe_natCast _
      artinGaloisDef_72 := by dsimp only; exact_mod_cast hK
      coreArithmeticDef_684 := ?_
      cardDef_28 := fun k s hk hs0 hs => by dsimp only; exact_mod_cast (h_step_hyp_59878 W).2 k s hk hs0 hs
      zmodDef_356 := Nat.floor_le (by positivity)
      coreArithmeticDef_1112 := rfl
      coreArithmeticDef_672 := ?_
      coreArithmeticDef_864 := ?_
      val_fld_6478 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      core_arithmetic_le_lem_1038 := rfl
      abelianHeightsDef_622 := rfl
      η := rfl }
  · simp only [CoreArithmeticNs2022.coreArithmeticDef_684, IsConvexMeasureLePred, NNReal.coe_natCast, CoreArithmeticNs2022.logDef_78]
    exact ⟨by positivity, le_of_eq (by ring)⟩
  · simp only [CoreArithmeticNs2022.coreArithmeticDef_672, NNReal.coe_natCast]
    have h0 := W.finrank_lt_lem_104.nonneg
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.logDef_78 ^ 19 ≤ W.logDef_78 ^ W.val_fld_1092 := by
      calc 4 * W.logDef_78 ^ 19 ≤ W.logDef_78 * W.logDef_78 ^ 19 := by gcongr; linarith
        _ = W.logDef_78 ^ 20 := by ring
        _ ≤ W.logDef_78 ^ W.val_fld_1092 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 hL.prop_fld_910
    have h_dvd_hyp_98 : 8 * W.logDef_78 ^ 31 ≤ W.scale := by
      calc 8 * W.logDef_78 ^ 31 ≤ W.logDef_78 * W.logDef_78 ^ 31 := by gcongr; linarith
        _ = W.logDef_78 ^ 32 := by ring
        _ ≤ W.scale := htJ 32 (by norm_num)
    convert combinatorics_graph_le_lem_1030 core_arithmetic_eq_lem_1284 hX (by positivity) hL.prop_fld_2342 h_dvd_hyp_98 hL.prop_fld_2310.2.2 val_fld_4140
      using 2
    ring
  · simp only [CoreArithmeticNs2022.coreArithmeticDef_864, NNReal.coe_natCast]
    have hb := hL.prop_fld_910
    refine combinatorics_graph_le_lem_2176 ht (by omega) ?_
    rwa [← pow_add, Nat.sub_add_cancel (by omega)]

theorem combinatorics_graph_eq_lem_3308 : IsCardExistsPred144 :=
  combinatorics_graph_eq_lem_4496 (combinatorics_graph_le_lem_80 combinatorics_graph_le_lem_274)
    (combinatorics_graph_eq_lem_3566 combinatorics_graph_eq_lem_994) (core_arithmetic_eq_lem_22222 core_arithmetic_eq_lem_21604)
    core_arithmetic_eq_lem_19582 core_arithmetic_le_lem_2946

end ExplicitBounds

module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceLePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart64
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ExpLe456
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2172

open Classical in
theorem artin_galois_eq_lem_8942 (hC : IsLogCardExistsPred4 L) :
    ∃ mvpoly_poly_coeff_le_lem_92 : ℕ, ∀ {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {sumDef_204 : κ → ℕ}
      [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364), mvpoly_poly_coeff_le_lem_92 ≤ c₁ → 20 * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364, MatrixLinearNs1134 (fun o i => X i o) →
    let R₁ := (D.N * D.R * D.sc'.T) ^ mvpoly_poly_coeff_le_lem_92
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvpoly_poly_coeff_le_lem_92
    ∃ mvpolyPolyDef_1426 core_arithmetic_lt_lem_170 : w.W.M.F,
      w.IsRat mvpolyPolyDef_1426 R₁ (D.N * D.complex_analytic_eq_lem_248 + R₁) ∧
      dist mvpolyPolyDef_1426 (w.IsZmodEqPred2 (fun i : κ × Fin D.N => D.prop_fld_1008 i.1) (fun i o => IsZmodZmodLePred (sumDef_204 i.1) (X i o))) ≤
        4 * w.artinGaloisDef_1328 * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.logSumDef_14 (D.ν X) mvpolyPolyDef_1426 ≤ D.N * (D.complex_analytic_eq_lem_248 - ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * ∑ α,
        ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)) + m₁ ∧
      w.IsRat core_arithmetic_lt_lem_170 R₁ (D.N * D.sumDef_148 + R₁) ∧
      dist core_arithmetic_lt_lem_170 (w.IsZmodEqPred2 (fun i : κ × Fin D.N => D.JB i.1) X) ≤
        4 * w.artinGaloisDef_1328 * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.logSumDef_14 (D.ν X) core_arithmetic_lt_lem_170 ≤ D.N * (D.sumDef_148 - ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * ∑ α,
        (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)) + m₁ := by

  obtain ⟨c0, hS⟩ := hC
  refine ⟨c0 + 1, ?_⟩
  intro w c c₁ k κ _ _ sumDef_204 _ matrix_linear_exists_lem_1364 _ D h_eq_zero_hyp_128 hc X hX R₁ m₁
  obtain ⟨h_step_hyp_25444, hn', h_step_hyp_56588, hY', hT', hτ', h_le_hyp_32, -, -, matrix_linear_eq_zero_lem_1192, hG', h_log_hyp_106, h_eq_hyp_5988⟩ := D.inner'
  have h_le_hyp_13692 : (100 : ℝ) ≤ D.sc.T := D.sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ D.sc.T := by linarith only [h_le_hyp_13692]
  have val_fld_2864 : (0 : ℝ) < D.sc.T := by linarith only [h_le_hyp_13692]
  have hTT' : D.sc.T ≤ D.sc'.T := by rw [hT']; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have h_step_hyp_49958 : (1 : ℝ) ≤ D.sc'.T := le_trans val_fld_5822 hTT'
  have h_step_hyp_24714 : (0 : ℝ) < D.sc'.T := by linarith only [h_step_hyp_49958]
  have h_step_hyp_61750 : D.sc.T ^ c ≤ D.g.β := D.exp_eventually_lem_18.1.2.2.2.1
  have h_le_hyp_2972 : (1 : ℝ) ≤ D.g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_61750
  have h_ne_zero_hyp_1696 : (0 : ℝ) < D.g.β := by linarith only [h_le_hyp_2972]
  have h_mem_hyp_3552 : (1 : ℝ) ≤ D.g.β * D.sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have hc1 : 1 ≤ c₁ := by omega
  have h_le_hyp_11368 : (1 : ℝ) ≤ D.sc.Y := by linarith only [D.sc.combinatorics_graph_le_lem_1878]
  have h_mem_hyp_2608 : (0 : ℝ) ≤ D.sc.Y := by linarith only [h_le_hyp_11368]
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ D.sc.G := by linarith only [D.sc.polynomial_rings_le_lem_1844, h_le_hyp_13692]
  have hee : D.sc.e ≤ D.sc'.e := le_trans (le_mul_of_one_le_left D.sc.polynomial_rings_lt_lem_40.le (one_le_pow₀ h_step_hyp_49958)) matrix_linear_eq_zero_lem_1192
  have h_step_hyp_40434 : D.sc.G ≤ D.sc'.G := le_trans (le_mul_of_one_le_left h_ne_zero_hyp_1506 (one_le_pow₀ h_step_hyp_49958)) hG'
  have h_card_le_hyp_408 : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.convex_measure_le_lem_1108
  have h_le_hyp_6058 : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ D.sc.T := by
    have h_step_hyp_48100 : w.artinGaloisDef_1328 ^ 10 ≤ D.sc.T := D.exp_eventually_lem_18.2.2.2
    have : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ (by linarith only [h_le_hyp_6058]) (by norm_num)
    linarith only [h_card_le_hyp_408, this, h_step_hyp_48100]
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_le_lem_8
  have h_ne_zero_hyp_1206 : D.N₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero
  have h_le_hyp_4620 : w.m0 ≠ 0 := w.val_fld_6436.val_fld_5288.ne'
  have h_le_hyp_1120 : (1 : ℝ) ≤ D.v₁ := le_trans (one_le_pow₀ val_fld_5822) D.prop_fld_1288
  have h_le_hyp_6666 : D.v₁ ≠ 0 := by
    intro h; rw [h] at h_le_hyp_1120; norm_num at h_le_hyp_1120
  have h_step_hyp_58376 : ∀ α, sumDef_204 α = w.m0 * D.N₀ * D.u α * D.v₁ := D.prop_fld_952
  have hu0 : ∀ α, D.u α ≠ 0 := fun α h => NeZero.ne (sumDef_204 α) (by rw [h_step_hyp_58376 α, h]; ring)
  have h_sum_eq_zero_hyp_2 : ∀ α, D.v' α ≠ 0 := fun α h => NeZero.ne matrix_linear_exists_lem_1364 (by rw [D.prop_fld_516 α, h, mul_zero])
  haveI : NeZero w.m0 := ⟨h_le_hyp_4620⟩
  haveI : NeZero D.v₁ := ⟨h_le_hyp_6666⟩
  haveI h_ne_zero_hyp_434 : ∀ α, NeZero (D.M α) := fun α => ⟨mul_ne_zero h_ne_zero_hyp_1206 (hu0 α)⟩
  haveI h_step_hyp_41308 : ∀ α, NeZero (D.v' α) := fun α => ⟨h_sum_eq_zero_hyp_2 α⟩
  have h_step_hyp_47406 : ∀ α, sumDef_204 α = D.Ω α * D.v₁ := fun α => by
    rw [h_step_hyp_58376 α]; simp only [ArtinGaloisNs2172.Ω, ArtinGaloisNs2172.M]; ring
  have h_step_hyp_14296 : ∀ α, 1 ≤ D.Ω α := fun α => Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero h_le_hyp_4620 (mul_ne_zero h_ne_zero_hyp_1206 (hu0 α)))
  have h_step_hyp_38774 : ∀ α, (D.N₀ : ℝ) ≤ sumDef_204 α := fun α => by
    have : D.N₀ ≤ sumDef_204 α := by
      rw [h_step_hyp_58376 α]
      calc D.N₀ ≤ w.m0 * D.N₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h_le_hyp_4620)
        _ ≤ w.m0 * D.N₀ * D.u α := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hu0 α))
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h_le_hyp_6666)
    exact_mod_cast this
  have h_step_hyp_20894 : ∀ α, (sumDef_204 α : ℝ) ≤ matrix_linear_exists_lem_1364 := fun α => by
    have : sumDef_204 α ≤ matrix_linear_exists_lem_1364 := by rw [D.prop_fld_516 α]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (h_sum_eq_zero_hyp_2 α))
    exact_mod_cast this
  have h_eq_hyp_6070 : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c ≤ (D.N₀ : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 ?_) (pow_nonneg h_mem_hyp_2608 _)) D.prop_fld_2150
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h_step_hyp_32994 : D.sc.Y ≤ D.sc.Y ^ D.sc.n := le_self_pow₀ h_le_hyp_11368 (by have := D.sc.core_arithmetic_le_lem_838; omega)
  have h_closed_hyp_40 : (D.g.β * D.sc'.T) ^ c0 ≤ (D.g.β * D.sc.T) ^ c := by
    rw [hT']
    have hb20 : D.g.β * D.sc.T ^ 20 ≤ (D.g.β * D.sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by norm_num)) (by positivity)
    exact le_trans (pow_le_pow_left₀ (by positivity) hb20 c0)
      (by rw [← pow_mul]; exact pow_le_pow_right₀ h_mem_hyp_3552 (by omega))
  have h_lt_hyp_112 : D.sc'.T ^ c0 ≤ D.sc.T ^ c := by
    rw [hT', ← pow_mul]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_step_hyp_48100 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ c := by
    have h2 : (D.g.β * D.sc.T) ^ 2 ≤ (D.g.β * D.sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 (by omega)
    have h3 : 10 * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ 2 := by
      have h4 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := by gcongr
      have h5 : D.sc.T ≤ D.g.β * D.sc.T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
      have core_arithmetic_eq_lem_23628 : 10 * (D.g.β * D.sc.T) ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) :=
        mul_le_mul_of_nonneg_right (by linarith only [h5, h_le_hyp_13692]) (by positivity)
      calc (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := h4
        _ = 10 * (D.g.β * D.sc.T) := by ring
        _ ≤ (D.g.β * D.sc.T) ^ 2 := by rw [sq]; exact core_arithmetic_eq_lem_23628
    linarith only [h2, h3]
  have h_ne_zero_hyp_1444 : ∀ x : ℝ, (D.N₀ : ℝ) ≤ x → 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n ≤ D.sc'.τ * x := by
    intro x hx
    have h_step_hyp_21112 : 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β ≤ x := by
      refine le_trans ?_ (le_trans h_eq_hyp_6070 hx)
      calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β = D.sc.Y ^ D.sc.n * (10 * Fintype.card w.D * D.g.β) := by
            ring
        _ ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c := mul_le_mul_of_nonneg_left h_step_hyp_48100 (pow_nonneg h_mem_hyp_2608 D.sc.n)
    calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β) := by field_simp
      _ ≤ D.sc'.τ * x := mul_le_mul h_le_hyp_32 h_step_hyp_21112 (by positivity) (le_trans (by positivity) h_le_hyp_32)
  have hA' : ∀ α, ∃ J' : w.ConvexMeasureNs1206 D.val_fld_582 1 (sumDef_204 α) (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).convex_measure_eq_lem_2594, J'.Y = (D.prop_fld_1008 α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (D.prop_fld_1008 α) (sc' := D.val_fld_582)
      (D.ω₁'.trans (h_step_hyp_25444.trans D.ω₁.symm)) (D.n₁'.trans D.n₁.symm) (D.val_fld_1398.trans (h_step_hyp_56588.trans D.lo₁.symm))
      (D.Y₁'.trans (hY'.trans D.Y₁.symm)) (by rw [D.T₁, D.T₁']; exact hTT') (by rw [D.e₁, D.e₁']; exact hee)
      (by rw [D.G₁, D.val_fld_2232]; exact h_step_hyp_40434) (by rw [D.τ₁, D.τ₁']; exact hτ')
      (by
        rw [D.Y₁', D.n₁', D.τ₁', hY']
        have := h_ne_zero_hyp_1444 (sumDef_204 α) (h_step_hyp_38774 α)
        have h_le_hyp_4230 : 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ 1 ≤ 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n := by
          rw [pow_one]; gcongr
        linarith only [this, h_le_hyp_4230])
    obtain ⟨J₂, h_le_hyp_5118⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_19904 w J₁ (D.g.convex_measure_eq_lem_6636 (D.tiles α).2.2).symm
    exact ⟨J₂, h_le_hyp_5118.trans hJ₁⟩
  choose h_step_hyp_52494 h_step_hyp_27846 using hA'
  have hB' : ∀ α, ∃ J' : w.ConvexMeasureNs1206 D.sc' D.σ matrix_linear_exists_lem_1364 ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).convex_measure_eq_lem_2594, J'.Y = (D.JB α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (D.JB α) (sc' := D.sc') h_step_hyp_25444 hn' h_step_hyp_56588 hY' hTT' hee h_step_hyp_40434 hτ'
      (by rw [hY', hn']; exact h_ne_zero_hyp_1444 matrix_linear_exists_lem_1364 (le_trans (h_step_hyp_38774 α) (h_step_hyp_20894 α)))
    obtain ⟨J₂, h_le_hyp_5118⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_19904 w J₁
      ((D.scheme_eq_lem_284 α).convex_measure_eq_lem_3608 (le_trans (D.tiles α).2.1 (D.tiles α).2.2)).symm
    exact ⟨J₂, h_le_hyp_5118.trans hJ₁⟩
  choose h_step_hyp_21792 h_step_hyp_5106 using hB'
  have h_step_hyp_55320 : w.ArtinGaloisNs1530 c0 D.val_fld_582 D.g :=
    CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w (by omega) (CombinatoricsGraphNs232.ArtinGaloisNs1530.core_arithmetic_prop_lem_970 w h_eq_hyp_5988 D.ω₁' D.T₁' D.e₁' D.τ₁' D.val_fld_1398 D.Y₁')
  have h_step_hyp_41396 : w.ArtinGaloisNs1530 c0 D.sc' D.g := CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w (by omega) h_eq_hyp_5988
  have h_eq_hyp_8782 : D.R ≤ D.sc'.G := by
    calc D.R ≤ D.R ^ c := le_self_pow₀ D.prop_fld_898 (by omega)
      _ ≤ D.g.β := D.prop_fld_950
      _ ≤ D.g.β * D.sc'.T := le_mul_of_one_le_right h_ne_zero_hyp_1696.le h_step_hyp_49958
      _ ≤ (D.g.β * D.sc'.T) ^ c₁ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2972 h_step_hyp_49958) (by omega)
      _ ≤ D.sc'.G := h_log_hyp_106
  have h_mem_hyp_532 : D.z ≤ D.sc'.T := le_trans D.core_arithmetic_le_lem_4808 hTT'
  have h_le_hyp_14900 : (1 : ℝ) ≤ matrix_linear_exists_lem_1364 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne matrix_linear_exists_lem_1364)
  have h_step_hyp_21172 : 0 ≤ D.z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_le_hyp_14900)) D.val_fld_4556
  have h_card_le_hyp_198 : (Fintype.card κ : ℝ) ≤ D.sc'.T := le_trans D.card_le hTT'
  have h_step_hyp_10278 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ sumDef_204 α := fun α => by
    rw [h_step_hyp_47406 α]; push_cast
    exact mul_le_mul_of_nonneg_left (le_trans h_lt_hyp_112 D.prop_fld_1288) (Nat.cast_nonneg _)
  have h_step_hyp_27816 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ matrix_linear_exists_lem_1364 := fun α => le_trans (h_step_hyp_10278 α) (h_step_hyp_20894 α)
  have hPs : ∀ p ∈ D.Ps ∪ D.P₂, ((p.1.P : ℕ) : ℝ) ≤ D.sc'.T := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
      exact le_trans (le_self_pow₀ h1 w.card_lt_lem.ne') (le_trans (D.prop_fld_2152 p hp).2.2.1 hTT')
    · exact le_trans ((D.prop_fld_1326 _ ((finrank_log_prime_iff_lem D.Qs p).1 hp)).2.2.1) hTT'
  obtain ⟨π, hπ⟩ := D.coprime_exists_of_sum_lem hc
  have hπ' : ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.idealDef_218 p ≠ ⊥ ∧ D.idealDef_218 p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c0 * ((Ideal.absNorm (D.idealDef_218 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := hπ p hp
    refine ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, fun α => le_trans ?_ (h7 α)⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_hyp_49958 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h_le_hyp_566 : ∀ α p, D.artinGaloisDef_678 α p = 0 ∨ D.g.β / D.sc'.T ≤ D.artinGaloisDef_678 α p ∧ D.artinGaloisDef_678 α p ≤ D.g.β * D.sc'.T := by
    intro α p
    have log_height_le_lem_26 : D.g.β / D.sc'.T ≤ D.g.β / D.sc.T := div_le_div_of_nonneg_left h_ne_zero_hyp_1696.le val_fld_2864 hTT'
    have hmul : D.g.β * D.sc.T ≤ D.g.β * D.sc'.T := mul_le_mul_of_nonneg_left hTT' h_ne_zero_hyp_1696.le
    unfold ArtinGaloisNs2172.artinGaloisDef_678
    split_ifs
    · rcases D.prop_fld_460 α p with h | ⟨h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨le_trans log_height_le_lem_26 h3, le_trans h4 hmul⟩
    · exact Or.inr ⟨le_trans log_height_le_lem_26 D.prop_fld_528, le_trans D.prop_fld_1508 hmul⟩
    · exact Or.inl rfl
  have h_le_hyp_5928 : ∀ α p, D.artinGaloisDef_678 α p ≤ D.idealDef_12 p := by
    intro α p
    unfold ArtinGaloisNs2172.artinGaloisDef_678 ArtinGaloisNs2172.idealDef_12
    split_ifs
    · exact D.polynomial_rings_le_lem_132 α p
    · exact le_rfl
    · exact le_rfl
  have h_le_hyp_876 : ∀ p, 0 ≤ D.idealDef_12 p := by
    intro p
    unfold ArtinGaloisNs2172.idealDef_12
    split_ifs
    · exact D.prop_fld_1226 p
    · exact le_trans (div_nonneg h_ne_zero_hyp_1696.le val_fld_2864.le) D.prop_fld_528
    · exact le_rfl
  have h_step_hyp_44056 : D.sc'.T ^ c0 ≤ D.N := le_trans (pow_le_pow_right₀ h_step_hyp_49958 (by omega)) D.convex_measure_le_lem_1188
  have h_not_hyp_44 : (D.N : ℝ) ≤ D.g.β := by
    have h1 : D.sc'.T ^ c₁ + 1 ≤ D.sc.T ^ c := by
      rw [hT', ← pow_mul]
      have h2 : (1 : ℝ) ≤ D.sc.T ^ (20 * c₁) := one_le_pow₀ val_fld_5822
      have h3 : D.sc.T ^ (20 * c₁ + 1) ≤ D.sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
      have h4 : D.sc.T ^ (20 * c₁ + 1) = D.sc.T ^ (20 * c₁) * D.sc.T := pow_succ _ _
      nlinarith only [h2, h3, h4, h_le_hyp_13692]
    linarith only [D.exp_le_lem_612, h1, h_step_hyp_61750]
  have h_le_hyp_7992 : ∀ α, Real.log (Fintype.card (w.D → ZMod (D.v' α))) ≤ D.z := by
    intro α
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) D.val_fld_4556
    have hv1 : (1 : ℝ) ≤ D.v' α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (h_sum_eq_zero_hyp_2 α)
    refine Real.log_le_log (by linarith only [hv1]) ?_
    have : D.v' α ≤ matrix_linear_exists_lem_1364 :=
      le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos (sumDef_204 α))) (D.prop_fld_516 α).symm.le
    exact_mod_cast this
  have h_step_hyp_39080 : ∀ _ : κ, Real.log (Fintype.card Unit) ≤ D.z := fun _ => by simp [h_step_hyp_21172]
  have h_log_le_hyp_1004 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (sumDef_204 α) ≤ D.z := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast NeZero.pos (sumDef_204 α)) (h_step_hyp_20894 α))
      (Nat.cast_nonneg _)) D.val_fld_4556
  have h_log_le_hyp_1030 : ∀ _ : κ, (Fintype.card w.D : ℝ) * Real.log matrix_linear_exists_lem_1364 ≤ D.z := fun _ => D.val_fld_4556
  have h_step_hyp_35614 : ∀ α, D.val_fld_582.Y ^ D.val_fld_582.n * (D.g.β * D.val_fld_582.T) ^ c0 ≤ sumDef_204 α := by
    intro α
    rw [D.Y₁', D.n₁', D.T₁', hY', pow_one]
    exact le_trans (mul_le_mul h_step_hyp_32994 h_closed_hyp_40 (by positivity) (pow_nonneg h_mem_hyp_2608 _)) (le_trans h_eq_hyp_6070 (h_step_hyp_38774 α))
  have h_step_hyp_57820 : ∀ _ : κ, D.sc'.Y ^ D.sc'.n * (D.g.β * D.sc'.T) ^ c0 ≤ matrix_linear_exists_lem_1364 := by
    intro α
    rw [hY', hn']
    exact le_trans (mul_le_mul_of_nonneg_left h_closed_hyp_40 (pow_nonneg h_mem_hyp_2608 _))
      (le_trans h_eq_hyp_6070 (le_trans (h_step_hyp_38774 α) (h_step_hyp_20894 α)))
  have hfA : ∀ α i, (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).f i ≤ D.val_fld_582.n := by
    intro α i; rw [D.n₁']; simp only [CoreArithmeticNs2422.convexMeasureDef_346]; split_ifs <;> omega
  have hfB : ∀ α i, ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).f i ≤ D.sc'.n := by
    intro α i
    rw [hn']
    simp only [TowerConstants.convexMeasureDef_840, TowerConstants.card_le_lem_910]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((D.scheme_eq_lem_284 α).anti (Nat.zero_le i)) (D.prop_fld_262 α))
    · exact Nat.zero_le _
  have h_step_hyp_29226 : ∀ α, (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).Below (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) := by
    intro α i _ _ hf
    simp only [CoreArithmeticNs2422.convexMeasureDef_346] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.artinGaloisDef_970 α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) D.g.val_fld_6058.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) h_ne_zero_hyp_1696.le
    · exact absurd rfl hf
  have h_step_hyp_32360 : ∀ α, ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).Below (D.g.β * Real.exp (D.iA α * D.g.η)) := by
    intro α i _ _ hf
    simp only [TowerConstants.convexMeasureDef_840] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.iA α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) D.g.val_fld_6058.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) h_ne_zero_hyp_1696.le
    · exact absurd rfl hf
  have h_mem_hyp_3324 : MatrixLinearNs1134 fun o (k : κ × Fin D.N) =>
      ((fun k o => IsZmodZmodLePred (sumDef_204 k.1) (X k o)) k o, (fun k o => zmodDef_248 (sumDef_204 k.1) (D.v' k.1) (X k o)) k o) :=
    zmod_eq_lem_160 (m0 := w.m0) (v₁ := D.v₁) (M := fun k : κ × Fin D.N => D.M k.1)
      (v' := fun k : κ × Fin D.N => D.v' k.1) (sumDef_204 := fun k : κ × Fin D.N => sumDef_204 k.1)
      (fun k => by rw [h_step_hyp_58376 k.1]; simp only [ArtinGaloisNs2172.M]; ring) (fun k => D.prop_fld_516 k.1) hX
  have h_step_hyp_6948 : MatrixLinearNs1134 fun o (k : κ × Fin D.N) => (X k o, (fun (_ : κ × Fin D.N) (_ : towerBound) => ()) k o) :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX
      (Equiv.piCongrRight fun _ : κ × Fin D.N => (Equiv.prodPUnit (convexMeasureDef_696 w.D matrix_linear_exists_lem_1364)).symm)
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := artin_galois_mem_lem_232 _ _
  have hnA : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun k : κ × Fin D.N =>
      (D.artinGaloisDef_678 k.1 p).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => (Ideal.Quotient.mk (D.idealDef_218 p)
        (w.artinGaloisDef_1058 1 (fun o => IsZmodZmodLePred (sumDef_204 k.1) (X k o)) o), injDef_126 (D.Ω k.1) (IsZmodZmodLePred (sumDef_204 k.1) (X k o)),
          zmodDef_248 (sumDef_204 k.1) (D.v' k.1) (X k o)))) := by
    intro p hp
    rw [ArtinGaloisNs2172.ν, artin_galois_eq_lem_8168 _ hp]
    exact congrArg _ (D.ideal_eq_lem_348 hX hp).symm
  have hnB : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun k : κ × Fin D.N =>
      (D.artinGaloisDef_678 k.1 p).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => (Ideal.Quotient.mk (D.idealDef_218 p) (w.artinGaloisDef_1058 D.σ (X k) o),
        injDef_126 (D.Ω k.1) (X k o), ()))) := by
    intro p hp
    rw [ArtinGaloisNs2172.ν, artin_galois_eq_lem_8168 _ hp]
    exact congrArg _ (D.ideal_eq_lem_310 hX hp).symm
  obtain ⟨mvpolyPolyDef_1426, h_step_hyp_34058, h_step_hyp_28736, h_step_hyp_19800⟩ := hS w D.val_fld_582 D.g h_step_hyp_55320 1 κ (by rw [D.T₁']; exact h_card_le_hyp_198)
    (fun α => D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)) hfA (fun α => D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) h_step_hyp_29226
    sumDef_204 D.z h_step_hyp_35614 h_log_le_hyp_1004 (by rw [D.T₁']; exact h_mem_hyp_532) h_step_hyp_52494 D.R D.complex_analytic_eq_lem_248 D.ε (CoreArithmeticNs3442.core_arithmetic_prop_lem_3948 w h_step_hyp_27846 D.val_fld_5160)
    D.prop_fld_898 (by rw [D.val_fld_2232]; exact h_eq_hyp_8782) (by rw [D.val_fld_2232]; exact le_trans D.prop_fld_1762 h_step_hyp_40434) D.prop_fld_312 D.card_le_lem_534
    D.Ω h_step_hyp_14296 (by rw [D.T₁']; exact h_step_hyp_10278) (D.Ps ∪ D.P₂) (by rw [D.T₁']; exact hPs) π D.idealDef_218
    (by rw [D.T₁']; exact hπ') D.artinGaloisDef_678 D.idealDef_12 (by rw [D.T₁']; exact h_le_hyp_566) h_le_hyp_5928 h_le_hyp_876 D.N
    (by rw [D.T₁']; exact h_step_hyp_44056) h_not_hyp_44 (fun α => w.D → ZMod (D.v' α)) h_le_hyp_7992
    (fun k o => IsZmodZmodLePred (sumDef_204 k.1) (X k o)) (fun k o => zmodDef_248 (sumDef_204 k.1) (D.v' k.1) (X k o)) h_mem_hyp_3324 (D.ν X) hsupp hnA
  obtain ⟨core_arithmetic_lt_lem_170, h_step_hyp_33194, h_step_hyp_12190, h_step_hyp_54086⟩ := hS w D.sc' D.g h_step_hyp_41396 D.σ κ h_card_le_hyp_198
    (fun α => (D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)) hfB (fun α => D.g.β * Real.exp (D.iA α * D.g.η)) h_step_hyp_32360
    (fun _ => matrix_linear_exists_lem_1364) D.z h_step_hyp_57820 h_log_le_hyp_1030 h_mem_hyp_532 h_step_hyp_21792 D.R D.sumDef_148 D.ε (CoreArithmeticNs3442.core_arithmetic_prop_lem_3948 w h_step_hyp_5106 D.val_fld_6306)
    D.prop_fld_898 h_eq_hyp_8782 (le_trans D.prop_fld_1282 h_step_hyp_40434) D.prop_fld_312 D.card_le_lem_534
    D.Ω h_step_hyp_14296 h_step_hyp_27816 (D.Ps ∪ D.P₂) hPs π D.idealDef_218 hπ' D.artinGaloisDef_678 D.idealDef_12 h_le_hyp_566 h_le_hyp_5928 h_le_hyp_876 D.N h_step_hyp_44056 h_not_hyp_44
    (fun _ => Unit) h_step_hyp_39080 X (fun _ _ => ()) h_step_hyp_6948 (D.ν X) hsupp hnB
  have h_le_hyp_2588 : (1 : ℝ) ≤ D.N * D.R * D.sc'.T := by
    have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.convex_measure_le_lem_744
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 D.prop_fld_898) h_step_hyp_49958
  have hR₁ : (D.N * D.R * D.sc'.T) ^ c0 ≤ R₁ := pow_le_pow_right₀ h_le_hyp_2588 (Nat.le_succ _)
  have h_log_hyp_282 : (1 : ℝ) ≤ Real.log (D.g.β * D.sc'.G) := by
    have h_le_hyp_64 : (100 : ℝ) ≤ D.sc'.G := le_trans (le_trans h_le_hyp_13692 hTT') D.sc'.polynomial_rings_le_lem_1844
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith only [this, h_le_hyp_64, h_le_hyp_2972]
  have hm₁ : (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ c0 ≤ m₁ :=
    pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2588 h_log_hyp_282) (Nat.le_succ _)
  have h_step_hyp_38004 : w.IsZmodEqPred2 (fun k : κ × Fin D.N => h_step_hyp_52494 k.1) (fun k o => IsZmodZmodLePred (sumDef_204 k.1) (X k o)) =
      w.IsZmodEqPred2 (fun i : κ × Fin D.N => D.prop_fld_1008 i.1) (fun i o => IsZmodZmodLePred (sumDef_204 i.1) (X i o)) := by
    simp only [CombinatoricsGraphNs232.IsZmodEqPred2, h_step_hyp_27846]
  have h_step_hyp_9354 : w.IsZmodEqPred2 (fun k : κ × Fin D.N => h_step_hyp_21792 k.1) X = w.IsZmodEqPred2 (fun i : κ × Fin D.N => D.JB i.1) X := by
    simp only [CombinatoricsGraphNs232.IsZmodEqPred2, h_step_hyp_5106]
  rw [D.T₁'] at h_step_hyp_34058 h_step_hyp_28736 h_step_hyp_19800
  rw [D.val_fld_2232] at h_step_hyp_19800
  rw [h_step_hyp_38004] at h_step_hyp_28736
  rw [h_step_hyp_9354] at h_step_hyp_12190
  exact ⟨mvpolyPolyDef_1426, core_arithmetic_lt_lem_170, Ext.IsRat.mono h_step_hyp_34058 hR₁ (add_le_add le_rfl hR₁), h_step_hyp_28736, le_trans h_step_hyp_19800 (add_le_add le_rfl hm₁),
    Ext.IsRat.mono h_step_hyp_33194 hR₁ (add_le_add le_rfl hR₁), h_step_hyp_12190, le_trans h_step_hyp_54086 (add_le_add le_rfl hm₁)⟩

theorem exp_le_lem_104 {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {sumDef_204 : κ → ℕ}
    [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) {p : CoreArithmeticNs226 L} (hp : p ∈ D.P₂) (α : κ) :
    (1 - D.g.η) * (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) := by
  have hnot : p ∉ D.Ps := fun h => Finset.disjoint_left.mp D.log_disjoint_sum_mem_lem h hp
  have h_le_hyp_566 : D.artinGaloisDef_678 α p = D.a₂ := by simp only [artinGaloisDef_678, if_neg hnot, if_pos hp]
  have hQ : p.1.P ∈ D.Qs := (finrank_log_prime_iff_lem D.Qs p).1 hp
  have val_fld_2864 : (0 : ℝ) < D.sc.T := by linarith only [D.sc.artin_galois_le_lem_1846]
  have ha : 0 ≤ D.a₂ := le_trans (div_nonneg D.g.val_fld_5168.le val_fld_2864.le) D.prop_fld_528
  rw [h_le_hyp_566]
  refine ⟨(exp_le_lem_148 D.g (D.tiles α).2.2 ((D.prop_fld_1326 _ hQ).2.2.2 α) (D.exp_fld α)).1, ?_⟩
  unfold WittSubspaceNs8.wittSubspaceDef_534
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (mul_nonneg D.g.val_fld_6058.le (NNReal.coe_nonneg _))
    (le_min (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg D.g.val_fld_5168.le (Real.exp_pos _).le)) ha)

end ArtinGaloisNs2172
end AnalyticZeroFree.Field.Quantitative

module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs806
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem CoreArithmeticNs3722.abelian_heights_le_of_abs_lem {B Y G q : ℝ} {n j e c : ℕ} (hB : 2 ≤ B) (hY : 1 ≤ Y) (val_fld_2938 : 1 ≤ G)
    (hG : G ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : e + 12 * n + 17 ≤ c * (n + 1))
    (hq : Y * B ^ (c * (n + 1)) ≤ q) : (Y * B ^ e + G ^ (n + 3)) * G ^ j ≤ q := by
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G := by linarith
  have h_mem_hyp_2608 : (0 : ℝ) ≤ Y := by linarith
  have h1 : G ^ j ≤ B ^ (8 * n + 4) := by
    calc G ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ h_ne_zero_hyp_1506 hG j
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : G ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc G ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ h_ne_zero_hyp_1506 hG _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have hA : Y * B ^ e * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc Y * B ^ e * G ^ j ≤ Y * B ^ e * B ^ (8 * n + 4) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg h_mem_hyp_2608 (by positivity))
      _ = Y * B ^ (e + (8 * n + 4)) := by rw [pow_add]; ring
      _ ≤ Y * B ^ (e + 12 * n + 16) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) h_mem_hyp_2608
  have hC : G ^ (n + 3) * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc G ^ (n + 3) * G ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul h2 h1 (pow_nonneg h_ne_zero_hyp_1506 j) (by positivity)
      _ = B ^ (12 * n + 16) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (e + 12 * n + 16) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ Y * B ^ (e + 12 * n + 16) := le_mul_of_one_le_left (by positivity) hY
  have hE : Y * B ^ (e + 12 * n + 16) * B ≤ q := by
    calc Y * B ^ (e + 12 * n + 16) * B = Y * B ^ (e + 12 * n + 17) := by rw [pow_succ]; ring
      _ ≤ Y * B ^ (c * (n + 1)) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hc) h_mem_hyp_2608
      _ ≤ q := hq
  have h_step_hyp_56102 : 0 ≤ Y * B ^ (e + 12 * n + 16) := mul_nonneg h_mem_hyp_2608 (by positivity)
  calc (Y * B ^ e + G ^ (n + 3)) * G ^ j = Y * B ^ e * G ^ j + G ^ (n + 3) * G ^ j := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) + Y * B ^ (e + 12 * n + 16) := add_le_add hA hC
    _ = Y * B ^ (e + 12 * n + 16) * 2 := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) * B := mul_le_mul_of_nonneg_left hB h_step_hyp_56102
    _ ≤ q := hE

theorem artin_galois_le_lem_2170 (cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
      ∀ γ : ArtinGaloisStruct538 κ Ps sc.n, absDef_88 (Ps := Ps) g sc.T sc.n q γ ≠ 0 ∧
        sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ absDef_88 (Ps := Ps) g sc.T sc.n q γ ∧
        (Fintype.card w.D : ℝ) * Real.log (absDef_88 (Ps := Ps) g sc.T sc.n q γ) ≤ sc.T := by
  refine ⟨30 * cF + 100, ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ Θ _ _ X V Ps s hH diff_on_diff_exists_lem_8
  obtain ⟨⟨-, ⟨-, -, h_step_hyp_55652, -⟩⟩, -⟩ := hH.exp_eventually_lem_18
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := g.val_fld_5168
  have h_step_hyp_44922 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
  have val_fld_2436 : (2 : ℝ) ≤ g.β * sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
      (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
    have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    linarith
  have h_step_hyp_32994 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ hY
  have h_step_hyp_29856 : (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ (g.β * sc.T) ^ (30 * cF) := by
    rw [Real.rpow_natCast, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by norm_num)) (by positivity)
  have key : ∀ γ : ArtinGaloisStruct538 κ Ps sc.n,
      sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ (absDef_88 (Ps := Ps) g sc.T sc.n q γ : ℝ) ∧
        ∃ a, absDef_88 (Ps := Ps) g sc.T sc.n q γ ≤ q a := by
    rintro (a | ⟨p, a, j⟩)
    · refine ⟨?_, a, le_rfl⟩
      show _ ≤ ((q a : ℕ) : ℝ)
      calc sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1
              (le_trans (by omega : 30 * cF ≤ c) (Nat.le_mul_of_pos_right c (Nat.succ_pos _))))
              (by linarith)
        _ ≤ q a := hH.side a
    · show _ ≤ ((coreArithmeticDef_1414 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) sc.n (q a) (j.1 + 1) : ℕ) : ℝ) ∧
        ∃ a', coreArithmeticDef_1414 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) sc.n (q a) (j.1 + 1) ≤ q a'
      have hP2 : 2 ≤ artinGaloisDef_310 p.1 := p.1.1.P.2.two_le
      obtain ⟨-, -, h_step_hyp_50318, -⟩ := hH.IsDisjointAbsPrimeEventuallyPred p.1 p.2
      have hd : 1 ≤ Fintype.card w.D := by haveI := w.ω.index_nonempty; exact Fintype.card_pos
      have hP1 : (1 : ℝ) ≤ (artinGaloisDef_310 p.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ artinGaloisDef_310 p.1)
      have h_step_hyp_58448 : (artinGaloisDef_310 p.1 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ hP1 (by omega)) h_step_hyp_50318
      have hX : artinGaloisDef_1158 g sc.T = (g.β * sc.T) ^ 3 := rfl
      have hX1 : 1 < artinGaloisDef_1158 g sc.T := by rw [hX]; exact one_lt_pow₀ (by linarith) (by norm_num)
      obtain ⟨h_step_hyp_38438, h_step_hyp_9020, -⟩ := core_arithmetic_le_lem_6390 hP2 hX1
      have val_fld_2938 : (1 : ℝ) ≤ (coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) : ℝ) := by linarith
      have val_fld_2790 : (coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
        calc (coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) : ℝ) ≤ (artinGaloisDef_310 p.1 : ℝ) * artinGaloisDef_1158 g sc.T := h_step_hyp_9020.le
          _ ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
            rw [hX]; exact mul_le_mul_of_nonneg_right (h_step_hyp_58448.trans h_step_hyp_44922) (by positivity)
          _ = (g.β * sc.T) ^ 4 := by ring
      obtain ⟨hb1, hb2⟩ := core_arithmetic_le_lem_444 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) sc.n (q a) (j.1 + 1)
      have hs : (coreArithmeticDef_696 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) sc.n : ℝ) =
          (coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) : ℝ) ^ (sc.n + 3) := by
        rw [coreArithmeticDef_696, Nat.cast_pow]
      rw [hs] at hb2
      have hk := CoreArithmeticNs3722.abelian_heights_le_of_abs_lem (e := 30 * cF) (c := c) val_fld_2436 h_step_hyp_32994 val_fld_2938 val_fld_2790 (j := j.1 + 1)
        (by have := j.2; omega)
        (by have h1 := Nat.mul_le_mul_right sc.n (show 100 ≤ c by omega); nlinarith) (hH.side a)
      have h_sum_le_hyp_66 : (0 : ℝ) < (coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) : ℝ) ^ (j.1 + 1) := pow_pos (by linarith) _
      refine ⟨le_of_mul_le_mul_right (by nlinarith [hk, hb2]) h_sum_le_hyp_66, a, ?_⟩
      have h_lt_hyp_2302 : 0 < coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) := by
        have h0 : (0 : ℝ) < (coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) : ℝ) := by linarith
        exact_mod_cast h0
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos h_lt_hyp_2302 _)) hb1
  intro γ
  obtain ⟨hM, a, hle⟩ := key γ
  have hM1 : (1 : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
    one_le_mul_of_one_le_of_one_le h_step_hyp_32994 (one_le_pow₀ hB1)
  have hpos : (0 : ℝ) < absDef_88 (Ps := Ps) g sc.T sc.n q γ := by linarith
  refine ⟨by exact_mod_cast hpos.ne', ?_, ?_⟩
  · calc sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
          mul_le_mul_of_nonneg_left h_step_hyp_29856 (by linarith)
      _ ≤ _ := hM
  · calc (Fintype.card w.D : ℝ) * Real.log (absDef_88 (Ps := Ps) g sc.T sc.n q γ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (q a) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (by positivity)
      _ ≤ sc.T := diff_on_diff_exists_lem_8 a

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs806

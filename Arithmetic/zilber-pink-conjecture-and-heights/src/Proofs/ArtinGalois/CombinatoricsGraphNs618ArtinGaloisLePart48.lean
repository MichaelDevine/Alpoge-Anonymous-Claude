module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart97
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart10
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe1002
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1452
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

theorem artin_galois_le_lem_956 {T β : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 60 + 1) (hβ : T ^ 62 ≤ β) :
    k * (10 * (β * (T ^ 190)⁻¹ + 3) * T) ≤ β ^ 2 * T ^ 30 / (β * T ^ 2) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_ne_zero_hyp_1696 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have e : β ^ 2 * T ^ 30 / (β * T ^ 2) = β * T ^ 28 := by
    field_simp
  rw [e]
  set e₁ := β * (T ^ 190)⁻¹ with he₁
  have he0 : 0 ≤ e₁ := by positivity
  have h_ideal_eq_hyp_18 : e₁ * T ^ 61 ≤ β := by
    have h1 : e₁ * T ^ 190 = β := by rw [he₁]; field_simp
    calc e₁ * T ^ 61 ≤ e₁ * T ^ 190 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) he0
      _ = β := h1
  have h_le_hyp_4054 : (1 : ℝ) ≤ T ^ 60 := one_le_pow₀ val_fld_5822
  have core_arithmetic_eq_lem_1694 : (k : ℝ) ≤ 2 * T ^ 60 := by linarith
  have h_le_hyp_9790 : 60 * T ^ 61 ≤ β := by
    have : T ^ 62 = T * T ^ 61 := by ring
    have h_le_hyp_5506 : 0 ≤ T ^ 61 := by positivity
    nlinarith
  have h_eq_hyp_7938 : (100 : ℝ) ≤ T ^ 28 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 28 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have hA : 0 ≤ 10 * (e₁ + 3) * T := by positivity
  calc (k : ℝ) * (10 * (e₁ + 3) * T) ≤ (2 * T ^ 60) * (10 * (e₁ + 3) * T) :=
        mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1694 hA
    _ = 20 * (e₁ * T ^ 61) + 60 * T ^ 61 := by ring
    _ ≤ 20 * β + β := by linarith
    _ ≤ β * T ^ 28 := by nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

theorem log_le_lem_228 {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g) :
    sc.T ^ 62 ≤ g.β ∧ (100 : ℝ) ≤ sc.lo := by
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_mem_hyp_1064 : sc.T ^ c ≤ g.β := h_card_lt_hyp.1.2.2.2.1
  have hlo : (g.β * sc.T) ^ c ≤ sc.lo := h_card_lt_hyp.1.2.2.2.2.1
  have h_le_hyp_15352 : 62 ≤ c := by omega
  have h_le_hyp_9790 : sc.T ^ 62 ≤ g.β := (pow_le_pow_right₀ val_fld_5822 h_le_hyp_15352).trans h_mem_hyp_1064
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_le_hyp_9790
  have h_mem_hyp_3552 : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨h_le_hyp_9790, ?_⟩
  calc (100 : ℝ) ≤ g.β * sc.T := h_mem_hyp_3552
    _ ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    _ ≤ sc.lo := hlo

open Classical in
theorem artin_galois_le_lem_1048 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g)
    (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : ConvexMeasureNs2026.Data2 w.W.M k} {R B : ℝ}
    (hI : ArtinGaloisStruct308 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B MatrixLinearNs2022.j MatrixLinearNs2022.τ MatrixLinearNs2022.b k MatrixLinearNs2022.V cN D) :
    ∀ MatrixLinearNs2220 : WittSubspaceNs122, norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * sumDef_352 sc.n MatrixLinearNs2022.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, tensorLiouvilleDef_126 (D.z v) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) := by
  intro MatrixLinearNs2220 h_sum_hyp_130
  have h1 := artin_galois_le_lem_1894 hI MatrixLinearNs2220 h_sum_hyp_130
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) => h1 v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT := sc.artin_galois_le_lem_1846
  have hk' : (k : ℝ) ≤ sc.T ^ 60 + 1 := by
    rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have h_sum_hyp_8 := artin_galois_le_lem_956 hT hk' (log_le_lem_228 hc h_card_lt_hyp).1
  nlinarith

open Classical in
theorem abs_ne_zero_lem_30 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g)
    (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : ConvexMeasureNs2026.Data2 w.W.M k} {R B : ℝ}
    (hI : ArtinGaloisStruct308 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B MatrixLinearNs2022.j MatrixLinearNs2022.τ MatrixLinearNs2022.b k MatrixLinearNs2022.V cN D) :
    ∀ q : L × L, q ≠ 0 → |(D.matrixLinearDef_38.convex_measure_eq_lem_120 q).integrable_integral_eq_of_tendsto_lem| ≤ k * g.β / sc.T ^ 100 := by
  intro q hq
  have : Infinite L := CharZero.infinite L
  rw [ConvexMeasureNs2026.Data2.sum_eq_lem_2154 D hq]
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_hyp_1696 : 0 ≤ g.β := g.val_fld_5168.le
  have core_arithmetic_eq_lem_15176 : ∀ v, |(D.z v).integrable_integral_eq_of_tendsto_lem| ≤ g.β * (sc.T ^ 190)⁻¹ := by
    intro v
    have hε : (sc.T ^ 190)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))
    obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists _ (hI.val_fld_5684 v) hε
    obtain ⟨E, hE⟩ := hI.prop_fld_166 P hP
    have hd := hQ E hE
    have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hI.hω hP
    have hm := (w.artin_galois_eq_lem_10470 h_step_hyp_36616 (D.z v)).1
    have h7 : 7 ≤ (P : ℕ) := by
      have h1 := hI.prop_fld_2134 P hP
      have h2 := (log_le_lem_228 hc h_card_lt_hyp).2
      have h3 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have val_fld_2826 : MatrixLinearNs1134 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hE.1
    have hU := core_arithmetic_eq_of_prime_zmod_lem_6 (i := ((none : Option (σ₀ ⊕ σ₁)), MatrixLinearNs2022.τ)) (j := (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ))
      (by simp) val_fld_2826 ((cN v : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    have h_ncard_lt_hyp := CombinatoricsGraphNs232.convex_measure_eq_zero_of_zmod_lem_16 w.combinatoricsGraphDef_32 P h7 (fun α => hI.hb α) hU
    have hab := (FilteredRingGrading.abs_le_lem_2170 (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass) _ _).trans hd
    rw [hm] at hab
    refine le_of_eq_of_le ?_ hab
    have h0 : ∀ x : ℝ, x = 0 → |(D.z v).integrable_integral_eq_of_tendsto_lem| = |(D.z v).integrable_integral_eq_of_tendsto_lem - x| := by
      intro x hx
      rw [hx, sub_zero]
    exact h0 _ h_ncard_lt_hyp
  have hinv : g.β * (sc.T ^ 190)⁻¹ ≤ g.β / sc.T ^ 100 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))) h_ne_zero_hyp_1696
  calc |∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem| ≤ ∑ v, |(D.z v).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin k, g.β * (sc.T ^ 190)⁻¹ := Finset.sum_le_sum fun v _ => core_arithmetic_eq_lem_15176 v
    _ = k * (g.β * (sc.T ^ 190)⁻¹) := by simp
    _ ≤ k * (g.β / sc.T ^ 100) := by gcongr
    _ = k * g.β / sc.T ^ 100 := by ring

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1452

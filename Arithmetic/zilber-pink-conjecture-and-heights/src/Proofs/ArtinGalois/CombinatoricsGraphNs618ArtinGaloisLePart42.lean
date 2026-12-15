module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2306
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart78
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
public import Proofs.CoreArithmetic.CoreArithmeticNs2014CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs952CoreArithmeticSqrt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

theorem artin_galois_le_lem_1598 {β T X : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hX : 4 * T ≤ X) :
    β / X ≤ 3 * β / T / 4 := by
  have h_step_hyp_61424 : 0 < X := by linarith
  rw [div_div, div_le_div_iff₀ h_step_hyp_61424 (by positivity)]
  nlinarith

theorem artin_galois_le_lem_2552 {T : ℝ} (hT : 2 ≤ T) {m : ℕ} (hm : 3 ≤ m) : 4 * T ≤ T ^ m := by
  have h3 : T ^ 3 ≤ T ^ m := pow_le_pow_right₀ (by linarith) hm
  have h4 : 4 ≤ T * T := by nlinarith
  have : 4 * T ≤ T ^ 3 := by
    calc 4 * T ≤ (T * T) * T := by nlinarith
      _ = T ^ 3 := by ring
  linarith

theorem artin_galois_le_lem_3518 {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 4 ≤ k) : 2 * T ^ 2 ≤ T ^ k := by
  have h4 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  have h2 : 4 ≤ T ^ 2 := by nlinarith
  have e : T ^ 4 = T ^ 2 * T ^ 2 := by ring
  nlinarith

theorem artin_galois_le_lem_2572 {c mvpoly_poly_coeff_le_lem_92 k c₁ : ℕ} (hc : 1000 * (mvpoly_poly_coeff_le_lem_92 + 2) * (k + 2) * (c₁ + 2) ≤ c) : 200 * k ≤ c := by
  have h1 : 1 ≤ (mvpoly_poly_coeff_le_lem_92 + 2) * (c₁ + 2) := by nlinarith
  nlinarith

theorem log_prod_le_of_prime_lem {Qs : Finset Nat.Primes} {T : ℝ} (hT : 1 ≤ T)
    (hQ : ∀ Q ∈ Qs, ((Q : ℕ) : ℝ) ≤ T) : Real.log ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ T ^ 2 := by
  have hcard : (Qs.card : ℝ) ≤ T := by
    have h1 : Qs.card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
      apply Finset.card_le_card_of_injOn (fun Q : Nat.Primes => (Q : ℕ))
      · intro Q hQs
        simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc, Finset.mem_coe]
        exact ⟨Q.2.one_lt.le, Nat.le_floor (hQ Q hQs)⟩
      · intro a _ b _ h
        exact Subtype.ext h
    rw [Nat.card_Icc] at h1
    have h2 : (Qs.card : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast (by omega : Qs.card ≤ ⌊T⌋₊)
    exact h2.trans (Nat.floor_le (by linarith))
  rw [Nat.cast_prod, Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]
  calc ∑ Q ∈ Qs, Real.log ((Q : ℕ) : ℝ) ≤ ∑ _Q ∈ Qs, T := by
        refine Finset.sum_le_sum fun Q hQs => ?_
        have hpos : (0 : ℝ) < ((Q : ℕ) : ℝ) := by exact_mod_cast Q.2.pos
        linarith [Real.log_le_sub_one_of_pos hpos, hQ Q hQs]
    _ = Qs.card * T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T * T := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = T ^ 2 := by ring

namespace ArtinGaloisNs2172
variable (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364)

set_option maxHeartbeats 800000 in
open Classical in
theorem artin_galois_prop_of_sqrt_card_lem {mvpoly_poly_coeff_le_lem_92 : ℕ} (h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (mvpoly_poly_coeff_le_lem_92 + 2) * (k + 2) * (c₁ + 2) ≤ c)
    {absDef_436 B₁ B₂ δ κ' ρ E₀ : ℝ} (hδ : δ = (D.val_fld_3164.T ^ 20)⁻¹) (hκ' : κ' = (D.val_fld_3164.T ^ 20)⁻¹)
    (hρ : D.val_fld_3164.T ^ 10 ≤ ρ) (h_le_hyp_13314 : 0 ≤ B₁) (hB₁ : B₁ ≤ (D.N * D.val_fld_3164.T) ^ (c₁ + 2)) (h_le_hyp_3046 : 0 ≤ B₂)
    (hB₂ : B₂ ≤ (D.N * D.val_fld_3164.T) ^ (c₁ + 2)) (h_le_hyp_2456 : 0 ≤ E₀)
    (h_step_hyp_40588 : E₀ ≤ (D.val_fld_3164.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N)) (h_step_hyp_56574 : 0 ≤ absDef_436)
    (h_step_hyp_57022 : absDef_436 ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * (min (D.idealDef_12 p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)))
    (hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T)
    (h_mem_hyp_4198 : ∀ p ∈ D.P₂, ∀ α, (1 - D.g.η) * (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ))
    (hP₂ : ∑ p ∈ D.P₂, w.galoisLogCardDef p = Real.log D.N₀) (hdisj : Disjoint D.Ps D.P₂) (hc₁ : 100 ≤ c₁) {PolynomialRingsNs1156 ComplexAnalyticNs18 : ℝ}
    (h_le_hyp_13620 : 1 ≤ PolynomialRingsNs1156) (hRs : PolynomialRingsNs1156 ≤ (D.N * D.R * D.sc'.T) ^ mvpoly_poly_coeff_le_lem_92 + D.val_fld_3164.T ^ (c₁ + 110)) (h_le_hyp_7732 : 0 ≤ ComplexAnalyticNs18)
    (hBs : ComplexAnalyticNs18 ≤ D.N * D.sc.G + (D.N * D.R * D.sc'.T) ^ mvpoly_poly_coeff_le_lem_92 + D.g.β * D.val_fld_3164.T ^ c₁) :
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvpoly_poly_coeff_le_lem_92
    let E := 4 * w.artinGaloisDef_1328 * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N)
    let R' := 22 * PolynomialRingsNs1156 + 56
    let B' := 2 * ComplexAnalyticNs18 + 2 * B₁ + 100 * w.artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / δ)
    let hi : κ → ℝ := fun α => D.g.β * Real.exp (D.iA α * D.g.η)
    let top : κ → ℝ := fun α => D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)
    let h_step_hyp_12384 : CoreArithmeticNs226 L → ℝ := fun p => D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z
    0 ≤ (D.N * (D.complex_analytic_eq_lem_248 - ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * ∑ α,
          ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (top α) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - h_step_hyp_12384 p)) + m₁) +
        (D.N * (D.sumDef_148 - ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * ∑ α,
          (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (hi α) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - h_step_hyp_12384 p)) + m₁) +
        2 * B₁ + B₂ + 100 * w.artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / δ) + 30 * δ * absDef_436 +
        ∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * hi i.1 / (p.1.P : ℕ)) + D.g.β / D.val_fld_3164.T) +
        ∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * (Fintype.card κ * D.N / D.val_fld_3164.T + D.val_fld_3164.T ^ 9 / (2 * ρ))) +
        100 * w.artinGaloisDef_1328 ^ 3 * R' * Real.log (100 * w.artinGaloisDef_1328 * R' * (B' + B₂ + 3) / κ') ^ 2 +
        10 * w.artinGaloisDef_1328 * (2 * E + 30 * δ + E₀ + κ') * absDef_436 →
    ∑ p ∈ D.Ps, w.galoisLogCardDef p * ∑ α,
        ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (top α) (D.s α p) p.1.P +
          ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (hi α) (D.s α p) p.1.P - D.s α p * Real.log (p.1.P : ℕ)) ≤
      D.complex_analytic_eq_lem_248 + D.sumDef_148 - (1 - D.g.η) * Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) * ∑ α, (top α - hi α) +
        ∑ p ∈ D.Ps, w.galoisLogCardDef p * ∑ α, (3 * D.g.β / D.sc.T +
          10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.val_fld_2002 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * hi α / (p.1.P : ℕ)) +
        Fintype.card κ * (10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z *
          Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) + D.a₂ + 10 * D.g.β) := by
  dsimp only
  subst hδ hκ'
  obtain ⟨-, -, -, -, hT', -, -, -, -, -, h_step_hyp_40434, h_mem_hyp_2032, -⟩ := D.inner'
  obtain ⟨-, -, -, -, hT'', -, -, -, -, -, -, -, -⟩ := D.val_fld_4912
  obtain ⟨⟨-, ⟨-, -, h_mem_hyp_3552, -⟩⟩, ⟨-, ⟨-, -, m₀, -, -, h0, hm, -⟩, h_lt_hyp_1864⟩⟩ := D.exp_eventually_lem_18
  have hq₀ : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  have val_fld_6406 : (2 : ℝ) ≤ D.sc.T := hq₀.trans D.prop_fld_2394
  have val_fld_5822 : (1 : ℝ) ≤ D.sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < D.sc.T := by linarith
  have h_ne_hyp_148 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := by
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
    linarith
  have h_le_hyp_1076 : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 2 := by nlinarith only [h_ne_hyp_148]
  have h_le_hyp_2972 : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ val_fld_5822).trans h_mem_hyp_3552
  have h_ne_zero_hyp_1696 : (0 : ℝ) < D.g.β := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast D.convex_measure_le_lem_744
  have val_fld_4070 : (0 : ℝ) < (D.N : ℝ) := by linarith
  have h_le_hyp_14932 : 4 ≤ k := by omega
  have h_step_hyp_49958 : (1 : ℝ) ≤ D.sc'.T := by rw [hT']; exact one_le_pow₀ val_fld_5822
  have h_le_hyp_15098 : 4 * D.sc.T ≤ D.sc'.T := by rw [hT']; exact artin_galois_le_lem_2552 val_fld_6406 (by norm_num)
  have h_le_hyp_5342 : 4 * D.sc.T ≤ D.val_fld_3164.T := by rw [hT'']; exact artin_galois_le_lem_2552 val_fld_6406 (by omega)
  have h_le_hyp_6642 : 4 * D.sc.T ≤ D.sc.T ^ 3 := artin_galois_le_lem_2552 val_fld_6406 (by norm_num)
  have h_lt_hyp_1860 : 0 < D.val_fld_3164.T := by linarith
  have h_step_hyp_24714 : 0 < D.sc'.T := by linarith
  have h_le_hyp_3924 : D.sc.T ^ 2 ≤ D.sc'.T := by rw [hT']; exact pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_le_hyp_5736 : 2 * D.sc.T ^ 2 ≤ D.val_fld_3164.T := by rw [hT'']; exact artin_galois_le_lem_3518 val_fld_6406 h_le_hyp_14932
  have h_step_hyp_21172 : 0 ≤ D.z := by
    have h1 : (1 : ℝ) ≤ (matrix_linear_exists_lem_1364 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne matrix_linear_exists_lem_1364)
    have := D.val_fld_4556
    have : 0 ≤ (Fintype.card w.D : ℝ) * Real.log matrix_linear_exists_lem_1364 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
    linarith
  have hwt : ∀ p, 0 ≤ w.galoisLogCardDef p := fun p => by
    unfold Ext.galoisLogCardDef
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P).2.one_lt.le)) (Nat.cast_nonneg _)
  have h_le_hyp_14066 : 0 ≤ D.a₂ := le_trans (div_nonneg h_ne_zero_hyp_1696.le val_fld_2864.le) D.prop_fld_528
  have h_le_hyp_876 : ∀ p, 0 ≤ D.idealDef_12 p := fun p => by
    unfold ArtinGaloisNs2172.idealDef_12
    split_ifs
    · exact D.prop_fld_1226 p
    · exact h_le_hyp_14066
    · exact le_rfl
  have h_log_ne_zero_hyp : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) ≤ D.sc.T ^ 2 := log_prod_le_of_prime_lem val_fld_5822 fun Q hQ => (D.prop_fld_1326 Q hQ).2.2.1
  have h_ne_zero_hyp_96 : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun (Q : Nat.Primes) _ => Q.2.ne_zero)
  have h_step_hyp_56172 : ∑ p ∈ D.P₂, w.galoisLogCardDef p = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := hP₂
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h_le_hyp_5262 | h_lt_hyp_1132
  · intro _
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp h_le_hyp_5262
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, h_le_hyp_5262, Nat.cast_zero, zero_mul,
      sub_zero, add_zero, Finset.sum_const_zero, le_refl]
    linarith [CoreArithmeticNs3442.tensor_liouville_le_lem_6 w D.val_fld_5160, CoreArithmeticNs3442.tensor_liouville_le_lem_6 w D.val_fld_6306]
  have h_card_le_hyp_126 : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast h_lt_hyp_1132
  have h_card_le_hyp_290 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) := by linarith
  have h_le_hyp_11490 : 1 ≤ D.sc'.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2972 h_step_hyp_49958)).trans h_mem_hyp_2032
  have h_le_hyp_14222 : D.sc.G ≤ D.sc'.G := by
    rcases le_or_gt D.sc.G 0 with h | h
    · linarith
    · have h1 : 1 ≤ D.sc'.T ^ c₁ := one_le_pow₀ h_step_hyp_49958
      nlinarith only [h, h1, h_step_hyp_40434]
  have h_abs_le_hyp_192 : (D.N : ℝ) ≤ (D.sc.T ^ 20) ^ c₁ + 1 := by rw [← hT']; exact D.exp_le_lem_612
  have h_log_hyp_488 : Real.log (D.g.β * D.sc'.G) ≤ D.sc.T ^ 20 := by rw [← hT']; exact hG'
  have h_le_hyp_14144 : B₁ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₁
  have h_le_hyp_7254 : B₂ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₂
  have h_le_hyp_8480 : PolynomialRingsNs1156 ≤ ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ mvpoly_poly_coeff_le_lem_92 + (D.sc.T ^ k) ^ (c₁ + 110) := by
    rw [← hT', ← hT'']; exact hRs
  have h_step_hyp_13956 : ComplexAnalyticNs18 ≤ (D.N : ℝ) * D.sc'.G + ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ mvpoly_poly_coeff_le_lem_92 + D.g.β * (D.sc.T ^ k) ^ c₁ := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_14222 val_fld_4070.le
    rw [← hT', ← hT'']
    linarith
  have hM := CoreArithmeticNs2014.log_le_lem_1558 val_fld_6406 h_ne_hyp_148 h_lt_hyp_1864 h_mem_hyp_3552 D.prop_fld_898 D.prop_fld_950 hN1 h_abs_le_hyp_192 h_le_hyp_11490 h_log_hyp_488 h_eq_zero_hyp_128 hk hc
    hc₁ h_le_hyp_13314 h_le_hyp_14144 h_le_hyp_3046 h_le_hyp_7254 h_le_hyp_13620 h_le_hyp_8480 h_le_hyp_7732 h_step_hyp_13956
  rw [← hT'', ← hT'] at hM
  rw [hT''] at h_step_hyp_40588
  have h_eq_hyp_5880 := CoreArithmeticNs952.core_arithmetic_prop_of_sqrt_sum_lem (D.Ps ∪ D.P₂) w.galoisLogCardDef D.idealDef_12 val_fld_6406 h_ne_hyp_148 h_lt_hyp_1864 h_ne_zero_hyp_1696.le h_le_hyp_14932 hN1 h_card_le_hyp_126 h_step_hyp_21172
    D.core_arithmetic_le_lem_4808 D.prop_fld_312 (fun p _ => hwt p) (fun p _ => h_le_hyp_876 p) h_le_hyp_2456 h_step_hyp_40588 h_step_hyp_56574 h_step_hyp_57022
  rw [← hT'', ← hT', Finset.sum_union hdisj] at h_eq_hyp_5880
  have h_mem_hyp_1388 : ∀ p ∈ D.P₂, D.idealDef_12 p = D.a₂ := fun p hp => by
    simp [ArtinGaloisNs2172.idealDef_12, hp, Finset.disjoint_right.mp hdisj hp]
  have h_mem_hyp_3700 : ∀ p ∈ D.P₂, ∀ α, D.artinGaloisDef_678 α p = D.a₂ := fun p hp α => by
    simp [ArtinGaloisNs2172.artinGaloisDef_678, hp, Finset.disjoint_right.mp hdisj hp]
  have h_card_sum_mem_hyp_2 : (∑ p ∈ D.P₂, w.galoisLogCardDef p * ((Fintype.card κ : ℝ) * (80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.idealDef_12 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) := by
    rw [← h_step_hyp_56172, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [h_mem_hyp_1388 p hp]
  have h_le_hyp_8790 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.a₂ * Real.sqrt D.z)) ≤ (∑ p ∈ D.P₂, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) := by
    rw [← h_step_hyp_56172, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [h_mem_hyp_1388 p hp]
    calc (1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.a₂ * Real.sqrt D.z)
        = ∑ α, ((1 - D.g.η) * ((D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] <;> ring
      _ ≤ ∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(h_mem_hyp_4198 p hp α).1]
  have h_step_hyp_18422 : -(Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.a₂ * Real.sqrt D.z))) ≤ (∑ p ∈ D.P₂, w.galoisLogCardDef p * (∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) := by
    rw [← h_step_hyp_56172, neg_mul_eq_mul_neg, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [h_mem_hyp_1388 p hp]
    calc -((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.a₂ * Real.sqrt D.z)) = ∑ α, (0 - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul] <;> ring
      _ ≤ ∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(h_mem_hyp_4198 p hp α).2]
  have h_eq_hyp_9362 := mul_le_mul_of_nonneg_left h_le_hyp_8790 val_fld_4070.le
  have h_eq_hyp_9526 := mul_le_mul_of_nonneg_left h_step_hyp_18422 val_fld_4070.le
  have h_card_sum_mem_hyp : (∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.val_fld_3164.T + D.val_fld_3164.T ^ 9 / (2 * ρ)))) ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by
    rw [← Finset.sum_mul, h_step_hyp_56172]
    have h_lt_hyp_894 : 0 < ρ := lt_of_lt_of_le (pow_pos h_lt_hyp_1860 10) hρ
    have hX1 : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.val_fld_3164.T ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) / (2 * D.sc.T ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h_le_hyp_5736
    have hX2 : D.val_fld_3164.T ^ 9 / (2 * ρ) ≤ 1 / (2 * D.sc.T ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h_le_hyp_11794 : D.sc.T ^ 2 ≤ D.val_fld_3164.T := by linarith only [h_le_hyp_5736, sq_nonneg D.sc.T]
      have h_eq_hyp_32 := mul_le_mul_of_nonneg_left h_le_hyp_11794 (pow_pos h_lt_hyp_1860 9).le
      have e : D.val_fld_3164.T ^ 9 * D.val_fld_3164.T = D.val_fld_3164.T ^ 10 := by ring
      linarith only [h_eq_hyp_32, e, hρ]
    have hY : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.val_fld_3164.T + D.val_fld_3164.T ^ 9 / (2 * ρ) ≤ ((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2) := by
      rw [add_div]; linarith
    have hnN : 1 ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) := one_le_mul_of_one_le_of_one_le h_card_le_hyp_126 hN1
    calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.val_fld_3164.T + D.val_fld_3164.T ^ 9 / (2 * ρ)))
        ≤ D.sc.T ^ 2 * (D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2))) :=
          mul_le_mul h_log_ne_zero_hyp (mul_le_mul_of_nonneg_left hY h_le_hyp_14066) (mul_nonneg h_le_hyp_14066 (by positivity)) (by positivity)
      _ = D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / 2) := by field_simp
      _ ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by nlinarith only [hnN, h_le_hyp_14066]
  have cardDef_78 : 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.a₂ * Real.sqrt D.z))) + D.g.β +
      Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) + (Fintype.card κ : ℝ) * D.a₂ ≤
      (Fintype.card κ : ℝ) * (10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β) := by
    have f1 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.g.β := by
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.sc'.T * (D.g.β / D.sc'.T) :=
            mul_le_mul_of_nonneg_right (h_log_ne_zero_hyp.trans h_le_hyp_3924) (div_nonneg h_ne_zero_hyp_1696.le h_step_hyp_24714.le)
        _ = D.g.β := by field_simp
    have f2 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.g.β := by
      have : D.sc.T ^ 2 ≤ D.sc.T ^ 3 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.sc.T ^ 3 * (D.g.β / D.sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (h_log_ne_zero_hyp.trans this) (div_nonneg h_ne_zero_hyp_1696.le (by positivity))
        _ = D.g.β := by field_simp
    have hQ : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z := by
      have := D.prop_fld_312
      positivity
    have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_right h_le_hyp_1076 hQ
    have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_left f1 h_card_le_hyp_290
    have linear_recurrence_eq_lem_360 := mul_le_mul_of_nonneg_left f2 h_card_le_hyp_290
    have linear_recurrence_iff_lem_14 : D.g.β ≤ (Fintype.card κ : ℝ) * D.g.β := by
      have := mul_le_mul_of_nonneg_right h_card_le_hyp_126 h_ne_zero_hyp_1696.le
      linarith only [this]
    have matrix_linear_eq_zero_lem_944 : 0 ≤ (Fintype.card κ : ℝ) * D.g.β := mul_nonneg h_card_le_hyp_290 h_ne_zero_hyp_1696.le
    have core_arithmetic_eq_lem_2278 : 0 ≤ w.artinGaloisDef_1328 ^ 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
    linarith only [linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278]
  have h_eq_hyp_4134 := mul_le_mul_of_nonneg_left cardDef_78 val_fld_4070.le
  have hper : ∀ p ∈ D.Ps, (D.N : ℝ) * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.val_fld_3164.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.idealDef_12 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) ≤
      (D.N : ℝ) * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.val_fld_2002 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ))) := by
    intro p hp
    have h_le_hyp_566 : ∀ α, D.artinGaloisDef_678 α p = D.s α p := fun α => by simp [ArtinGaloisNs2172.artinGaloisDef_678, hp]
    have h_step_hyp_40234 : D.idealDef_12 p = D.val_fld_2002 p := by simp [ArtinGaloisNs2172.idealDef_12, hp]
    simp only [h_le_hyp_566, h_step_hyp_40234]
    have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
    have h_step_hyp_6870 : 2 * (D.g.β / D.sc'.T) + D.g.β / D.sc.T ^ 3 + D.g.β / D.val_fld_3164.T ≤ 3 * D.g.β / D.sc.T := by
      have a1 := artin_galois_le_lem_1598 h_ne_zero_hyp_1696.le val_fld_2864 h_le_hyp_15098
      have a2 := artin_galois_le_lem_1598 h_ne_zero_hyp_1696.le val_fld_2864 h_le_hyp_6642
      have a3 := artin_galois_le_lem_1598 h_ne_zero_hyp_1696.le val_fld_2864 h_le_hyp_5342
      linarith
    have h_step_hyp_22564 : 2 * (400 * w.artinGaloisDef_1328 * D.ε * D.val_fld_2002 p * Real.sqrt D.z) + 80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.val_fld_2002 p * Real.sqrt D.z ≤
        10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.val_fld_2002 p * Real.sqrt D.z := by
      have hQ : 0 ≤ D.ε * D.val_fld_2002 p * Real.sqrt D.z :=
        mul_nonneg (mul_nonneg D.prop_fld_312 (D.prop_fld_1226 p)) (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_right h_le_hyp_1076 hQ
      have h2 : 0 ≤ w.artinGaloisDef_1328 ^ 2 * (D.ε * D.val_fld_2002 p * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
      linarith only [this, h2]
    have hL : 200 * Real.log (D.g.β * D.val_fld_3164.T) ≤ (c : ℝ) * Real.log (D.g.β * D.sc.T) := by
      have h_le_hyp_5018 : 200 * k ≤ c := artin_galois_le_lem_2572 hc
      have h_le_hyp_5286 : (200 : ℝ) * k ≤ c := by exact_mod_cast h_le_hyp_5018
      have hlb : 0 ≤ Real.log D.g.β := Real.log_nonneg h_le_hyp_2972
      have h_norm_hyp_30 : 0 ≤ Real.log D.sc.T := Real.log_nonneg val_fld_5822
      have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [hT'', Real.log_mul h_ne_zero_hyp_1696.ne' (by positivity), Real.log_pow, Real.log_mul h_ne_zero_hyp_1696.ne' val_fld_2864.ne']
      nlinarith only [h_le_hyp_5286, hlb, h_norm_hyp_30, schemes_curves_mem_lem_272]
    have hα : ∀ α ∈ (Finset.univ : Finset κ),
        2 * (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.val_fld_2002 p * Real.sqrt D.z) + (80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.val_fld_2002 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3) +
          D.g.β / D.val_fld_3164.T + 3 * D.g.η * D.s α p +
          200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
        3 * D.g.β / D.sc.T + 10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.val_fld_2002 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
      intro α _
      have h_abs_le_hyp_90 : 0 ≤ (D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_ne_zero_hyp_1696.le (Real.exp_pos _).le)) hP0.le
      have h2 : 200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
        calc 200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)
            = (200 * Real.log (D.g.β * D.val_fld_3164.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) := by ring
          _ ≤ ((c : ℝ) * Real.log (D.g.β * D.sc.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hL h_abs_le_hyp_90
          _ = c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by ring
      linarith
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hα) val_fld_4070.le
    have h_le_hyp_9822 : D.g.β / D.val_fld_3164.T ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.val_fld_3164.T)) := by
      have h_deriv_hyp_28 : 0 ≤ D.g.β / D.val_fld_3164.T := div_nonneg h_ne_zero_hyp_1696.le h_lt_hyp_1860.le
      have : 1 ≤ (D.N : ℝ) * (Fintype.card κ : ℝ) := one_le_mul_of_one_le_of_one_le hN1 h_card_le_hyp_126
      nlinarith only [this, h_deriv_hyp_28]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at hsum ⊢
    linarith only [hsum, h_le_hyp_9822]
  have hW := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hper p hp) (hwt p)
  have e1 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) + (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.val_fld_3164.T)) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * ((Fintype.card κ : ℝ) * (80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.idealDef_12 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) =
      ∑ p ∈ D.Ps, w.galoisLogCardDef p * ((D.N : ℝ) * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.val_fld_3164.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.idealDef_12 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.val_fld_2002 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) =
      ∑ p ∈ D.Ps, w.galoisLogCardDef p * ((D.N : ℝ) * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.val_fld_2002 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  intro h_eq_hyp_3630
  simp only [Finset.sum_union hdisj, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h_eq_hyp_3630
  have h_le_hyp_3064 : 0 ≤ ((D.N : ℝ) * (D.complex_analytic_eq_lem_248 - ((∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvpoly_poly_coeff_le_lem_92) +
        ((D.N : ℝ) * (D.sumDef_148 - ((∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.galoisLogCardDef p * (∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvpoly_poly_coeff_le_lem_92) +
        2 * B₁ + B₂ + 100 * w.artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / (D.val_fld_3164.T ^ 20)⁻¹) + 30 * (D.val_fld_3164.T ^ 20)⁻¹ * absDef_436 +
        (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.val_fld_3164.T)) + (∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.val_fld_3164.T + D.val_fld_3164.T ^ 9 / (2 * ρ)))) +
        100 * w.artinGaloisDef_1328 ^ 3 * (22 * PolynomialRingsNs1156 + 56) * Real.log (100 * w.artinGaloisDef_1328 * (22 * PolynomialRingsNs1156 + 56) * (2 * ComplexAnalyticNs18 + 2 * B₁ +
          100 * w.artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / (D.val_fld_3164.T ^ 20)⁻¹) + B₂ + 3) / (D.val_fld_3164.T ^ 20)⁻¹) ^ 2 +
        10 * w.artinGaloisDef_1328 * (2 * (4 * w.artinGaloisDef_1328 * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) + 30 * (D.val_fld_3164.T ^ 20)⁻¹ + E₀ + (D.val_fld_3164.T ^ 20)⁻¹) * absDef_436 := h_eq_hyp_3630
  have hM' : 2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvpoly_poly_coeff_le_lem_92 + 2 * B₁ + B₂ + 100 * w.artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / (D.val_fld_3164.T ^ 20)⁻¹) +
      100 * w.artinGaloisDef_1328 ^ 3 * (22 * PolynomialRingsNs1156 + 56) * Real.log (100 * w.artinGaloisDef_1328 * (22 * PolynomialRingsNs1156 + 56) * (2 * ComplexAnalyticNs18 + 2 * B₁ +
          100 * w.artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / (D.val_fld_3164.T ^ 20)⁻¹) + B₂ + 3) / (D.val_fld_3164.T ^ 20)⁻¹) ^ 2 ≤ (D.N : ℝ) * D.g.β := hM
  have h_step_hyp_47694 : 30 * (D.val_fld_3164.T ^ 20)⁻¹ * absDef_436 + 10 * w.artinGaloisDef_1328 * (2 * (4 * w.artinGaloisDef_1328 * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.val_fld_3164.T ^ 20)⁻¹ + E₀ + (D.val_fld_3164.T ^ 20)⁻¹) * absDef_436 ≤ (D.N : ℝ) * ((∑ p ∈ D.Ps, w.galoisLogCardDef p * ((Fintype.card κ : ℝ) * (80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.idealDef_12 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) + (∑ p ∈ D.P₂, w.galoisLogCardDef p * ((Fintype.card κ : ℝ) * (80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.idealDef_12 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)))) := h_eq_hyp_5880
  have core_arithmetic_prop_lem_2390 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.val_fld_2002 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) -
      (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.val_fld_3164.T)) - (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * ((Fintype.card κ : ℝ) * (80 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.idealDef_12 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by linarith only [hW, e1, e2]
  have core_arithmetic_prop_lem_2588 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) ≤ (D.N : ℝ) * D.complex_analytic_eq_lem_248 + (D.N : ℝ) * D.sumDef_148 -
      (D.N : ℝ) * (∑ p ∈ D.P₂, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.galoisLogCardDef p * (∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) + (2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvpoly_poly_coeff_le_lem_92 + 2 * B₁ + B₂ + 100 * w.artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / (D.val_fld_3164.T ^ 20)⁻¹) +
      100 * w.artinGaloisDef_1328 ^ 3 * (22 * PolynomialRingsNs1156 + 56) * Real.log (100 * w.artinGaloisDef_1328 * (22 * PolynomialRingsNs1156 + 56) * (2 * ComplexAnalyticNs18 + 2 * B₁ +
          100 * w.artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / (D.val_fld_3164.T ^ 20)⁻¹) + B₂ + 3) / (D.val_fld_3164.T ^ 20)⁻¹) ^ 2) + (30 * (D.val_fld_3164.T ^ 20)⁻¹ * absDef_436 + 10 * w.artinGaloisDef_1328 * (2 * (4 * w.artinGaloisDef_1328 * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.val_fld_3164.T ^ 20)⁻¹ + E₀ + (D.val_fld_3164.T ^ 20)⁻¹) * absDef_436) + (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.val_fld_3164.T)) + (∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.val_fld_3164.T + D.val_fld_3164.T ^ 9 / (2 * ρ)))) := by
    linarith only [h_le_hyp_3064]
  have step3 : -((D.N : ℝ) * (∑ p ∈ D.P₂, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z))))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.galoisLogCardDef p * (∑ α, (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z)))) ≤
      -((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η)))))) + 2 * ((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.a₂ * Real.sqrt D.z)))) := by
    linarith only [h_eq_hyp_9362, h_eq_hyp_9526]
  refine le_of_mul_le_mul_left ?_ val_fld_4070
  show (D.N : ℝ) * (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (D.complex_analytic_eq_lem_248 + D.sumDef_148 - (1 - D.g.η) * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, ((D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) + (∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.val_fld_2002 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) +
    (Fintype.card κ : ℝ) * (10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β))
  rw [h_card_sum_mem_hyp_2] at h_step_hyp_47694
  linarith only [core_arithmetic_prop_lem_2588, step3, hM', h_step_hyp_47694, h_card_sum_mem_hyp, h_eq_hyp_4134, core_arithmetic_prop_lem_2390]

end ArtinGaloisNs2172
end AnalyticZeroFree.Field.Quantitative

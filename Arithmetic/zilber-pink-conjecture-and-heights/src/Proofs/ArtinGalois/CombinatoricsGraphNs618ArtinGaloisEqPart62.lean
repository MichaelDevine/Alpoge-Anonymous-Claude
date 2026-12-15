module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart35
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois14
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic296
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

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

namespace ArtinGaloisNs2016

namespace ArtinGaloisNs468

theorem artin_galois_eq_lem_7758 (hH : IsExpGaloisExistsPred L) (hR : IsPrimeCardExistsPred2 L) :
    ∃ cF : ℕ, ∀ {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {sumDef_204 : κ → ℕ}
      [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : CoreArithmeticNs3364, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.val_fld_3164.T → w.ArtinGaloisNs1530 cF s D.g →
    ∀ (J : ∀ α, w.PolynomialRingsNs1196 s (D.M α) (fun τ' => (artinGaloisDef_316 D.σ (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)) ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)) τ').convex_measure_eq_lem_2594)) (α : κ) (Y : towerBound → convexMeasureDef_696 w.D (D.M α)), MatrixLinearNs1134 Y →
      tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 (J α) Y) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) D.N₀ (w.artinGaloisDef_1058 1 Y o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := AnalyticZeroFree.Field.Quantitative.artinGaloisDef_14 hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ sumDef_204 _ matrix_linear_exists_lem_1364 _ D hcF hk hc s hsn hsY h_sum_hyp_338 h_card_lt_hyp J α Y h_mem_hyp_1758
  have val_fld_5822 : (1 : ℝ) ≤ D.sc.T := le_trans (by norm_num) D.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < D.sc.T := lt_of_lt_of_le (by norm_num) D.sc.artin_galois_le_lem_1846
  have h_eq_hyp_2854 : s.T = D.sc.T ^ k := h_sum_hyp_338.trans D.val_fld_4912.2.2.2.2.1
  have h_le_hyp_6890 : D.sc.T ≤ s.T := by rw [h_eq_hyp_2854]; exact le_self_pow₀ val_fld_5822 (by omega)
  have h_cont_hyp_248 : k * cf ≤ c := le_trans (Nat.mul_le_mul_left k hcF) (le_trans (Nat.le_succ _) hc)
  obtain ⟨⟨⟨_, _⟩, _, _, h_step_hyp_55652, _⟩, _⟩ := D.exp_eventually_lem_18
  have h_le_hyp_2972 : 1 ≤ D.g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_mem_hyp_3552 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ (D.q₀ : ℕ) := by exact_mod_cast D.q₀.2.one_lt.le
  have hu1 : (1 : ℝ) ≤ D.u α := by
    refine le_trans ?_ (D.card_le_fld_26 α)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ val_fld_5822)
      (Real.one_le_rpow polynomial_rings_eq_lem_774 (div_nonneg (by positivity) (Nat.cast_nonneg _)))
  obtain ⟨h_eq_hyp_4546, core_arithmetic_le_of_exp_norm_lem, cardSumDef_10⟩ := D.tiles α
  obtain ⟨C, hC⟩ := coreArithmeticDef_296 (D.scheme_eq_lem_284 α) D.σ (n := s.n) D.core_arithmetic_ne_lem_180 h_eq_hyp_4546 core_arithmetic_le_of_exp_norm_lem cardSumDef_10 (D.prop_fld_364 α) (D.prop_fld_1132 α)
    (by rw [hsn]; exact D.prop_fld_262 α) s.core_arithmetic_le_lem_838
  have val_fld_2606 : Real.exp ((D.Lp : ℝ) * D.g.η) ≤ ((D.p₀.1.P : ℕ) : ℝ) * (1 - 1 / s.T) := by
    rw [D.val_fld_1670]
    refine D.exp_le_fld_16.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / s.T ≤ 1 / D.sc.T := one_div_le_one_div_of_le val_fld_2864 h_le_hyp_6890
    linarith
  have hst : ∀ τ', (artinGaloisDef_316 D.σ (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)) ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)) τ').convex_measure_eq_lem_2594 =
      (C.S ((D.scheme_eq_lem_284 α).n + 1) τ').convex_measure_eq_lem_2594 := by
    intro τ'
    funext m μ
    unfold WittSubspaceNs8.convex_measure_eq_lem_2594
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hC τ', C.det_deriv_iff_lem]
    rfl
  have : NeZero (D.N₀ * D.u α) := val_fld_6640 D α
  let J' : w.PolynomialRingsNs1196 s (D.N₀ * D.u α) (fun τ' => ((C.mono val_fld_2606).S ((D.scheme_eq_lem_284 α).n + 1) τ').convex_measure_eq_lem_2594) :=
    fun τ' => Classical.choose (AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_19904 w (J α τ') (hst τ'))
  have hJ' : ∀ τ', (J' τ').Y = (J α τ').Y := fun τ' =>
    Classical.choose_spec (AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_19904 w (J α τ') (hst τ'))
  have h_step_hyp_40738 : w.mvpoly_poly_matrix_eq_lem_62 J' Y = w.mvpoly_poly_matrix_eq_lem_62 (J α) Y := by
    unfold CombinatoricsGraphNs232.mvpoly_poly_matrix_eq_lem_62
    simp only [hJ']
  rw [← h_step_hyp_40738]
  refine hcf w s D.g h_card_lt_hyp D.p₀ ?_ ?_ ((D.scheme_eq_lem_284 α).n + 1) 1 D.σ ?_ (C.mono val_fld_2606) D.N₀ (D.u α) ?_ ?_ ?_ ?_ ?_ J' Y h_mem_hyp_1758
  · rw [D.val_fld_1670]; exact D.prop_fld_272
  · rw [D.val_fld_1670]; exact D.prop_fld_2394.trans h_le_hyp_6890
  · have := D.prop_fld_262 α
    omega
  · show 1 ≤ ∏ Q ∈ D.Qs, (Q : ℕ)
    exact Nat.succ_le_of_lt (Finset.prod_pos fun (Q : Nat.Primes) _ => Q.2.pos)
  · rw [D.val_fld_1670]
    show Nat.Coprime (∏ Q ∈ D.Qs, (Q : ℕ)) _
    exact Nat.Coprime.prod_left fun Q hQ =>
      (Nat.coprime_primes Q.2 D.q₀.2).2 fun h => (D.prop_fld_1326 Q hQ).2.1 (Subtype.ext h)
  · rw [D.val_fld_1670]
    refine le_trans ?_ (D.card_le_fld_26 α)
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [h_eq_hyp_2854, ← pow_mul]
    exact pow_le_pow_right₀ val_fld_5822 h_cont_hyp_248
  · rw [hsY, hsn, h_eq_hyp_2854]
    have h0 := D.prop_fld_2150
    have core_arithmetic_exists_lem_630 : (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
      calc (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2))
          ≤ ((D.g.β * D.sc.T) ^ k) ^ (cf * (D.sc.n + 2)) := by
            refine pow_le_pow_left₀ (mul_nonneg D.g.val_fld_5168.le (pow_nonneg val_fld_2864.le _)) ?_ _
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by omega)) (pow_nonneg val_fld_2864.le _)
        _ = (D.g.β * D.sc.T) ^ (k * (cf * (D.sc.n + 2))) := by rw [← pow_mul]
        _ ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
            pow_le_pow_right₀ h_mem_hyp_3552 (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h_cont_hyp_248)
    have hN : ((D.N₀ : ℕ) : ℝ) ≤ ((D.N₀ * D.u α : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    have hA : 0 ≤ (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) :=
      pow_nonneg (mul_nonneg D.g.val_fld_5168.le (pow_nonneg val_fld_2864.le _)) _
    rcases le_or_gt 0 (D.sc.Y ^ D.sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_630 hY) (le_trans h0 hN)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY.le hA) (Nat.cast_nonneg _)
  · have hm0 : 1 ≤ w.m0 := Nat.one_le_iff_ne_zero.2 (artin_galois_eq_lem_1236 D).out
    have hv₁ : 1 ≤ D.v₁ := Nat.one_le_iff_ne_zero.2 (h_step_hyp_56658 D).out
    have hv' : 1 ≤ D.v' α := Nat.one_le_iff_ne_zero.2 (h_step_hyp_5876 D α).out
    have e : matrix_linear_exists_lem_1364 = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α * D.v₁ * D.v' α :=
      (D.prop_fld_516 α).trans (congrArg (· * D.v' α) (D.prop_fld_952 α))
    have hle : D.N₀ * D.u α ≤ matrix_linear_exists_lem_1364 := by
      refine le_of_le_of_eq ?_ e.symm
      calc D.N₀ * D.u α = 1 * D.N₀ * D.u α * 1 * 1 := by ring
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ * D.v' α :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0 le_rfl) le_rfl) hv₁) hv'
    have hpos : (0 : ℝ) < ((D.N₀ * D.u α : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have diff_on_diff_exists_lem_8 : Real.log ((D.N₀ * D.u α : ℕ) : ℝ) ≤ Real.log (matrix_linear_exists_lem_1364 : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast hle)
    calc (Fintype.card w.D : ℝ) * Real.log ((D.N₀ * D.u α : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (matrix_linear_exists_lem_1364 : ℝ) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)
      _ ≤ D.z := D.val_fld_4556
      _ ≤ D.sc.T := D.core_arithmetic_le_lem_4808
      _ ≤ s.T := h_le_hyp_6890


theorem artin_galois_prop_lem_2296 (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364)
    (hX : MatrixLinearNs1134 (fun o i => X i o)) (i : κ × Fin D.N) : MatrixLinearNs1134 (artinGaloisDef_1618 D X i) := by
  haveI := artin_galois_eq_lem_1236 D
  have hA : ∀ j : κ × Fin D.N, sumDef_204 j.1 = w.m0 * D.M j.1 * D.v₁ := fun j => by
    rw [D.prop_fld_952 j.1]
    show _ = w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u j.1) * D.v₁
    ring
  have hq : ∀ j : κ × Fin D.N, matrix_linear_exists_lem_1364 = sumDef_204 j.1 * D.v' j.1 := fun j => D.prop_fld_516 j.1
  have ht := AnalyticZeroFree.Field.zmod_eq_lem_1174 (M := fun j : κ × Fin D.N => D.M j.1)
    (v' := fun j : κ × Fin D.N => D.v' j.1) (sumDef_204 := fun j : κ × Fin D.N => sumDef_204 j.1) hA hq hX
  have hi := (convex_measure_iff_lem_316.1 ht).1 i
  exact (convex_measure_iff_lem_102 (E := artinGaloisDef_1618 D X i)
    (E' := fun o => zmodDef_220 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o))).1 hi |>.1

end ArtinGaloisNs468

theorem core_arithmetic_eq_lem_14076 (hH : IsExpGaloisExistsPred L) (hR : IsPrimeCardExistsPred2 L) :
    ∃ cF : ℕ, ∀ {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {sumDef_204 : κ → ℕ}
      [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : CoreArithmeticNs3364, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.val_fld_3164.T → w.ArtinGaloisNs1530 cF s D.g →
    ∀ (J : ∀ α, w.PolynomialRingsNs1196 s (D.M α) (fun τ' => (artinGaloisDef_316 D.σ (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)) ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)) τ').convex_measure_eq_lem_2594)) (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364), MatrixLinearNs1134 (fun o i => X i o) →
    ∀ i : κ × Fin D.N,
      tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 (J i.1) (artinGaloisDef_1618 D X i)) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) D.N₀ (w.artinGaloisDef_1058 1 (artinGaloisDef_1618 D X i) o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := ArtinGaloisNs468.artin_galois_eq_lem_7758 hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ sumDef_204 _ matrix_linear_exists_lem_1364 _ D hcF hk hc s hsn hsY h_sum_hyp_338 h_card_lt_hyp J X hX i
  exact hcf D hcF hk hc s hsn hsY h_sum_hyp_338 h_card_lt_hyp J i.1 (artinGaloisDef_1618 D X i) (ArtinGaloisNs468.artin_galois_prop_lem_2296 D X hX i)

end ArtinGaloisNs2016
end AnalyticZeroFree.Field.Quantitative

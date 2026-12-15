module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart17
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrime16Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe484
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegralZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq10

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.GeneralPosition
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {PolynomialRingsNs2078 : WittSubspaceNs1120 D} {n : ℕ}
  {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset CombinatoricsGraphNs16}
  {G : Subgroup convexMeasureDef_312} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → towerBound → ℤ} {ε₁ δ' δ M η h_eq_hyp_66 ζ ρ : ℝ}

private theorem log_le_lem_952 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    matrixMatrixDef_4 p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold matrixMatrixDef_4
  calc ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i))
      = ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i * a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun _ => 1)) :=
        Finset.sum_congr rfl fun i _ => ConvexMeasureNs1850.convex_measure_eq_lem_4484 fun μ _ => by simp
    _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => ConvexMeasureNs1850.log_le_lem_1536 (by positivity)
          (fun μ _ => by
            have h1 := ha i μ
            have h2 := (a i μ).2
            simp only [Pi.mul_apply, NNReal.coe_mul]
            nlinarith) (fun μ _ => by simp)
    _ = n * (B ^ 2 * Real.log p) := by simp

private theorem convex_measure_le_lem_564 {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P]
    (a b c : ι → ℝ) (B C X Z : ℝ) (hC : 0 ≤ C)
    (matrix_linear_exists_lem_288 : ∀ x, P x → b x ≤ a x / 2 + (1 / 2) * (B + c x + C))
    (hR : (𝔼 x, if P x then a x else 0) ≤ (𝔼 x, if P x then b x else 0) + X)
    (hE : (𝔼 x, if P x then c x else 0) ≤ Z) :
    (𝔼 x, if P x then a x - B else 0) ≤ 2 * X + Z + C := by
  have h1 : ∀ x ∈ (Finset.univ : Finset ι), (if P x then a x - B else 0) ≤
      2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C := by
    intro x _
    split_ifs with h
    · have := matrix_linear_exists_lem_288 x h
      linarith
    · linarith
  calc (𝔼 x, if P x then a x - B else 0)
      ≤ 𝔼 x, (2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C) :=
        Finset.expect_le_expect h1
    _ = 2 * (𝔼 x, if P x then a x else 0) - 2 * (𝔼 x, if P x then b x else 0) +
          (𝔼 x, if P x then c x else 0) + C := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_sub_distrib,
          ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    _ ≤ 2 * X + Z + C := by linarith

private theorem convex_measure_le_lem_4286 {k t lam M δ ζ ε₁ ρ L : ℝ} (hk : 3 ≤ k) (ht : 1 ≤ t) (val_fld_4140 : lam = k * t)
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hε0 : 0 ≤ ε₁) (hε : ε₁ ≤ δ) (hL : L ≤ M) (hρ : 0 ≤ ρ) :
    2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 + 8 * t * M ^ 2 * (13 * t * M ^ 2))) +
        1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁ ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) := by
  subst val_fld_4140
  have core_arithmetic_exists_lem_758 : 0 < k := by linarith
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have prop_fld_1538 : 0 < M := by linarith
  have h_le_hyp_9894 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have h_le_hyp_13256 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h_card_le_hyp_20 : 0 ≤ M ^ 4 := by positivity
  have hA : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 := by positivity
  have h_sum_hyp_130 : 0 ≤ k * t ^ 2 * M ^ 4 := by positivity
  have h_le_hyp_604 : 0 ≤ k ^ 2 * t * M ^ 4 := by positivity
  have hD : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by positivity
  have hR : 10 ^ 5 * (k * t) ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) =
      10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) + 10 ^ 5 * (k * t ^ 2 * M ^ 4) + 10 ^ 5 * (k ^ 2 * t * M ^ 4) +
        10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ) := by
    first | (field_simp; ring) | field_simp
  have val_fld_5822 : 2 * (k * (10 ^ 4 * t * (k * t) * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
      8 * t * M ^ 2 * (13 * t * M ^ 2))) = 2 * 10 ^ 4 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) +
        336 * (k * t ^ 2 * M ^ 4) := by ring
  have h_step_hyp_61424 : 0 ≤ t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ := by positivity
  have h3a : L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤
      M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right hL h_step_hyp_61424
  have hX : M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      M * t ^ 2 + M * k ^ 2 + M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) := by ring
  have h_step_hyp_14808 : M * t ^ 2 ≤ k * t ^ 2 * M ^ 4 := by
    calc M * t ^ 2 ≤ M ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_9894 (sq_nonneg t)
      _ = 1 * (t ^ 2 * M ^ 4) := by ring
      _ ≤ k * (t ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = k * t ^ 2 * M ^ 4 := by ring
  have h_step_hyp_19020 : M * k ^ 2 ≤ k ^ 2 * t * M ^ 4 := by
    calc M * k ^ 2 ≤ M ^ 4 * k ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_9894 (sq_nonneg k)
      _ = 1 * (k ^ 2 * M ^ 4) := by ring
      _ ≤ t * (k ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = k ^ 2 * t * M ^ 4 := by ring
  have h_step_hyp_42088 : M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by
    have prop_fld_1940 : k ^ 2 + 2 ≤ k ^ 3 := by nlinarith
    have h1 : M * (k ^ 2 + 2) ≤ M ^ 4 * k ^ 3 :=
      mul_le_mul h_le_hyp_9894 prop_fld_1940 (by positivity) h_card_le_hyp_20
    calc M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) = M * (k ^ 2 + 2) * ((k * t) ^ 2 * ρ) := by ring
      _ ≤ M ^ 4 * k ^ 3 * ((k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by ring
  have val_fld_1524 : 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ ≤ 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by
    have h1 : M ^ 3 * ε₁ ≤ M ^ 4 * δ := mul_le_mul h_le_hyp_13256 hε hε0 h_card_le_hyp_20
    calc 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ = 320 * ((k * t) ^ 2 * (M ^ 3 * ε₁)) := by ring
      _ ≤ 320 * ((k * t) ^ 2 * (M ^ 4 * δ)) := by gcongr
      _ = 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by ring
  rw [hR, val_fld_5822]
  have h_step_hyp_37186 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * δ := by positivity
  have h_step_hyp_44350 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ) := by positivity
  have h_le_hyp_13994 : 1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      1 / 2 * (L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ)) := by ring
  rw [h_le_hyp_13994]
  have h_le_hyp_7258 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * ζ := by positivity
  linarith
open Classical in
theorem convex_measure_le_lem_3400 (F : ZmodStruct52 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_eq_hyp_66 ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if IsInjMemPred4 (primeDef_26 p (sl ∘ ν) G) (IsAbsZmodPrimeExistsPred p N') x then
        norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p (primeDef_26 p (sl ∘ ν) G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν)) x) ^ 2 -
          lam ^ 2 * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om)) else 0) ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  haveI : Nonempty Θ := F.lifts.val_fld_5632
  have hy := F.hyps
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := F.ht
  have hM1 : 1 ≤ M := F.hM
  have prop_fld_1940 : (3 : ℝ) ≤ k := by exact_mod_cast F.prop_fld_1940
  have h_sqrt_le_hyp_62 : 0 ≤ ε₁ := F.val_fld_4130.trans F.prop_fld_1140
  have h_le_hyp_10170 : ε₁ ≤ δ ^ 2 := by linarith [F.prop_fld_1328, F.hη, F.val_fld_4128]
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.prop_fld_1244]
  have h_sqrt_hyp_18 : ε₁ ≤ 1 := h_le_hyp_10170.trans F.hδ1
  have h_le_hyp_2150 : ε₁ ≤ δ := h_le_hyp_10170.trans (by nlinarith [F.prop_fld_1244])
  have h_le_hyp_11608 : 0 ≤ lam := by rw [hy.log_abs_sum_mem_lem_4]; positivity
  have hρ : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have h_dvd_hyp_118 : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → ∀ i μ, (a i μ : ℝ) ≤ 4 * M := by
    intro a ha i μ
    have := ha i μ
    linarith [F.hSM, F.hn]
  have h_step_hyp_9926 : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → matrixMatrixDef_4 p n a a ≤ 16 * M ^ 3 := by
    intro a ha
    refine (log_le_lem_952 (by linarith) (h_dvd_hyp_118 a ha)).trans ?_
    have := F.hnp
    nlinarith [sq_nonneg M]
  have h_step_hyp_47798 : matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) + matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n) ≤
      32 * M ^ 3 := by
    have h1 := h_step_hyp_9926 _ fun i μ => (computable_le_lem_8 hy i μ).1
    have h2 := h_step_hyp_9926 _ fun i μ => (computable_le_lem_8 hy i μ).2.1
    linarith
  have h_le_hyp_13774 : 1 ≤ 32 * M ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hM1]
  have matrix_linear_exists_lem_288 : ∀ x : Fin k → Θ × G, IsInjMemPred4 (primeDef_26 p (sl ∘ ν) G) (IsAbsZmodPrimeExistsPred p N') x →
      (∑ j, zmodDef_26 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e om F.T.β.η (primeDef_26 p (sl ∘ ν) G (x j))
          (IsConvexMeasureExistsPred76 p (primeDef_26 p (sl ∘ ν) G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν)) x)) -
          (IsConvexMeasureExistsPred76 p (primeDef_26 p (sl ∘ ν) G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν)) x).matrix_linear_le_lem_12 ≤
        norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p (primeDef_26 p (sl ∘ ν) G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν)) x) ^ 2 / 2 +
          (1 / 2) * (lam ^ 2 * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om)) +
            sumIntegralZmodDef (zmodPrimeDef_16 p (sl ∘ ν) G x) t lam e om n + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁) := by
    intro x hx
    set w := IsConvexMeasureExistsPred76 p (primeDef_26 p (sl ∘ ν) G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν)) x with hw
    let v : Fin k → OnePoint (ZMod p) := fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
    have h_mem_hyp_1784 : ∀ j, primeDef_26 p (sl ∘ ν) G (x j) = linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (v j) := fun j => rfl
    have h_inj_hyp_140 : Function.Injective v := fun i j hij => hx.1 (by simp only [Function.comp_apply, h_mem_hyp_1784, hij])
    have hsum : ∑ j, zmodDef_26 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e om F.T.β.η (primeDef_26 p (sl ∘ ν) G (x j)) w =
        ∑ u ∈ zmodPrimeDef_16 p (sl ∘ ν) G x, (ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p u)
          (t.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 u) w - t * tensorLiouvilleDef_126 F.T.β.η w) := by
      rw [zmodPrimeDef_16, Finset.sum_image (fun i _ j _ h => h_inj_hyp_140 h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zmodDef_26, h_mem_hyp_1784, Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective (v j)]
    have hN : (zmodPrimeDef_16 p (sl ∘ ν) G x).card = k := by
      rw [zmodPrimeDef_16, Finset.card_image_of_injective _ h_inj_hyp_140]
      simp
    have hNN : Disjoint (zmodPrimeDef_16 p (sl ∘ ν) G x) (IsZmodPrimeLePred N') := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨c, hc, hcb, -⟩ := hx.2 j
      have hvc : v j = (c : OnePoint (ZMod p)) := (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective hc
      obtain ⟨c', hc', h_step_hyp_61320⟩ := Finset.mem_image.1 hu'
      have : c' = c := OnePoint.coe_injective (h_step_hyp_61320.trans hvc)
      exact hcb (this ▸ hc')
    have hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ zmodPrimeDef_16 p (sl ∘ ν) G x := by
      simp [zmodPrimeDef_16]
    have h_eq_hyp_7792 : w.ConvexMeasureNs310 := (convex_measure_eq_lem_3984 p _ _).fin
    have hE := submodule_le_of_witt_lem PolynomialRingsNs2078 F.hw hy F.deriv_norm_eventually_lem F.T hN hNN hinf h_le_hyp_13774 h_step_hyp_47798 h_sqrt_le_hyp_62 h_sqrt_hyp_18 w h_eq_hyp_7792
    rw [hsum]
    exact hE
  have hR := convex_measure_prop_lem_182 (primeDef_26 p (sl ∘ ν) G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν)) (IsAbsZmodPrimeExistsPred p N') k
    (zmodDef_26 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e om F.T.β.η) (ℓ := 8 * t * M ^ 2) (val_fld_2370 := 13 * t * M ^ 2)
    (ε := 10 ^ 4 * t * lam * M ^ 4 * (δ + ζ)) (convex_measure_le_lem_1794 F) (convex_measure_le_lem_1552 F) (by positivity)
    (by have := F.prop_fld_1244; have := F.prop_fld_972; positivity) (fun w hw A' hA' => convex_measure_le_lem_546 F w hw A' hA')
  have hE := log_le_lem_198 F
  have key := convex_measure_le_lem_564 (fun x => IsInjMemPred4 (primeDef_26 p (sl ∘ ν) G) (IsAbsZmodPrimeExistsPred p N') x)
    (fun x => norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p (primeDef_26 p (sl ∘ ν) G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν)) x) ^ 2)
    (fun x => (∑ j, zmodDef_26 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e om F.T.β.η (primeDef_26 p (sl ∘ ν) G (x j))
          (IsConvexMeasureExistsPred76 p (primeDef_26 p (sl ∘ ν) G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν)) x)) -
          (IsConvexMeasureExistsPred76 p (primeDef_26 p (sl ∘ ν) G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν)) x).matrix_linear_le_lem_12)
    (fun x => sumIntegralZmodDef (zmodPrimeDef_16 p (sl ∘ ν) G x) t lam e om n)
    (lam ^ 2 * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om)))
    (10 * lam ^ 2 * (32 * M ^ 3) * ε₁) _ _ (by positivity) matrix_linear_exists_lem_288 hR hE
  refine key.trans ?_
  have := convex_measure_le_lem_4286 prop_fld_1940 core_arithmetic_eq_lem_1284 hy.log_abs_sum_mem_lem_4 hM1 F.prop_fld_1244 F.prop_fld_972 h_sqrt_le_hyp_62 h_le_hyp_2150 F.hnp hρ
  calc _ = 2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
        8 * t * M ^ 2 * (13 * t * M ^ 2))) + 1 / 2 * (n * Real.log p) * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) +
        10 * lam ^ 2 * (32 * M ^ 3) * ε₁ := by ring
    _ ≤ _ := this

end AnalyticZeroFree.Field.Quantitative.GeneralPosition

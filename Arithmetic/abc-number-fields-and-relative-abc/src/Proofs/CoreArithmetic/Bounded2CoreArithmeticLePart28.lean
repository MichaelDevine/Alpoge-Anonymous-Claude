import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

variable {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}

private theorem core_arithmetic_le_lem_5134 (h : L.WittSubspaceNs36) : (2 : ℝ) ≤ L.U := by
  have h_le_hyp_11280 : (100 : ℝ) ≤ L.U := by exact_mod_cast h.combinatorics_graph_le_lem_2790.1
  linarith

private theorem core_arithmetic_le_lem_6238 (h : L.WittSubspaceNs36) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (core_arithmetic_le_lem_5134 h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (core_arithmetic_le_lem_5134 h)) hk.ne')

private theorem convex_measure_le_lem_26 (h : L.WittSubspaceNs36) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (core_arithmetic_le_lem_5134 h))

private theorem convex_measure_eventually_lem_86 (h : L.WittSubspaceNs36) : (1 : ℝ) ≤ L.S.lam := (convex_measure_le_lem_26 h 30).trans h.lam.1

private theorem core_arithmetic_le_lem_218 (h : L.WittSubspaceNs36) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem core_arithmetic_le_lem_2256 (h : L.WittSubspaceNs36) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (core_arithmetic_le_lem_218 h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem combinatorics_graph_le_lem_232 (h : L.WittSubspaceNs36) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (core_arithmetic_le_lem_218 h)

private theorem core_arithmetic_le_lem_5126 (h : L.WittSubspaceNs36) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (core_arithmetic_le_lem_218 h)) (convex_measure_le_lem_26 h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (core_arithmetic_le_lem_2256 h) (Nat.cast_nonneg _)
    _ = L.top := by rw [CoreArithmeticGeneratorsNs.top]; ring

private theorem core_arithmetic_prop_lem_1706 (h : L.WittSubspaceNs36) {y : A.M.F} {E : ℝ} (hy : A.ConvexMeasureNs4 L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.AbelianHeightsNs112 y := by
  obtain ⟨fin, convexMeasureDef_462, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.CombinatoricsGraphNs470 :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.combinatorics_graph_le_lem_2790.1]) 15)).trans h.low.1
  have h_eq_hyp_8532 : 2 * L.top ≤ L.S.AbelianHeightsNs490 :=
    (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_6238 h (by norm_num : 0 < 16)) (combinatorics_graph_le_lem_232 h)).trans
      h.low.2.1
  exact ⟨fin, ConvexMeasureNs2026.ConvexMeasureNs836.mono convexMeasureDef_462 hρ, hD.trans (hE.trans h_eq_hyp_8532)⟩

private theorem abs_le_lem_1648 (h : L.WittSubspaceNs36) : L.S.coreArithmeticDef_2634 ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (core_arithmetic_le_lem_2256 h)
  have hR : (1 : ℝ) ≤ L.S.CombinatoricsGraphNs470 := by exact_mod_cast L.S.one_le
  have h_lt_hyp_20 : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [core_arithmetic_le_lem_5134 h]) 3
  have hsq : (L.S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h_step_hyp_31818 : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := core_arithmetic_le_lem_6238 h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this h_lt_hyp_20.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3 := by positivity
  have matrix_eq_zero_lem_168 : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (core_arithmetic_le_lem_218 h) (one_le_pow₀ (convex_measure_eventually_lem_86 h))
  rw [CoreArithmeticGeneratorsNs.h, le_div_iff₀ h_lt_hyp_20, CoreArithmeticNs106.coreArithmeticDef_2634]
  calc 2 * L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h_step_hyp_31818 hc₀
    _ ≤ L.J := h.matrix_linear_le_lem_536
    _ ≤ _ := matrix_eq_zero_lem_168

private theorem artin_galois_le_lem_1308 (h : L.WittSubspaceNs36) : L.S.mvpoly_poly_eq_lem_4 ≤ L.ε / 2 := by
  have h_step_hyp_4640 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [core_arithmetic_le_lem_5134 h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [CoreArithmeticGeneratorsNs.ε, le_div_iff₀ h_step_hyp_4640]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_6238 h (by norm_num)) h_step_hyp_4640.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem core_arithmetic_le_lem_5932 (h : L.WittSubspaceNs36) (h0 : 0 ≤ L.S.coreArithmeticDef_1400) : L.S.coreArithmeticDef_1400 ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (convex_measure_le_lem_26 h 15)).trans h.coreArithmeticDef_1400.1

private theorem exp_le_lem_414 (h : L.WittSubspaceNs36) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.artinGaloisDef_1300 - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.artinGaloisDef_1300 - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (core_arithmetic_le_lem_6238 h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.normDef_24.2.2.1

private theorem exp_le_lem_156 (h : L.WittSubspaceNs36) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (exp_le_lem_414 h hk)
  have : 0 ≤ (n : ℝ) * L.S.artinGaloisDef_1300 := mul_nonneg (Nat.cast_nonneg _) h.normDef_24.2.2.2.1
  linarith

theorem core_arithmetic_eq_lem_23096 : IsCoreArithmeticEqPred2830 := by
  intro val_fld_2900 transfer val_fld_3296 val_fld_3450 finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z IsConvexMeasureExistsPred82
  have K := val_fld_2900 L.S
  have h_step_hyp_50106 : ConvexMeasureNs2086 (Z ∘ Sum.inl) z 0 := Arithmetic2.E.core_arithmetic_eq_lem_19060.1 Z _ 0 IsConvexMeasureExistsPred82 .inl
  have h_step_hyp_40640 : ConvexMeasureNs2086 (Z ∘ Sum.inr) z' 0 := Arithmetic2.E.core_arithmetic_eq_lem_19060.1 Z _ 0 IsConvexMeasureExistsPred82 .inr
  obtain ⟨y₁, obj₁, h_step_hyp_62386⟩ := lift _ h_step_hyp_50106
  obtain ⟨y₂, obj₂, h_step_hyp_49524⟩ := lift' _ h_step_hyp_40640
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.card_le_of_mvpoly_poly_lem_20
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.card_le_of_mvpoly_poly_lem_20
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.card_le_of_mvpoly_poly_lem_20
  have ht := ok.ht
  have h_step_hyp_29392 : L.S.AbelianHeightsNs112 y₁ := core_arithmetic_prop_lem_1706 hL obj₁ (by linarith [core_arithmetic_le_lem_5126 hL hc₁])
  have h_step_hyp_47142 : L.S.AbelianHeightsNs112 y₂ := core_arithmetic_prop_lem_1706 hL obj₂ (by linarith [core_arithmetic_le_lem_5126 hL hc₂])
  obtain ⟨h_step_hyp_21284, h_step_hyp_46846, h_step_hyp_39572⟩ := transfer L.S y₁ y₂ h_step_hyp_29392 h_step_hyp_47142
  have rep : L.S.MatrixLinearCommNs Z (absDef_190 w w') (absDef_178 a a') (y₁ ⊞₂ y₂)
      (c * L.ε + c' * L.ε + L.S.mvpoly_poly_eq_lem_4) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.coreArithmeticDef_1400) := by
    refine K.mono (K.and (K.and h_step_hyp_62386 h_step_hyp_49524) h_step_hyp_39572) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := val_fld_3450 L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => IsConvexMeasureExistsPred82.1 _) (fun α => IsConvexMeasureExistsPred82.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, sum_ne_zero_of_abs_lem⟩ := r
    refine ⟨fr, fun E hE => sum_ne_zero_of_abs_lem E ?_⟩
    obtain ⟨u, combinatorics_graph_eq_lem_5482⟩ := hE
    exact ⟨u, combinatorics_graph_eq_lem_5482.trans (by linarith [hL.normDef_24.1])⟩
  have lin_indep_exists_lem : L.S.ConvexMeasureNs1988 Z L.π := by
    intro P hP
    obtain ⟨E, u, combinatorics_graph_eq_lem_5482⟩ := (val_fld_3296 Z _ L.x IsConvexMeasureExistsPred82).1 L.S ok.matrix_linear_mem_of_mvpoly_poly_lem_134 P hP
    exact ⟨E, u, combinatorics_graph_eq_lem_5482.trans (exp_le_lem_414 hL ok.card)⟩
  obtain ⟨g, hg⟩ := (val_fld_3296 Z _ L.x IsConvexMeasureExistsPred82).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : matrix_linear_exists_lem_20 (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [matrix_linear_exists_lem_20]
  rw [e] at hg
  have off : MatrixLinearNs2764 (convexMeasureDef_90 g (matrix_linear_exists_lem_20 id Z)) Z L.π := le_trans hg (exp_le_lem_156 hL ok.card)
  have h_prod_le_hyp_10 : A.D (y₁ ⊞₂ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [abs_le_lem_1648 hL]
  obtain ⟨integrable_eq_fld_4, -, -⟩ := obj₁
  obtain ⟨integrable_eq_fld_2, -, -⟩ := obj₂
  obtain ⟨y, h_step_hyp_58932, h_step_hyp_6326⟩ := finish L hL Z Z id (absDef_190 w w') (absDef_190 w w')
    (absDef_178 a a') (y₁ ⊞₂ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.mvpoly_poly_eq_lem_4) (c * L.μ₁ + c' * L.μ₁ + L.S.coreArithmeticDef_1400)
    one_pos (integrable_eq_fld_4.box integrable_eq_fld_2) h_prod_le_hyp_10 (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) lin_indep_exists_lem IsConvexMeasureExistsPred82.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, h_step_hyp_58932, K.mono h_step_hyp_6326 (by push_cast; linarith [core_arithmetic_le_lem_5932 hL h_step_hyp_46846]) fun P _ hq => ?_⟩
  obtain ⟨fr, sum_ne_zero_of_abs_lem⟩ := hq
  exact ⟨fr, fun E hE => (sum_ne_zero_of_abs_lem E hE).trans (by push_cast; linarith [artin_galois_le_lem_1308 hL])⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 CoreArithmeticNs822)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CoreArithmeticNs1082

variable {𝒜 : Type}

def coreArithmeticDef_294 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem core_arithmetic_eq_lem_2514 (u : ℕ) : CoreArithmeticEvalNs (coreArithmeticDef_294 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [coreArithmeticDef_294, Pi.add_apply]
    ring
  · funext α
    simp [coreArithmeticDef_294]

theorem core_arithmetic_eq_lem_8212 [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    IsCoreArithmeticPropPred62 (coreArithmeticDef_294 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨core_arithmetic_eq_lem_2514 u, fun _ v => ?_⟩
  simp only [sum_eq_lem_32, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, coreArithmeticDef_294,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem core_arithmetic_prop_lem_1916 {β : Type} [Fintype β] {V : β → convexMeasureDef_52} {w : β → ℝ} {I : Finset CombinatoricsGraphNs16}
    (h : CoreArithmeticNs822 V w I) : ConvexMeasureNs2086 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, abs_eq_zero_lem_432])⟩

end CoreArithmeticNs1082

open CoreArithmeticNs1082 in
theorem core_arithmetic_eq_lem_19100 : IsCoreArithmeticEqPred200 := by
  intro val_fld_2900 val_fld_6316 val_fld_3296 val_fld_4566 finish A n L hL 𝒜 _ _ z z₁ w a u D c h_step_hyp_7150 hu hz hlift
    Z IsConvexMeasureExistsPred82
  obtain ⟨-, -, -, -, -, -, -, convex_measure_eq_lem_940, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    convex_measure_eq_lem_6766, -, -, -, convex_measure_eq_lem_704⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have deriv_coeff_nat_deg_le_lem_6 : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast h_step_hyp_7150.card
  have matrix_linear_eq_lem_5150 : Real.exp (-L.x) ≤ Real.exp (n * L.S.artinGaloisDef_1300 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.normDef_24.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h_eq_hyp_2926 := hL.normDef_24.2.2.1
  have h_step_hyp_8424 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have val_fld_4070 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.artinGaloisDef_1300 - L.x)).le
  have h_step_hyp_47216 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) :=
          mul_le_mul h1 matrix_linear_eq_lem_5150 (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := h_eq_hyp_2926
  have h_step_hyp_60350 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π := by
    refine le_trans ?_ h_eq_hyp_2926
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have matrix_eq_zero_lem_168 : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold CoreArithmeticGeneratorsNs.h; positivity
  have hε : 0 ≤ L.ε := by unfold CoreArithmeticGeneratorsNs.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.coreArithmeticDef_1400.2.2.1
  obtain ⟨V, I, -, hV⟩ := convex_measure_eq_lem_940 (∅ : Finset CombinatoricsGraphNs16) z₂
  have hVc : ConvexMeasureNs2086 V z₂ 0 := core_arithmetic_prop_lem_1916 hV
  obtain ⟨y, hy, h_step_hyp_11284⟩ := hlift V hVc
  have prod_prop_lem := val_fld_4566 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
               (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : matrix_linear_exists_lem_20 (fun v α => v (.inl α) + u * v (.inr α)) V = matrix_linear_exists_lem_20 (coreArithmeticDef_294 u) V := rfl
  rw [happ] at prod_prop_lem
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_704 _ Z z _ 0 prod_prop_lem IsConvexMeasureExistsPred82
  have hoff : MatrixLinearNs2764 (convexMeasureDef_90 g (matrix_linear_exists_lem_20 (coreArithmeticDef_294 u) V)) Z L.π := by
    unfold MatrixLinearNs2764 at hg ⊢
    linarith
  have sumDef_588 : L.S.ConvexMeasureNs1988 V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (val_fld_3296 V z₂ L.x hVc).1 L.S h_step_hyp_7150.matrix_linear_mem_of_mvpoly_poly_lem_134 P hP
    exact ⟨E, convex_measure_eq_lem_6766 _ V E _ _ hE h_step_hyp_60350⟩
  have hrep : L.S.MatrixLinearCommNs V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (val_fld_2900 L.S).mono h_step_hyp_11284 le_rfl fun P hP hq => ?_
    exact (val_fld_6316 L.S P V _ a y _ _ hP hq).sum_ne_zero_of_abs_lem y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.normDef_24.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', h_step_hyp_13158⟩ :=
    finish L hL V Z (coreArithmeticDef_294 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep sumDef_588 (fun α => hVc.1 α) hoff (core_arithmetic_eq_lem_8212 u w)
    (by have := h_step_hyp_7150.card; rw [Fintype.card_sum] at this; omega) h_step_hyp_7150.sum
  refine ⟨y', hy', (val_fld_2900 L.S).mono h_step_hyp_13158 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (val_fld_6316 L.S P Z _ a y' _ _ hP hq).sum_ne_zero_of_abs_lem y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open NumberField Module Arithmetic2.WittSubspaceNs70

variable {F : Type} [Field F] [NumberField F]

private theorem discr_abs_le_lem_26 : 0 ≤ discrFinrankLogDef_4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem finrank_log_le_lem_46 : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ finrankLogDef_16 F := by
  have := discr_abs_le_lem_26 (F := F)
  unfold finrankLogDef_16
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem core_arithmetic_le_lem_1668 : 0 ≤ finrankLogDef_16 F :=
  le_trans (by positivity) (finrank_log_le_lem_46 (F := F))

private theorem abs_le_lem_928 (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem core_arithmetic_eq_lem_21908 {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem core_arithmetic_eq_zero_lem_56 : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [logHeightFinrankDef_2, h]

private theorem core_arithmetic_eq_zero_lem_582 : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [logHeightFinrankDef_2, h]

private theorem finrank_exp_le_lem_14 (x : 𝓞 F) : house (x : F) ≤ Real.exp (logHeightFinrankDef_2 x) := by
  rw [logHeightFinrankDef_2, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem core_arithmetic_le_of_finrank_lem {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : FinrankExpStruct2 F ω)
    (j : Fin (finrank ℚ F)) : logHeightFinrankDef_2 (ω j) ≤ finrankLogDef_16 F := by
  have hS : 1 ≤ finrankLogExpDef F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp discr_abs_le_lem_26
  calc logHeightFinrankDef_2 (ω j) ≤ Real.log (finrankLogExpDef F * Real.exp (discrFinrankLogDef_4 F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.inf_place_exp_le_lem_6 j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, finrankLogExpDef, Real.log_exp]
    _ ≤ finrankLogDef_16 F := by
        unfold finrankLogDef_16
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem core_arithmetic_eq_lem_10134 : IsCoreArithmeticEqPred2740 := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have core_arithmetic_exists_lem_828 : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := core_arithmetic_eq_lem_21908 (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), abs_le_lem_928 _ core_arithmetic_exists_lem_828, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact core_arithmetic_eq_zero_lem_56.trans_le core_arithmetic_le_lem_1668
      | some j => exact core_arithmetic_le_of_finrank_lem hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, core_arithmetic_eq_zero_lem_582]
      exact core_arithmetic_le_lem_1668
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (finrankLogDef_16 F + logHeightFinrankDef_2 x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : finrankLogExpDef F ≤ Real.exp (finrankLogDef_16 F) :=
            Real.exp_le_exp.2 finrank_log_le_lem_46
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ finrankLogExpDef F * house (x : F) := hω.abs_le_fld_16 x j
            _ ≤ Real.exp (finrankLogDef_16 F) * Real.exp (logHeightFinrankDef_2 x) :=
              mul_le_mul hS (finrank_exp_le_lem_14 x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (finrankLogDef_16 F + logHeightFinrankDef_2 x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

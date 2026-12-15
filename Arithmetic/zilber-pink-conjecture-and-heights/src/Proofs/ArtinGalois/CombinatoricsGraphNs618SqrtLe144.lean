module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPred10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart3
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618Ideal266
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic3750
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisGaloisPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

namespace ArtinGaloisNs2564

theorem sqrt_le_lem_144 {τ L L' : ℝ} (hτ : 0 ≤ τ) (h_finrank_le_hyp_46 : L ≤ L') : coreArithmeticDef_620 τ L ≤ coreArithmeticDef_620 τ L' := by
  unfold coreArithmeticDef_620
  apply Real.sqrt_le_sqrt
  linarith [mul_le_mul_of_nonneg_left h_finrank_le_hyp_46 hτ]

theorem artin_galois_le_lem_76 {T c D q Ω PolynomialRingsNs748 h : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ c) (h_card_hyp_30 : c ≤ T) (h_le_hyp_9978 : 1 ≤ PolynomialRingsNs748)
    (hh : T ^ 40 ≤ h) (hq : T ^ 3 * h * D * T ^ 41 ≤ q) (hD0 : 0 < D) (h_step_hyp_61992 : T ^ 50 * PolynomialRingsNs748 ≤ Ω)
    (h_step_hyp_12472 : Ω * T ^ 50 ≤ D) :
    10 * c ^ 5 * (T * D / q + T * (Ω + PolynomialRingsNs748) / D + PolynomialRingsNs748 / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_le_hyp_3688 : 0 < T ^ 45 := pow_pos val_fld_2864 45
  have h_eq_hyp_5498 : 0 < T ^ 40 := pow_pos val_fld_2864 40
  have h_le_hyp_7904 : 0 < T ^ 50 := pow_pos val_fld_2864 50
  have h_ne_zero_hyp_572 : 0 < Ω := lt_of_lt_of_le (by positivity) h_step_hyp_61992
  have polynomial_rings_eq_lem_1442 : 0 < q := lt_of_lt_of_le (by have : 0 < h := lt_of_lt_of_le h_eq_hyp_5498 hh; positivity) hq
  have e1 : T * D / q ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442, inv_mul_eq_div, le_div_iff₀ h_le_hyp_3688]
    have a : T * T ^ 45 ≤ T ^ 3 * h * T ^ 41 := by
      calc T * T ^ 45 = T ^ 46 := by ring
        _ ≤ T ^ 84 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
        _ = T ^ 3 * T ^ 40 * T ^ 41 := by ring
        _ ≤ T ^ 3 * h * T ^ 41 := by gcongr
    have b : T * D * T ^ 45 ≤ T ^ 3 * h * D * T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a hD0.le
      linarith [show T * D * T ^ 45 = T * T ^ 45 * D by ring, show T ^ 3 * h * D * T ^ 41 = T ^ 3 * h * T ^ 41 * D by ring]
    linarith
  have h_le_hyp_11016 : PolynomialRingsNs748 ≤ Ω := by
    have : PolynomialRingsNs748 ≤ T ^ 50 * PolynomialRingsNs748 := le_mul_of_one_le_left (by linarith) (one_le_pow₀ val_fld_5822)
    linarith
  have e2 : T * (Ω + PolynomialRingsNs748) / D ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ h_le_hyp_3688]
    have a : T * (Ω + PolynomialRingsNs748) * T ^ 45 ≤ 2 * Ω * T ^ 46 := by
      have := mul_le_mul_of_nonneg_right (show Ω + PolynomialRingsNs748 ≤ 2 * Ω by linarith) (pow_pos val_fld_2864 46).le
      linarith [show T * (Ω + PolynomialRingsNs748) * T ^ 45 = (Ω + PolynomialRingsNs748) * T ^ 46 by ring, show 2 * Ω * T ^ 46 = 2 * Ω * T ^ 46 by ring]
    have b : 2 * T ^ 46 ≤ T ^ 50 := by
      have : T ^ 50 = T ^ 4 * T ^ 46 := by ring
      have h4 : (2 : ℝ) ≤ T ^ 4 := by nlinarith [one_le_pow₀ (n := 3) val_fld_5822, pow_succ T 3]
      nlinarith [pow_pos val_fld_2864 46]
    have c := mul_le_mul_of_nonneg_left b h_ne_zero_hyp_572.le
    linarith [show Ω * (2 * T ^ 46) = 2 * Ω * T ^ 46 by ring]
  have matrix_linear_eq_lem_9940 : PolynomialRingsNs748 / Ω ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_hyp_572, inv_mul_eq_div, le_div_iff₀ h_le_hyp_3688]
    have : T ^ 45 ≤ T ^ 50 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    nlinarith
  have h_eq_hyp_3754 : c ^ 5 ≤ T ^ 5 := pow_le_pow_left₀ (by linarith) h_card_hyp_30 5
  have hs : 0 ≤ T * D / q + T * (Ω + PolynomialRingsNs748) / D + PolynomialRingsNs748 / Ω := by positivity
  have k : T ^ 5 * (T ^ 45)⁻¹ = (T ^ 40)⁻¹ := by
    field_simp
  calc 10 * c ^ 5 * (T * D / q + T * (Ω + PolynomialRingsNs748) / D + PolynomialRingsNs748 / Ω)
      ≤ 10 * T ^ 5 * (T * D / q + T * (Ω + PolynomialRingsNs748) / D + PolynomialRingsNs748 / Ω) := by gcongr
    _ ≤ 10 * T ^ 5 * (3 * (T ^ 45)⁻¹) := by gcongr; linarith
    _ = 30 * (T ^ 5 * (T ^ 45)⁻¹) := by ring
    _ = 30 * (T ^ 40)⁻¹ := by rw [k]

end ArtinGaloisNs2564

open ArtinGaloisNs2564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {convexMeasureDef_462 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → WittSubspaceNs8 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594}
  {p : CoreArithmeticNs226 L} {s : σ → ℝ} {cS : ℕ}

theorem core_arithmetic_prop_of_log_card_lem_24 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) (hc : w.artinGaloisDef_1328 ≤ sc.T)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (π : 𝓞 L) (h_step_hyp_33522 : p.1.ι π = 0) (nat_deg_lt_fld_2 : π ≠ 0) (h_step_hyp_41560 : NumberField.house (π : L) ≤ sc.T)
    (h_step_hyp_18410 : NumberField.house ((π : L)⁻¹) ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (h_step_hyp_36930 : 𝔫 ≠ ⊥) (h_ideal_le_hyp_16 : 𝔫 ≤ Ideal.span {π})
    (Ω : σ → ℕ) (h_step_hyp_14296 : ∀ α, 1 ≤ Ω α)
    (h_step_hyp_61992 : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α)
    (h_step_hyp_12472 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α)
    {h_eq_hyp_460 : σ → Type} [∀ α, Fintype (h_eq_hyp_460 α)] [∀ α, Nonempty (h_eq_hyp_460 α)] [∀ α, DecidableEq (h_eq_hyp_460 α)]
    (core_arithmetic_eq_lem_15176 : ∀ α, Real.log (Fintype.card (h_eq_hyp_460 α)) ≤ z)
    (X : towerBound → ∀ α, convexMeasureDef_696 w.D (q α)) (Rx : towerBound → ∀ α, h_eq_hyp_460 α) (G : towerBound → ST.CoreArithmeticNs2822)
    (Y₀ : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α)) (X'' : towerBound → ∀ α, convexMeasureDef_696 w.D (q α))
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (Y₀ ω α))) :
    (w.norm_iff_lem p).b (w.IsZmodEqPred2 J fun α ω => X ω α)
        ((w.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          artinGaloisDef_1214 ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.val_fld_3164.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * coreArithmeticDef_620 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.norm_iff_lem p).b (w.IsZmodEqPred2 J fun α ω => X ω α)
        ((w.norm_iff_lem p).nu_2 ((core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W
          (fun ω => (Ideal.Quotient.mk 𝔫 (w.artinGaloisDef_1058 convexMeasureDef_462 (fun o => X o α) ω), injDef_126 (Ω α) (X ω α), Rx ω α))) ⊞₂
          artinGaloisDef_1214 ST s₀ G)) := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  set b := w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462 with h_step_hyp_54758
  have hb : MatrixLinearBoxNs b w.artinGaloisDef_1328 := w.val_fld_6436.artin_galois_prop_of_galois_lem_18 convexMeasureDef_462
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set PolynomialRingsNs748 : ℝ := (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) with h_le_hyp_3060
  have h_le_hyp_9978 : 1 ≤ PolynomialRingsNs748 := by
    apply Real.one_le_rpow _ (by positivity)
    have : Ideal.absNorm 𝔫 ≠ 0 := fun h0 => h_step_hyp_36930 (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have val_fld_4958 : MatrixLinearNs1134 fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hU
  have hG : MatrixLinearNs1134 G := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hU
  have h_step_hyp_4644 : ∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298
      (((convex_measure_iff_lem_316 (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp val_fld_4958).1 α)
  let e : (∀ α, (convexMeasureDef_696 w.D (q α) × convexMeasureDef_696 w.D (ST.D α)) × h_eq_hyp_460 α) ≃
      (∀ α, convexMeasureDef_696 w.D (q α)) × (∀ α, convexMeasureDef_696 w.D (ST.D α) × h_eq_hyp_460 α) :=
    { toFun := fun f => (fun α => (f α).1.1 - zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (f α).1.2), fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (g.2 α).1), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have h_le_hyp_10292 : MatrixLinearNs1134 fun ω α => X ω α := by
    have h2 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 val_fld_4958 e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        mvpoly_poly_eq_lem_28 (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, mvpoly_poly_eq_lem_28, hX, b]
    rw [h3] at h2
    exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h2
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun ω => X ω α := fun α => ((convex_measure_iff_lem_316 (E := fun α ω => X ω α)).mp h_le_hyp_10292).1 α
  have h_exp_le_hyp_16 : ∀ α, ∃ (C : towerBound → ℕ) (Y' : towerBound → convexMeasureDef_696 w.D (ST.D α)),
      IsConvexMeasureEqPred184 C (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) ∧ Indep C (fun ω => X'' ω α) ∧
      IsConvexMeasureEqPred184 Y' (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α - zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (Y₀ ω α))) (fun ω => Y₀ ω α)) ∧
      IsConvexMeasureEqPred184 (fun ω => Y₀ ω α) (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α - zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (Y₀ ω α))) Y') ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α - zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (Y₀ ω α))) Y') ∧
      ∃ (f : convexMeasureDef_696 w.D (q α) × ℕ → ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × convexMeasureDef_696 w.D (ST.D α))
        (g : ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × convexMeasureDef_696 w.D (ST.D α) → convexMeasureDef_696 w.D (q α) × ℕ),
        card_abs_prod_le_lem (fun ω => f (X'' ω α, C ω) ≠ (idealDef_266 b 𝔫 (Ω α) (X'' ω α - zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (Y₀ ω α))), Y' ω)) ≤
          10 * w.artinGaloisDef_1328 ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + PolynomialRingsNs748) / ST.D α + PolynomialRingsNs748 / Ω α) ∧
        card_abs_prod_le_lem (fun ω => g (idealDef_266 b 𝔫 (Ω α) (X'' ω α - zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (Y₀ ω α))), Y' ω) ≠ (X'' ω α, C ω)) ≤
          10 * w.artinGaloisDef_1328 ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + PolynomialRingsNs748) / ST.D α + PolynomialRingsNs748 / Ω α) :=
    fun α => combinatorics_graph_prop_of_ideal_norm_ideal_lem hb nat_deg_lt_fld_2 h_step_hyp_36930 h_ideal_le_hyp_16 le_rfl h_le_hyp_9978 h_step_hyp_41560 h_step_hyp_18410 (h_step_hyp_14296 α) (h_step_hyp_4644 α)
  choose C Y' hCf h_step_hyp_44032 h_step_hyp_34908 h_step_hyp_2000 h_step_hyp_10006 cf cg hcf hcg using h_exp_le_hyp_16
  have hτ : ∀ α, 10 * w.artinGaloisDef_1328 ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + PolynomialRingsNs748) / ST.D α + PolynomialRingsNs748 / Ω α) ≤
      30 * (sc.T ^ 40)⁻¹ := fun α =>
    artin_galois_le_lem_76 hT hb.one_le hc h_le_hyp_9978
      ((pow_le_pow_right₀ val_fld_5822 (by norm_num : 40 ≤ 41)).trans (by exact_mod_cast ST.prop_fld_1688)) (ST.prop_fld_600 α) (Nat.cast_pos.mpr (NeZero.pos _)) (h_step_hyp_61992 α) (h_step_hyp_12472 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have h_le_hyp_8702 : 0 ≤ 30 * (sc.T ^ 40)⁻¹ := by positivity
  have h_mem_hyp_2086 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_lt_hyp_780 : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_step_hyp_14018 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.prop_fld_600 α
    have h_step_hyp_26740 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ val_fld_5822).trans ST.prop_fld_1688
    have a1 : (1 : ℝ) ≤ sc.T ^ 3 * ST.h * sc.T ^ 41 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ val_fld_5822) h_step_hyp_26740) (one_le_pow₀ val_fld_5822)
    have : (ST.D α : ℝ) ≤ sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a1 (h_lt_hyp_780 α).le
      linarith [show sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 = sc.T ^ 3 * ST.h * sc.T ^ 41 * ST.D α by ring]
    linarith
  have core_arithmetic_exists_lem_828 : 0 ≤ d := by positivity
  have h_log_le_hyp_608 : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have h_log_le_hyp_1188 : ∀ α, 0 ≤ Real.log (ST.D α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have diff_on_diff_exists_lem_8 : ∀ α, d * Real.log (q α) + d * Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (h_lt_hyp_780 α) (h_step_hyp_14018 α)
    have a' := mul_le_mul_of_nonneg_left a core_arithmetic_exists_lem_828
    linarith [hq α]
  let MvpolyPolyStruct214 : ∀ α, towerBound → (𝓞 L ⧸ 𝔫) × (w.D → ℕ) := fun α ω =>
    (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b (X ω α)), injDef_126 (Ω α) (X ω α))
  have hφ : ∀ α, dist (IsMvpolyPolyIdealEqZeroPred12 w.W (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (C α))) (IsMvpolyPolyIdealEqZeroPred12 w.W (mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (Y' α))) ≤
      2 * coreArithmeticDef_620 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have hcd := core_arithmetic_prop_of_ideal_lem_8 w.W b 𝔫 π (h_step_hyp_4644 α) (C α) (Y' α) (hCf α) (h_step_hyp_34908 α) hτ2 (cf α) (cg α)
      ((hcf α).trans (hτ α)) ((hcg α).trans (hτ α))
    have h_step_hyp_42608 : MvpolyPolyStruct214 α = fun ω => (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b (X'' ω α - zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (Y₀ ω α)))),
        injDef_126 (Ω α) (X'' ω α - zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (Y₀ ω α)))) := by
      funext ω; simp only [MvpolyPolyStruct214, hX, b]
    rw [h_step_hyp_42608]
    refine hcd.trans (mul_le_mul_of_nonneg_left (sqrt_le_lem_144 h_le_hyp_8702 (diff_on_diff_exists_lem_8 α)) (by norm_num))
  have h_step_hyp_8814 : w.IsZmodEqPred2 ST.val_fld_1388 (fun α ω => X ω α) = w.IsZmodEqPred2 J (fun α ω => X ω α) := by
    simp only [CombinatoricsGraphNs232.IsZmodEqPred2, ST.sum_eq_lem_1426]
  have h_step_hyp_38588 : w.IsZmodZmodEqPred12 J (fun _ => 1) (fun α ω => X ω α) = w.IsZmodEqPred2 J (fun α ω => X ω α) := by
    simp only [CombinatoricsGraphNs232.IsZmodZmodEqPred12, CombinatoricsGraphNs232.IsZmodEqPred2, one_smul]
  have hy0 : ConvexMeasureConeNs14 (w.IsZmodEqPred2 J (fun α ω => X ω α)) := h_step_hyp_38588 ▸ w.combinatorics_graph_eq_zero_of_zmod_lem_8 J (fun _ => 1) h_le_hyp_10292
  have hy : ConvexMeasureConeNs2 (fun ω α => X ω α) (w.IsZmodEqPred2 J (fun α ω => X ω α)) := h_step_hyp_38588 ▸ w.combinatorics_graph_eq_of_zmod_lem_94 J (fun _ => 1) h_le_hyp_10292
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    artin_galois_prop_of_log_card_lem_4 ST h_step_hyp_30200 hf hP hσ hs hs₀ h_eq_hyp_9780 hq hz (fun α ω => X ω α) h_le_hyp_10292
  have h_le_hyp_1724 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.val_fld_3164.e * sc.T := by
    rw [ST.e'']; positivity
  have prop_fld_290 : w.artinGaloisDef_1328 ≤ ST.val_fld_3164.T := by rw [ST.val_fld_3396.2.2.2.2]; linarith
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.val_fld_3164.e * sc.T) ≤
      tensorLiouvilleDef_126 (w.IsZmodEqPred2 J (fun α ω => X ω α)) (IsMvpolyPolyIdealEqZeroPred12 w.W (C α)) := by
    intro α
    have h_step_hyp_52250 : Loc (C α) := (h_step_hyp_4644 α).1.convex_measure_eq_lem_7476 (hCf α)
    have hH : H (C α) ≤ ST.val_fld_3164.T := by
      have a1 := log_card_sum_le_lem_82 (h_step_hyp_4644 α).1 (hCf α)
      have a2 := (h_step_hyp_4644 α).H
      rw [a2] at a1
      rw [ST.val_fld_3396.2.2.2.2]
      have a3 : Real.log (Fintype.card (convexMeasureDef_696 w.D (q α) × convexMeasureDef_696 w.D (ST.D α)) : ℝ) =
          d * Real.log (q α) + d * Real.log (ST.D α) := by
        simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
          Nat.cast_mul, Nat.cast_pow]
        rw [Real.log_mul (pow_ne_zero _ (h_mem_hyp_2086 α).ne') (pow_ne_zero _ (h_lt_hyp_780 α).ne'), Real.log_pow, Real.log_pow]
      have := diff_on_diff_exists_lem_8 α
      linarith
    have := w.card_le_lem_298 ST.val_fld_1388 prop_fld_290 (fun α ω => X ω α) h_step_hyp_7040 (C α) h_step_hyp_52250 hH
    rw [h_step_hyp_8814, ST.val_fld_3396.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (artin_galois_prop_lem_1414 ST s₀).2 G hG
  have hI : IsArtinGaloisEqPred1330 w.toConvexMeasureReductionNs := artin_galois_eq_lem_4758 w.toConvexMeasureReductionNs
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (Y₀ ω α)) :=
    fun α => funext fun ω => hX ω α
  have hXY : ∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact h_step_hyp_10006 α
  have h_step_hyp_13808 : ∀ α, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun ω => X ω α) (Y' α)) (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], h_step_hyp_34908 α ω ω' ?_⟩
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have h_step_hyp_12896 : ∀ α, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (mvpoly_poly_eq_lem_28 (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := h_step_hyp_2000 α ω ω' (by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (Y₀ ω α)) := by rw [hX]; abel
      _ = X ω' α + zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (Y₀ ω' α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; abel
  have h_le_hyp_11556 : ∀ α, IsConvexMeasureEqPred184 (MvpolyPolyStruct214 α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [MvpolyPolyStruct214] at h ⊢
    simp only [h]
  have key := combinatorics_graph_prop_of_prime_lem_8 hI p (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) C MvpolyPolyStruct214 G hU hCf h_step_hyp_44032 hXY h_step_hyp_13808 h_step_hyp_12896 h_le_hyp_11556 hφ hy0 hy h_le_hyp_1724 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have h_step_hyp_16344 : coreArithmeticDef_1216 w.W (fun α => mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W
        (fun ω => (Ideal.Quotient.mk 𝔫 (w.artinGaloisDef_1058 convexMeasureDef_462 (fun o => X o α) ω), injDef_126 (Ω α) (X ω α), Rx ω α)) := by
    unfold coreArithmeticDef_1216
    congr 1; funext α; congr 1
    exact convex_measure_eq_lem_5488 (fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, MvpolyPolyStruct214, Prod.mk.injEq, CombinatoricsGraphNs232.artinGaloisDef_1058, b] at h ⊢; tauto)
      (fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, MvpolyPolyStruct214, Prod.mk.injEq, CombinatoricsGraphNs232.artinGaloisDef_1058, b] at h ⊢; tauto)
  rw [h_step_hyp_16344] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * coreArithmeticDef_620 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ coreArithmeticDef_620 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right h_step_hyp_16176 hK
  linarith

end AnalyticZeroFree.Field.Quantitative

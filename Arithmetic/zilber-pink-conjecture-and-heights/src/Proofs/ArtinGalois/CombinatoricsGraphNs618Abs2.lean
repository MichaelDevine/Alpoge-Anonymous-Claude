module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLe100
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLe4
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois740
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart31
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618HostArtinGaloisEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

namespace ArtinGaloisNs1158

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_prop_lem_2 (h : ConvexMeasureReductionNs L) : ConvexMeasureConeNs22 {x : h.W.M.F | ConvexMeasureConeNs14 x} where
  zero := by
    have h0 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 h.W (fun _ : towerBound => ())) := convex_measure_eq_lem_3042 ⟨∅, fun _ _ _ => rfl⟩
    have := (h.toExt.convex_measure_prop_lem_88).2.2 0 _ h0
    rwa [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at this
  smul c x hx := (h.toExt.convex_measure_prop_lem_88).2.2 c x hx
  box x hx y hy := (h.toExt.convex_measure_prop_lem_88).2.1 x y hx hy

def IsConvexMeasureEqPred198 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {h_eq_hyp_460 : σ → Type}
  [∀ α, Fintype (h_eq_hyp_460 α)]

def coreArithmeticDef_646 (w : CombinatoricsGraphNs232 L) (convexMeasureDef_462 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (α : σ)
    (p : (∀ α, convexMeasureDef_696 w.D (q α)) × (∀ α, h_eq_hyp_460 α)) : (𝓞 L ⧸ 𝔫) × (w.D → ℕ) × h_eq_hyp_460 α :=
  (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (p.1 α)), injDef_126 (Ω α) (p.1 α), p.2 α)

theorem artin_galois_eq_of_ideal_lem_42 (w : CombinatoricsGraphNs232 L) (convexMeasureDef_462 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ)
    {E : towerBound → (∀ α, convexMeasureDef_696 w.D (q α)) × (∀ α, h_eq_hyp_460 α)} (hE : MatrixLinearNs1134 E) :
    CombinatoricsGraphNs454 fun α ω => coreArithmeticDef_646 w convexMeasureDef_462 𝔫 Ω α (E ω) := by
  have h1 : MatrixLinearNs1134 fun ω α => ((E ω).1 α, (E ω).2 α) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (IsConvexMeasureEqPred198 _ _)
  have h2 : CombinatoricsGraphNs454 fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((convex_measure_iff_lem_316 (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact core_arithmetic_eq_lem_23552 h2 fun α (p : convexMeasureDef_696 w.D (q α) × h_eq_hyp_460 α) =>
    (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) p.1), injDef_126 (Ω α) p.1, p.2)

theorem artin_galois_eq_of_ideal_lem_16 (w : CombinatoricsGraphNs232 L) (convexMeasureDef_462 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0) :
    ConvexMeasureStruct116 (fun E : towerBound → (∀ α, convexMeasureDef_696 w.D (q α)) × (∀ α, h_eq_hyp_460 α) =>
      coreArithmeticDef_1216 w.W (fun α ω => coreArithmeticDef_646 w convexMeasureDef_462 𝔫 Ω α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => coreArithmeticDef_646 w convexMeasureDef_462 𝔫 Ω α (E ω) := fun α => hE.1.comp (coreArithmeticDef_646 w convexMeasureDef_462 𝔫 Ω α)
    unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [smul_comm g (s α), convex_measure_eq_lem_5350 g (hL α)]
    rfl
  · exact (abs_prop_lem_2 w.toConvexMeasureReductionNs).core_arithmetic_prop_lem_1546 fun α _ =>
      (abs_prop_lem_2 w.toConvexMeasureReductionNs).smul _ _ (convex_measure_eq_lem_3042 (hE.1.comp (coreArithmeticDef_646 w convexMeasureDef_462 𝔫 Ω α)))

theorem artin_galois_eq_of_ideal_lem_50 (w : CombinatoricsGraphNs232 L) (convexMeasureDef_462 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0)
    {E : towerBound → (∀ α, convexMeasureDef_696 w.D (q α)) × (∀ α, h_eq_hyp_460 α)} (hE : MatrixLinearNs1134 E) :
    CoreArithmeticNs3832 w.toConvexMeasureReductionNs (coreArithmeticDef_1216 w.W (fun α ω => coreArithmeticDef_646 w convexMeasureDef_462 𝔫 Ω α (E ω)) s) :=
  artin_galois_prop_lem_1130 _ (artin_galois_eq_of_ideal_lem_42 w convexMeasureDef_462 𝔫 Ω hE) s

theorem core_arithmetic_eq_lem_4340 (w : CombinatoricsGraphNs232 L) {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : σ × ι → Type} {Z : ∀ k, towerBound → Γ k} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (u : σ × ι → w.W.M.F)
    (hu : ∀ k, ConvexMeasureConeNs14 (u k) ∧ ConvexMeasureConeNs2 (Z k) (u k)) :
    core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 Finset.univ fun i => core_arithmetic_prop_lem_1546 Finset.univ fun α => u (α, i) := by
  haveI : w.W.IsDense := w.toExt.artin_galois_eq_lem_1964
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 IsConvexMeasureExistsPred82 (x := u) hu
  exact core_arithmetic_eq_lem_7622 hK u hmem

theorem artin_galois_le_lem_1450 {N k A β T artinGaloisDef_1328 ε val_fld_2002 z δ ζ ϱ : ℝ}
    (hnum : N * k * β / (2 * T) + N * ((artinGaloisDef_1328 + 1) * (ε * √k) + δ) * ϱ +
      (√N * (ζ + ((artinGaloisDef_1328 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ ≤ N * k * (β / T + 400 * artinGaloisDef_1328 * ε * val_fld_2002 * √z)) :
    N * (A - k * (β / T) - k * (400 * artinGaloisDef_1328 * ε * val_fld_2002 * √z)) ≤
      N * (A - k * (β / (2 * T)) - ((artinGaloisDef_1328 + 1) * (ε * √k) + δ) * ϱ) -
        (√N * (ζ + ((artinGaloisDef_1328 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ := by
  linear_combination hnum

end ArtinGaloisNs1158

theorem artin_galois_prop_of_galois_lem_22 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : IsExpGaloisExistsPred L) :
    IsLogCardExistsPred4 L := by
  obtain ⟨c₀, h_le_hyp_1434⟩ := card_le_of_galois_lem L hH (wittSubspaceDef_454 hH)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g h_card_lt_hyp convexMeasureDef_462 σ _ _ h_step_hyp_59844 S h_finite_hyp_88 hi h_step_hyp_30200 q _ z hq hqz h_eq_hyp_6356 J R D ε h_eq_hyp_8388 hR1 h_eq_hyp_8782 h_le_hyp_8456 hε0 prop_fld_734 Ω h_step_hyp_14296
    h_step_hyp_31284 Ps h_step_hyp_62072 π 𝔫 hπ s val_fld_2002 hs h_step_hyp_40234 h_sqrt_card_eq_hyp_2 N h_step_hyp_44056 h_not_hyp_44 h_eq_hyp_460 _ _ _ h_le_hyp_2796 X Rx hU ν hνs h_lt_hyp_1986
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have h_le_hyp_5458 : 12 ≤ max c₀ 12 := le_max_right _ _
  have h_le_hyp_13692 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have val_fld_2864 : 0 ≤ sc.T := by linarith
  have h_step_hyp_45072 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ val_fld_5822
  have h_step_hyp_55652 : sc.T ^ max c₀ 12 ≤ g.β := h_card_lt_hyp.1.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans h_step_hyp_45072 h_step_hyp_55652
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans h_step_hyp_45072 h_step_hyp_44056
  have h_eq_hyp_562 : 1 ≤ N := by exact_mod_cast hN1
  have h_step_hyp_22862 : w.ArtinGaloisNs1530 c₀ sc g := CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w hc0 h_card_lt_hyp
  have h_ne_hyp_148 : 1 ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ≤ sc.T := le_trans (le_self_pow₀ h_ne_hyp_148 (by norm_num)) h_card_lt_hyp.2.2.2
  have h_lt_hyp_112 : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ val_fld_5822 hc0
  have h_le_hyp_10276 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_le_hyp_5008 hc0
  have polynomial_rings_eq_lem_1442 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left h_le_hyp_10276 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      exact le_trans h0 (Nat.cast_nonneg _)
  have h_step_hyp_61792 : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_lt_hyp_112 (Nat.cast_nonneg _)) (h_step_hyp_31284 α)
  have h_le_hyp_4430 : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 val_fld_5822
  have h_mem_hyp_2032 : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans h_le_hyp_13692 sc.polynomial_rings_le_lem_1844
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have val_fld_5668 : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_mem_hyp_2032)]
    exact h_mem_hyp_2032
  have h_le_hyp_5162 : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le h_le_hyp_4430 val_fld_5668
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := CoreArithmeticNs3442.tensor_liouville_le_lem_6 w h_eq_hyp_8388
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (Ext.IsRat.mvpoly_poly_eq_lem_20).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.IsZmodEqPred2 (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold CombinatoricsGraphNs232.IsZmodEqPred2
        rw [Finset.univ_eq_empty, disjoint_eq_zero_lem_2]
      rw [h0, dist_self]
      have h4 : 0 ≤ 4 * w.artinGaloisDef_1328 * (ε + 1 / sc.T) := by
        have : 0 ≤ 1 / sc.T := by positivity
        have : 0 ≤ ε + 1 / sc.T := by linarith
        positivity
      exact mul_nonneg h4 (Real.sqrt_nonneg _)
    · rw [galois_abs_exists_lem w.toConvexMeasureReductionNs ν]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have schemes_curves_mem_lem_272 : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have h_step_hyp_21172 : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg polynomial_rings_eq_lem_774)) (hqz α)
  have h_step_hyp_3350 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_44056
  set sM : CoreArithmeticNs226 L → ℝ := fun p => min (val_fld_2002 p) (g.β * sc.T) with h_step_hyp_19844
  have h_le_hyp_12292 : ∀ p, 0 ≤ sM p := fun p => le_min (h_sqrt_card_eq_hyp_2 p) (by linarith)
  have h_le_hyp_4842 : ∀ p, sM p ≤ g.β * sc.T := fun p => min_le_right _ _
  have h_le_hyp_2388 : ∀ α p, s α p ≤ sM p := by
    intro α p
    refine le_min (h_step_hyp_40234 α p) ?_
    rcases hs α p with h0 | h0
    · rw [h0]; linarith
    · exact h0.2
  let IsAbelianHeightsLtPred32 : (towerBound → ∀ α, convexMeasureDef_696 w.D (q α)) → w.W.M.F := fun E => w.IsZmodEqPred2 J fun α ω => E ω α
  let tt : CoreArithmeticNs226 L → (towerBound → (∀ α, convexMeasureDef_696 w.D (q α)) × (∀ α, h_eq_hyp_460 α)) → w.W.M.F := fun p E =>
    coreArithmeticDef_1216 w.W (fun α ω => ArtinGaloisNs1158.coreArithmeticDef_646 w convexMeasureDef_462 (𝔫 p) Ω α (E ω)) fun α => (s α p).toNNReal
  let γ : CoreArithmeticNs226 L → ℝ := fun p => ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α p) (p.1.P : ℕ) - g.β / (2 * sc.T))
  let ϱ : CoreArithmeticNs226 L → ℝ := fun p => 10 * sM p * Real.sqrt (k * z)
  have h_eq_hyp_322 : ∀ p : CoreArithmeticNs226 L, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (towerBound → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, MatrixLinearNs1134 G → ConvexMeasureConeNs14 (r G)) ∧ (p ∈ Ps → ∀ (E : towerBound → ∀ α, convexMeasureDef_696 w.D (q α))
        (E' : towerBound → ∀ α, h_eq_hyp_460 α) (G : towerBound → Θ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E E') G) →
        γ p ≤ (w.norm_iff_lem p).b (IsAbelianHeightsLtPred32 E) ((w.norm_iff_lem p).nu_2 (tt p (mvpoly_poly_eq_lem_28 E E') ⊞₂ r G)) ∧
        norm_integral_eq_of_measurable_lem (tt p (mvpoly_poly_eq_lem_28 E E') ⊞₂ r G) ≤ ϱ p ∧ norm_integral_eq_of_measurable_lem (r G) ≤ ϱ p) := by
    intro p
    by_cases hp : p ∈ Ps
    · obtain ⟨hι, nat_deg_lt_fld_2, h_step_hyp_26740, h_log_height_hyp, h_step_hyp_36930, h_ideal_le_hyp_16, hnorm⟩ := hπ p hp
      have hA1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) := by
        have coeff_ne_zero_of_val_lem : Ideal.absNorm (𝔫 p) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr coeff_ne_zero_of_val_lem
      have hrp : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
        Real.one_le_rpow hA1 (by positivity)
      have h_step_hyp_32686 : ∀ α, sc.T ^ c₀ * (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α :=
        fun α => le_trans (mul_le_mul_of_nonneg_right h_lt_hyp_112 (by positivity)) (hnorm α)
      have h_le_hyp_13504 : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α =>
        le_trans (le_mul_of_one_le_right (pow_nonneg val_fld_2864 _) hrp) (h_step_hyp_32686 α)
      obtain ⟨Θ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, r, hr, hr0, hm⟩ := h_le_hyp_1434 w sc g h_step_hyp_22862 convexMeasureDef_462 σ h_step_hyp_59844 S h_finite_hyp_88 hi h_step_hyp_30200 q z polynomial_rings_eq_lem_1442 hqz h_eq_hyp_6356 J Ω
        h_step_hyp_14296 h_le_hyp_13504 h_step_hyp_61792 p (h_step_hyp_62072 p hp) (π p) hι nat_deg_lt_fld_2 h_step_hyp_26740 h_log_height_hyp (𝔫 p) h_step_hyp_36930 h_ideal_le_hyp_16 h_step_hyp_32686 (fun α => s α p) (sM p)
        (fun α => hs α p) (fun α => h_le_hyp_2388 α p) (h_le_hyp_12292 p) (h_le_hyp_4842 p) h_eq_hyp_460 h_le_hyp_2796
      exact ⟨Θ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · exact ⟨PUnit, inferInstance, inferInstance, fun _ => 0, fun g' _ _ => convex_measure_eq_zero_lem_972 g',
        fun _ _ => (ArtinGaloisNs1158.abs_prop_lem_2 w.toConvexMeasureReductionNs).zero, fun h => absurd h hp⟩
  choose Θ h_step_hyp_48996 iN r hr hr0 hm using h_eq_hyp_322
  let _ : ∀ p, Fintype (Θ p) := h_step_hyp_48996
  have _ : ∀ p, Nonempty (Θ p) := iN
  let CombinatoricsGraphNs270 : Fin N → towerBound → ∀ α, convexMeasureDef_696 w.D (q α) := fun i ω α => X (α, i) ω
  let h_step_hyp_18274 : Fin N → towerBound → ∀ α, h_eq_hyp_460 α := fun i ω α => Rx (α, i) ω
  let coreArithmeticDef_782 : (∀ k : σ × Fin N, convexMeasureDef_696 w.D (q k.1) × h_eq_hyp_460 k.1) ≃
      (Fin N → (∀ α, convexMeasureDef_696 w.D (q α)) × (∀ α, h_eq_hyp_460 α)) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU coreArithmeticDef_782
  have h_step_hyp_25466 := (convex_measure_iff_lem_316 (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have h_step_hyp_7792 : ∀ k, MatrixLinearNs1134 (X k) := fun k => ((convex_measure_iff_lem_102 (E := X k) (E' := Rx k)).1 (h_step_hyp_25466.1 k)).1
  have h_eq_hyp_2426 : ∀ p ∈ Ps, ν.n p = (w.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => tt p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) := by
    intro p hp
    rw [h_lt_hyp_1986 p hp]
    congr 1
    refine ArtinGaloisNs1158.core_arithmetic_eq_lem_4340 w h_step_hyp_25466.2 _ fun k => ⟨?_, ?_⟩
    · exact (ArtinGaloisNs1158.abs_prop_lem_2 w.toConvexMeasureReductionNs).smul _ _ (convex_measure_eq_lem_3042 ((h_step_hyp_25466.1 k).1.comp
        fun pr : convexMeasureDef_696 w.D (q k.1) × h_eq_hyp_460 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) pr.1), injDef_126 (Ω k.1) pr.1, pr.2)))
    · refine (closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 ((h_step_hyp_25466.1 k).1.comp
        fun pr : convexMeasureDef_696 w.D (q k.1) × h_eq_hyp_460 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) pr.1), injDef_126 (Ω k.1) pr.1, pr.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have h_eq_hyp_3608 : w.IsZmodEqPred2 (fun k : σ × Fin N => J k.1) X = core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i) := by
    refine ArtinGaloisNs1158.core_arithmetic_eq_lem_4340 w h_step_hyp_25466.2 _ fun k => ⟨(J k.1).coreArithmeticDef_824 (X k) (h_step_hyp_7792 k), ?_⟩
    exact ((J k.1).fix (X k) (h_step_hyp_7792 k)).mono fun ω ω' e => congrArg Prod.fst e
  have h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32 := by
    intro g' E hE
    show g' • core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have h_ne_zero_hyp_1232 : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (IsAbelianHeightsLtPred32 E) := fun E hE =>
    (ArtinGaloisNs1158.abs_prop_lem_2 w.toConvexMeasureReductionNs).core_arithmetic_prop_lem_1546 fun α _ =>
      (J α).coreArithmeticDef_824 _ ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by
    have : (0 : ℝ) < N * sc.T ^ 5 := mul_pos (by linarith) (pow_pos (by linarith) _)
    positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (mul_pos (by linarith) (pow_pos (by linarith) _))]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ val_fld_5822
    nlinarith
  have prop_fld_972 : 0 ≤ 2 * √sc.T * k := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  obtain ⟨y, hy1, hy2, h_eq_hyp_7082⟩ := tendstoCardNcardDef w (artin_galois_eq_lem_4758 w.toConvexMeasureReductionNs) Θ Ps IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232 (R := R) (D := D)
    (ε' := ε * √k) (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1
    (fun E hE => h_eq_hyp_8388 (fun α ω => E ω α) hE) (fun E hE => card_le_lem_100 w sc convexMeasureDef_462 J (fun α ω => E ω α) hE) tt
    (fun p => ArtinGaloisNs1158.artin_galois_eq_of_ideal_lem_16 w convexMeasureDef_462 (𝔫 p) Ω _) (fun p E hE => ArtinGaloisNs1158.artin_galois_eq_of_ideal_lem_50 w convexMeasureDef_462 (𝔫 p) Ω _ hE)
    r hr hr0 γ ϱ (fun p hp E E' G hG => (hm p hp E E' G hG).1) (fun p hp E E' G hG => (hm p hp E E' G hG).2)
    h_eq_hyp_562 CombinatoricsGraphNs270 h_step_hyp_18274 hUs ν hνs h_eq_hyp_2426
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := log_le_of_exp_lem_8 (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) (artinGaloisDef_1328 := w.artinGaloisDef_1328) hN1 hR1 h_le_hyp_13692 h_ne_hyp_148 h_lt_hyp_1864 h_mem_hyp_2032 schemes_curves_mem_lem_272 hε0 rfl
  have h_le_hyp_2962 : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_le_hyp_4430 h_le_hyp_5458
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ h_le_hyp_5162 h_le_hyp_5458
  have hper : ∀ p ∈ Ps, w.galoisLogCardDef p * ((N : ℝ) * ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
      400 * w.artinGaloisDef_1328 * ε * val_fld_2002 p * Real.sqrt z)) ≤ w.galoisLogCardDef p * (N * (γ p - ((w.artinGaloisDef_1328 + 1) * (ε * √k) +
        1 / (N * sc.T ^ 5)) * ϱ p) - (√N * (2 * √sc.T * k + ((w.artinGaloisDef_1328 + 1) * (ε * √k) + 1 / (N * sc.T ^ 5))) +
          32 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ p) := by
    intro p _
    have hwt : 0 ≤ w.galoisLogCardDef p :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hnum := artin_galois_prop_lem_1710 (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (val_fld_2002 := val_fld_2002 p) (δ := 1 / (N * sc.T ^ 5)) (artinGaloisDef_1328 := w.artinGaloisDef_1328) h_le_hyp_13692 h_ne_hyp_148 h_lt_hyp_1864 schemes_curves_mem_lem_272 h_step_hyp_59844
      h_step_hyp_21172 h_eq_hyp_6356 hε0 prop_fld_734 h_step_hyp_3350 h_not_hyp_44 prop_fld_972 le_rfl (h_sqrt_card_eq_hyp_2 p) rfl
    have e1 : ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T - 400 * w.artinGaloisDef_1328 * ε * val_fld_2002 p * Real.sqrt z) =
        ∑ α, (S α).wittSubspaceDef_534 (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / sc.T) -
          k * (400 * w.artinGaloisDef_1328 * ε * val_fld_2002 p * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ p = ∑ α, (S α).wittSubspaceDef_534 (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have matrix_linear_eq_lem_9940 : ϱ p = 10 * min (val_fld_2002 p) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, matrix_linear_eq_lem_9940]
    exact mul_le_mul_of_nonneg_left (ArtinGaloisNs1158.artin_galois_le_lem_1450 hnum) hwt
  have hsum := Finset.sum_le_sum hper
  refine ⟨y, hy1.mono (m1.trans h_le_hyp_2962) (by linarith), ?_, ?_⟩
  · rw [h_eq_hyp_3608]
    exact hy2.trans val_fld_1812
  · have h_eq_hyp_5750 : (N : ℝ) * (D - ∑ p ∈ Ps, w.galoisLogCardDef p * ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α p) (p.1.P : ℕ) -
        g.β / sc.T - 400 * w.artinGaloisDef_1328 * ε * val_fld_2002 p * Real.sqrt z)) = N * D - ∑ p ∈ Ps, w.galoisLogCardDef p *
          ((N : ℝ) * ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
            400 * w.artinGaloisDef_1328 * ε * val_fld_2002 p * Real.sqrt z)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h_eq_hyp_5750]
    linarith

end AnalyticZeroFree.Field.Quantitative

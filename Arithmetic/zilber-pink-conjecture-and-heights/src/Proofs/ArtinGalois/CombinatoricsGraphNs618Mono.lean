module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisCardPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart17
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLe1180
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart60
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart80
public import Proofs.CoreArithmetic.ConvexMeasureNs1502CoreArithmetic680
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart15
public import Proofs.ArtinGalois.CombinatoricsGraphNs618HostArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois780
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
public import Proofs.MatrixLinear.CombinatoricsGraphNs104BijZmodEq
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart6
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs3016

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

def mono (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) (h : c' ≤ c) (h_mem_hyp_3552 : 1 ≤ g.β * sc.T) :
    ArtinGaloisNs2146 w sc g c' σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers :=
  { MatrixLinearNs2022 with
    prop_fld_1736 := fun γ => ⟨by
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 h
        have h2 := (MatrixLinearNs2022.prop_fld_1736 γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (AlgebraicNumbers γ), pow_nonneg (zero_le_one.trans h_mem_hyp_3552) c'], (MatrixLinearNs2022.prop_fld_1736 γ).2⟩
    val_fld_5894 := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.artin_galois_le_lem_1846]) h)
        (Nat.cast_nonneg _)).trans MatrixLinearNs2022.val_fld_5894.1, MatrixLinearNs2022.val_fld_5894.2⟩ }

def artinGaloisDef_1450 (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) (h : c' ≤ c) (h_mem_hyp_3552 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (CurveReduction : ArtinGaloisStruct100 (mono MatrixLinearNs2022 h h_mem_hyp_3552) F) : ArtinGaloisStruct100 MatrixLinearNs2022 F :=
  { CurveReduction with }

theorem convex_measure_eq_lem_6884 (W : ConvexMeasureNs210 L) (g : convexMeasureDef_312) (y : W.M.F) : norm_integral_eq_of_measurable_lem (g • y) = norm_integral_eq_of_measurable_lem y := by
  have h := ConvexMeasureNs210.convex_measure_eq_lem_6266 (A := W) g y y
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← ConvexMeasureNs210.convex_measure_eq_lem_14] at h
  exact (pow_left_inj₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

theorem artin_galois_prop_lem_1042 {g : CoreArithmeticNs2422} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν} {τ : L ≃ₐ[ℚ] L}
    {lo hi hi' : ℝ} (h : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi) (hh : hi ≤ hi') : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, hD⟩ := h
  exact ⟨A, B, h1, h2, h3, h4, fun i => ⟨(hD i).1, (hD i).2.1, (hD i).2.2.1, fun coeff_ne_zero_of_val_lem =>
    ⟨((hD i).2.2.2 coeff_ne_zero_of_val_lem).1, ((hD i).2.2.2 coeff_ne_zero_of_val_lem).2.trans hh⟩⟩⟩

end ArtinGaloisNs3016

set_option maxHeartbeats 800000 in
theorem ideal_prime_eq_zero_lem (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834), matrix_linear_eq_lem_3834 ≤ (sc.T ^ 5)⁻¹ →
      K.IsArtinGaloisPropPred120 AlgebraicNumbers a → (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 →
    ∀ X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun o γ => X γ o) → norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 ≤ val_fld_3224 ^ 6 →
    ∀ (x y : ν) (lo hi lam : ℝ), x ≠ y → σ ≠ 1 → val_fld_3224 ^ 39 ≤ g.β → IsArtinGaloisEqPred1026 (g := g) a x y σ lo hi → g.β ≤ lo →
      hi ≤ lam → 0 ≤ lam → K.SchemesCurvesNs40 (AlgebraicNumbers y) → (AlgebraicNumbers y : ℝ) * K.Γ ≤ AlgebraicNumbers x → (Fintype.card w.D : ℝ) * Real.log (AlgebraicNumbers x) ≤ val_fld_3224 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ α₀ : κ, pos α₀ = x → y ∉ Set.range pos →
    ∀ s : κ → ℝ≥0, (∀ α, (s α : ℝ) ≤ g.β * val_fld_3224) →
      (w.norm_iff_lem p).b (Λ.IsConvexMeasureExistsPred2 X) (artinGaloisDef_612 w p X pos s) ≤
        (w.norm_iff_lem p).b (Λ.IsConvexMeasureExistsPred2 X) (artinGaloisDef_612 w p X (Function.update pos α₀ y) s) +
          16 * Real.log (g.β * val_fld_3224 ^ 61) * lam + g.β * val_fld_3224 ^ (-50 : ℤ) := by

  obtain ⟨cs, hcs⟩ := artin_galois_prop_lem_780 hH
  refine ⟨max 1000 cs, le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ h_le_hyp_9256 hK hν X hX hΦ x y lo hi lam hxy hσ hβ h_mem_hyp_912
    hlo hhi val_fld_4140 h_step_hyp_57970 hQ h_log_hyp_64 pos hpos α₀ hα₀ hy s hs
  classical
  have h_le_hyp_8238 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have h_card_le_hyp_276 : cs ≤ c := le_trans (le_max_right _ _) hc
  have exp_eventually_lem_18 := K.exp_eventually_lem_18
  have h_le_hyp_8404 := K.prop_fld_1224
  have h_le_hyp_15374 : (1 : ℝ) ≤ val_fld_3224 := by linarith
  have h_step_hyp_26376 := K.T_eq
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_55652 : sc.T ^ c ≤ g.β := exp_eventually_lem_18.1.2.2.2.1
  have h_step_hyp_38728 : g.β⁻¹ ≤ sc.τ := exp_eventually_lem_18.1.1.2
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_det_hyp_82 : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.1 hX).1
  have hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X x) (X y)) := ConvexMeasureNs1502.core_arithmetic_prop_lem_680 X hX hxy
  have core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := (w.matrix_linear_eq_of_mvpoly_poly_lem 1).index_nonempty
    exact Fintype.card_pos
  have hP2 : 2 ≤ artinGaloisDef_310 p := p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ artinGaloisDef_310 p := by exact_mod_cast (by omega : 1 ≤ artinGaloisDef_310 p)
  have h_eq_hyp_4996 : (artinGaloisDef_310 p : ℝ) ^ Fintype.card w.D ≤ val_fld_3224 := K.abs_eq_zero_lem_264
  have h_step_hyp_50318 : (artinGaloisDef_310 p : ℝ) ≤ val_fld_3224 := (le_self_pow₀ hP1 (by omega)).trans h_eq_hyp_4996
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ val_fld_3224 := by
    have h1 : (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ Fintype.card w.D ≤ (artinGaloisDef_310 p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith
  have h_le_hyp_12074 : (g.β * val_fld_3224) ^ 3 ≤ (K.Γ : ℝ) := K.val_fld_6442
  obtain ⟨h_ne_zero_hyp_1830, h_step_hyp_46802, -, h_step_hyp_50376⟩ := h_step_hyp_57970
  have h_le_hyp_11336 : (K.Γ : ℝ) ^ 2 ≤ AlgebraicNumbers y := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h_ne_zero_hyp_1830) h_step_hyp_46802
  have h_le_hyp_14964 : g.β ≤ K.Γ := by
    have h1 : g.β ≤ g.β * val_fld_3224 := le_mul_of_one_le_right (by linarith) h_le_hyp_15374
    have h2 : g.β * val_fld_3224 ≤ (g.β * val_fld_3224) ^ 3 := le_self_pow₀ (by nlinarith) (by norm_num)
    linarith
  have h_norm_hyp_6 : (1 : ℝ) ≤ K.Γ := h_le_hyp_2972.trans h_le_hyp_14964
  have h_le_hyp_2768 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ h_norm_hyp_6 (by norm_num)
  have h_log_le_hyp_372 : Real.log g.β ≤ sc.T := by
    have hy1 : (1 : ℝ) ≤ AlgebraicNumbers y := by linarith
    have h1 : Real.log g.β ≤ Real.log (AlgebraicNumbers y) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (AlgebraicNumbers y) ≤ (Fintype.card w.D : ℝ) * Real.log (AlgebraicNumbers y) :=
      le_mul_of_one_le_left (Real.log_nonneg hy1) (by exact_mod_cast core_arithmetic_eq_lem_3242)
    have h3 : val_fld_3224 ≤ sc.T := by rw [h_step_hyp_26376]; exact le_self_pow₀ h_le_hyp_15374 (by norm_num)
    linarith
  have matrix_linear_eq_lem_12664 : (AlgebraicNumbers y : ℝ) * sc.T ^ c ≤ AlgebraicNumbers x := by
    have : (AlgebraicNumbers y : ℝ) * sc.T ^ c ≤ AlgebraicNumbers y * K.Γ := mul_le_mul_of_nonneg_left (h_step_hyp_55652.trans h_le_hyp_14964) (Nat.cast_nonneg _)
    linarith
  have h_step_hyp_38010 : artinGaloisDef_310 p ∣ AlgebraicNumbers y := by
    obtain ⟨k, hk⟩ := K.prop_fld_772
    have core_arithmetic_exists_lem_758 : k ≠ 0 := by
      rintro rfl
      have h1 : (K.Γ : ℝ) = 1 := by rw [hk]; simp
      have h2 : (100 : ℝ) ≤ g.β * val_fld_3224 := by nlinarith
      have h3 := pow_le_pow_left₀ (by norm_num) h2 3
      norm_num at h3
      linarith
    exact ((dvd_pow_self _ core_arithmetic_exists_lem_758).trans (hk ▸ dvd_pow_self _ two_ne_zero)).trans h_step_hyp_46802
  have h_eq_hyp_5570 : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ val_fld_5822)
  obtain ⟨MatrixLinearNs2022, h_step_hyp_56438⟩ := ArtinGaloisNs1150.artin_galois_prop_of_card_lem_92 K hcF (by omega) hK (by linarith) hX hxy matrix_linear_eq_lem_12664 σ le_rfl h_eq_hyp_5570
    (ArtinGaloisNs1150.artin_galois_le_lem_88 h_mem_hyp_912) (ArtinGaloisNs1150.convex_measure_ne_zero_lem_26 h_mem_hyp_912 val_fld_5822 hlo le_rfl (Or.inr rfl)) (ArtinGaloisNs1150.artin_galois_ne_lem_112 h_mem_hyp_912)
  have h_le_hyp_9562 := h_step_hyp_56438
  obtain ⟨h_sum_mem_hyp_134, h_step_hyp_29818, h_dvd_hyp_166, -, -, hSU, -, -⟩ := h_le_hyp_9562
  let CurveReduction : ArtinGaloisStruct100 MatrixLinearNs2022 ∅ := ArtinGaloisNs3016.artinGaloisDef_1450 MatrixLinearNs2022 h_card_le_hyp_276 h_le_hyp_5008
    (hcs w sc g (CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w h_card_le_hyp_276 exp_eventually_lem_18) _ Unit _ _ _ _ (ArtinGaloisNs3016.mono MatrixLinearNs2022 h_card_le_hyp_276 h_le_hyp_5008) ∅ (by simp)).some
  choose G val_fld_2938 val_fld_4718 val_fld_4290 using fun u : ℤ => ArtinGaloisNs2788.artin_galois_ne_lem_122 w X hX hxy u
  let sh : ℤ → towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers x) := fun u => w.zmodDef_188 1 (X x) (fun o => (u : 𝓞 L) * w.artinGaloisDef_1058 1 (X y) o)
  let h_step_hyp_15692 : ℤ → ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ) := fun u => Function.update X x (sh u)
  have hGX : ∀ u γ, convex_measure_eq_lem_1760 (G u) (X γ) = h_step_hyp_15692 u γ := by
    intro u γ
    by_cases h : γ = x
    · cases h; simp [h_step_hyp_15692, sh, val_fld_2938 u]
    · simp [h_step_hyp_15692, Function.update_of_ne h, (val_fld_4290 u γ h).1]
  have hxs : ∀ u, G u • Λ.IsConvexMeasureExistsPred2 X = Λ.IsConvexMeasureExistsPred2 (h_step_hyp_15692 u) := fun u => ArtinGaloisNs2788.matrix_linear_exists_lem_1284 Λ X (h_step_hyp_15692 u) h_det_hyp_82 (G u) (hGX u)
  let xs : ℕ → w.W.M.F := fun u => Λ.IsConvexMeasureExistsPred2 (h_step_hyp_15692 u)
  have h_step_hyp_56906 : norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ≤ val_fld_3224 ^ 3 := by
    have core_arithmetic_eq_lem_23628 : norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 ≤ (val_fld_3224 ^ 3) ^ 2 := by rw [← pow_mul]; exact hΦ
    exact (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 core_arithmetic_eq_lem_23628
  have hxn : ∀ u, norm_integral_eq_of_measurable_lem (xs u) ≤ val_fld_3224 ^ 3 := fun u => by
    show norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 (h_step_hyp_15692 u)) ≤ _
    rw [← hxs u, ArtinGaloisNs3016.convex_measure_eq_lem_6884]; exact h_step_hyp_56906
  have hunif : ∀ u, MatrixLinearNs1134 (sh u) := fun u => by show MatrixLinearNs1134 (w.zmodDef_188 1 (X x) _); rw [← val_fld_2938 u]; exact (h_det_hyp_82 x).convex_measure_eq_lem_1760 _
  have h_step_hyp_13324 : ∀ u : ℕ, MatrixLinearNs2022.τ • ((u : ℤ) : 𝓞 L) = ((u : ℤ) : 𝓞 L) := fun u =>
    map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) MatrixLinearNs2022.τ) (u : ℤ)
  have h_step_hyp_26934 : ∀ u : ℕ, (u : ℝ) ≤ 8 * artinGaloisDef_310 p * g.β * sc.T ^ 2 →
      dist (((CurveReduction.k : ℝ≥0))⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((u : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254) (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • xs u) ≤
        g.β / sc.T ^ 9 := by
    intro u hu
    have hoff : ∀ v, MatrixLinearNs2022.τ • ((u : ℤ) : 𝓞 L) ≠ ((CurveReduction.cN v : ℤ) : 𝓞 L) := by
      intro v; rw [h_step_hyp_13324]; intro h
      have h1 := (CurveReduction.prop_fld_1922 v).2
      have h' : (u : ℤ) = CurveReduction.cN v := by exact_mod_cast h
      omega
    have hh : Real.log (1 + NumberField.house ((((u : ℤ) : 𝓞 L)) : L)) ≤ sc.T ^ 2 := by
      have e : ((((u : ℤ) : 𝓞 L)) : L) = ((u : ℤ) : L) := by simp
      rw [e, NumberField.house_intCast]
      simpa using CoreArithmeticNs1038.log_le_lem_1452 h_le_hyp_8404 h_step_hyp_26376 h_le_hyp_2972 h_log_le_hyp_372 hP1 h_step_hyp_50318 (Nat.cast_nonneg u) hu
    have hpr : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (sh u) o ≠ MatrixLinearNs2022.V none o + ((u : ℤ) : 𝓞 L) * MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o) ≤
        sc.τ / 4 := by
      have e : (fun o => w.artinGaloisDef_1058 1 (sh u) o ≠ MatrixLinearNs2022.V none o + ((u : ℤ) : 𝓞 L) * MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o) =
          (fun o => w.artinGaloisDef_1058 1 (sh u) o ≠ w.artinGaloisDef_1058 1 (X x) o + ((u : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 1 (X y) o) := by
        have h_step_hyp_36072 : MatrixLinearNs2022.V none = w.artinGaloisDef_1058 1 (X x) := by rw [← h_dvd_hyp_166]; rfl
        have h_step_hyp_21082 : MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) = w.artinGaloisDef_1058 1 (X y) := by rw [← hSU]; rfl
        rw [h_step_hyp_36072, h_step_hyp_21082]
      rw [e]
      refine (ArtinGaloisNs2788.card_ne_lem_22 w hXY (u : ℤ)).trans ?_
      have := (CoreArithmeticNs1038.core_arithmetic_le_lem_3886 h_le_hyp_8404 h_step_hyp_26376 h_le_hyp_8238 h_step_hyp_55652 h_step_hyp_38728 (by positivity) h_step_hyp_60940 hP1 h_step_hyp_50318 (Nat.cast_nonneg u) hu h_le_hyp_12074
        (Nat.cast_nonneg _) hQ).1
      simpa using this
    have h := CurveReduction.prop_fld_1014 ((u : ℤ) : 𝓞 L) hoff hh (w.artinGaloisDef_1058 1 (sh u)) ((hunif u).1.comp (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1))) hpr (xs u)
      (ArtinGaloisNs1150.artin_galois_eq_lem_5472 K hK hX h_step_hyp_56438 Λ (sh u) (hunif u))
    have e2 : (((MatrixLinearNs2022.τ • ((u : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((u : 𝓞 L) : L) := by rw [h_step_hyp_13324]; simp
    rw [e2] at h
    exact h
  have hN1 : 1 ≤ artinGaloisDef_310 p ^ Fintype.card w.D := Nat.one_le_pow _ _ (by omega)
  have hrange : ∀ f : towerBound → PrimeZmodPrimeStruct p.1.P, (∀ o, f o ∈ Set.range p.1.ι) →
      (Set.range f).ncard ≤ artinGaloisDef_310 p ^ Fintype.card w.D := ArtinGaloisNs2788.card_ncard_le_lem_8 w p
  have h_log_le_hyp_632 : Real.log ((artinGaloisDef_310 p ^ Fintype.card w.D : ℕ) : ℝ) ≤ val_fld_3224 := by
    have h1 : Real.log ((artinGaloisDef_310 p ^ Fintype.card w.D : ℕ) : ℝ) ≤ Real.log val_fld_3224 :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < artinGaloisDef_310 p ^ Fintype.card w.D)) (by push_cast; exact h_eq_hyp_4996)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < val_fld_3224 by linarith)
    linarith
  set z := coreArithmeticDef_1216 w.W (fun α => artinGaloisDef_854 p (X (pos α))) s with h_step_hyp_18292
  have h_step_hyp_8818 : CoreArithmeticNs3832 w.toConvexMeasureReductionNs z := ArtinGaloisNs2530.artin_galois_eq_of_inj_lem_8 w p X hX pos hpos s
  have h_mem_hyp_3560 : norm_integral_eq_of_measurable_lem z ≤ g.β * val_fld_3224 ^ 3 := by
    have h := ArtinGaloisNs3064.log_sqrt_le_of_ncard_lem (h := w.toConvexMeasureReductionNs) (fun α => artinGaloisDef_854 p (X (pos α)))
      (fun α => (h_det_hyp_82 _).1.comp (fun v => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v))) hN1 (fun α => hrange _ fun o => ⟨_, rfl⟩) s
    have hsq : Real.sqrt (Real.log ((artinGaloisDef_310 p ^ Fintype.card w.D : ℕ) : ℝ)) ≤ val_fld_3224 := by
      have h1 : Real.log ((artinGaloisDef_310 p ^ Fintype.card w.D : ℕ) : ℝ) ≤ val_fld_3224 ^ 2 := h_log_le_hyp_632.trans (by nlinarith)
      calc Real.sqrt _ ≤ Real.sqrt (val_fld_3224 ^ 2) := Real.sqrt_le_sqrt h1
        _ = val_fld_3224 := Real.sqrt_sq (by linarith)
    have hsum : ∑ α, (s α : ℝ) * Real.sqrt (Real.log ((artinGaloisDef_310 p ^ Fintype.card w.D : ℕ) : ℝ)) ≤
        ∑ _α : κ, g.β * val_fld_3224 * val_fld_3224 :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) hsq (Real.sqrt_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ val_fld_3224 := K.card
    calc norm_integral_eq_of_measurable_lem z ≤ _ := h
      _ ≤ _ := hsum
      _ ≤ val_fld_3224 * (g.β * val_fld_3224 * val_fld_3224) := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = g.β * val_fld_3224 ^ 3 := by ring
  obtain ⟨u₀, u₁, h_step_hyp_31688, h_step_hyp_2378, h_ne_zero_hyp_810, hu₁, h_card_eq_hyp_52⟩ :=
    ArtinGaloisNs696.artin_galois_prop_lem_2158 MatrixLinearNs2022 CurveReduction exp_eventually_lem_18 h_le_hyp_8238 val_fld_3224 h_step_hyp_26376 h_le_hyp_8404 hβ h_log_le_hyp_372 p h_step_hyp_50318 h_step_hyp_29818 z h_step_hyp_8818 h_mem_hyp_3560 xs h_step_hyp_26934 hxn
  have h_step_hyp_14050 : ∀ (γ : convexMeasureDef_312) (u t : w.W.M.F),
      (w.norm_iff_lem p).b (γ • u) ((w.norm_iff_lem p).nu_2 (γ • t)) = (w.norm_iff_lem p).b u ((w.norm_iff_lem p).nu_2 t) := fun γ u t => by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, w.toConvexMeasureReductionNs.artin_galois_eq_lem_2948 p γ t, w.toConvexMeasureReductionNs.core_arithmetic_eq_lem_3396 p γ u]
  have hvol : ∀ t : w.W.M.F, (w.norm_iff_lem p).convex_measure_eq_lem_7024 ((w.norm_iff_lem p).nu_2 t) = 0 := fun t => ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 _ t
  have h_step_hyp_43596 : ∀ (u t t' : w.W.M.F), norm_integral_eq_of_measurable_lem u ≤ val_fld_3224 ^ 3 →
      (w.norm_iff_lem p).b u ((w.norm_iff_lem p).nu_2 t) ≤ (w.norm_iff_lem p).b u ((w.norm_iff_lem p).nu_2 t') + 2 * val_fld_3224 ^ 3 * dist t t' := by
    intro u t t' hu
    have h1 := (w.norm_iff_lem p).abs_le_lem_950 u (hvol t) (hvol t')
    have h2 := ArtinGaloisHostNs.core_arithmetic_le_lem_6818 (w.norm_iff_lem p) t t'
    have h3 : 0 ≤ dist ((w.norm_iff_lem p).nu_2 t) ((w.norm_iff_lem p).nu_2 t') := dist_nonneg
    have h5 : norm_integral_eq_of_measurable_lem u * dist ((w.norm_iff_lem p).nu_2 t) ((w.norm_iff_lem p).nu_2 t') ≤ val_fld_3224 ^ 3 * dist t t' :=
      mul_le_mul hu h2 h3 (by positivity)
    have core_arithmetic_eq_lem_23628 := (abs_le.1 h1).2
    linarith
  let z₀ := coreArithmeticDef_1216 w.W (fun α => artinGaloisDef_854 p (convex_measure_eq_lem_1760 (G u₀) (X (pos α)))) s
  let z₁ := coreArithmeticDef_1216 w.W (fun α => artinGaloisDef_854 p (convex_measure_eq_lem_1760 (G u₁)⁻¹ (X (pos α)))) s
  let z₂ := coreArithmeticDef_1216 w.W (Function.update (fun α => artinGaloisDef_854 p (X (pos α))) α₀
    (fun o => artinGaloisDef_854 p (X x) o - artinGaloisDef_854 p (X y) o)) s
  have hz₀ : G u₀ • z = z₀ := ArtinGaloisNs2788.artin_galois_eq_lem_6392 w p (fun α => X (pos α)) (fun α => h_det_hyp_82 _) s (G u₀)
  have hz₁ : G u₁ • z₁ = z := by
    rw [ArtinGaloisNs2788.artin_galois_eq_lem_6392 w p _ (fun α => (h_det_hyp_82 _).convex_measure_eq_lem_1760 _) s (G u₁)]
    simp only [CombinatoricsGraphNs104.convex_measure_eq_lem_930, z]
  set τ' : ℝ := (val_fld_3224 ^ 1000)⁻¹ with hτ'
  set MatrixLinearNs2500 : ℝ := ∑ α, (s α : ℝ) * (2 * artinGaloisDef_72 τ' (Real.log ((artinGaloisDef_310 p ^ Fintype.card w.D : ℕ) : ℝ))) with h_step_hyp_42670
  have h_le_hyp_11832 : 0 ≤ τ' := by positivity
  have h_step_hyp_18092 : τ' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_le_hyp_15374)
  have h_eq_hyp_636 : ∀ u : ℤ, (u.natAbs : ℝ) ≤ 8 * artinGaloisDef_310 p * g.β * sc.T ^ 2 →
      card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 (X x) (fun o => (u : 𝓞 L) * w.artinGaloisDef_1058 1 (X y) o)) o ≠
        w.artinGaloisDef_1058 1 (X x) o + (u : 𝓞 L) * w.artinGaloisDef_1058 1 (X y) o) ≤ τ' := fun u hu =>
    (ArtinGaloisNs2788.card_ne_lem_22 w hXY u).trans (CoreArithmeticNs1038.core_arithmetic_le_lem_3886 h_le_hyp_8404 h_step_hyp_26376 h_le_hyp_8238 h_step_hyp_55652 h_step_hyp_38728 (by positivity) h_step_hyp_60940 hP1 h_step_hyp_50318
      (Nat.cast_nonneg _) hu h_le_hyp_12074 (Nat.cast_nonneg _) hQ).2
  have coeff_ne_zero_of_val_lem : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have h_eq_zero_hyp_78 : ((u₀ : ℤ) : PrimeZmodPrimeStruct p.1.P) = 0 := by
    rw [Int.cast_natCast]; exact (CharP.cast_eq_zero_iff (PrimeZmodPrimeStruct p.1.P) (artinGaloisDef_310 p) u₀).2 (Nat.dvd_of_mod_eq_zero h_step_hyp_31688)
  have h_card_eq_hyp_32 : ((u₁ : ℤ) : PrimeZmodPrimeStruct p.1.P) = 1 := by
    rw [Int.cast_natCast, CharP.cast_eq_mod (PrimeZmodPrimeStruct p.1.P) (artinGaloisDef_310 p) u₁, h_step_hyp_2378, Nat.cast_one]
  have hd₀ : dist z₀ z ≤ MatrixLinearNs2500 := by
    refine ArtinGaloisNs3064.card_le_lem_434 (h := w.toConvexMeasureReductionNs) _ _ (fun α => ((h_det_hyp_82 _).convex_measure_eq_lem_1760 _).1.comp (fun v => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v)))
      (fun α => (h_det_hyp_82 _).1.comp (fun v => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v))) (fun α => hrange _ fun o => ⟨_, rfl⟩)
      (fun α => hrange _ fun o => ⟨_, rfl⟩) h_le_hyp_11832 h_step_hyp_18092 (fun α => ?_) s
    by_cases hα : α = α₀
    · subst hα
      rw [hα₀, val_fld_2938]
      refine (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho heq => ho ?_).trans (h_eq_hyp_636 u₀ (by simpa using h_ne_zero_hyp_810))
      show p.1.ι (w.artinGaloisDef_1058 1 _ o) = p.1.ι (w.artinGaloisDef_1058 1 (X x) o)
      rw [heq, map_add, map_mul, map_intCast, h_eq_zero_hyp_78, zero_mul, add_zero]
    · rw [(val_fld_4290 _ _ (coeff_ne_zero_of_val_lem α hα)).1, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.abs_eq_zero_lem_78 (fun o h => h rfl)]; exact h_le_hyp_11832
  have h_step_hyp_28426 : Loc (fun o => artinGaloisDef_854 p (X x) o - artinGaloisDef_854 p (X y) o) :=
    hXY.1.comp (fun v => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v.1) - p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v.2))
  have h_step_hyp_34740 : ∀ o, artinGaloisDef_854 p (X x) o - artinGaloisDef_854 p (X y) o ∈ Set.range p.1.ι := fun o => ⟨_, map_sub p.1.ι _ _⟩
  have hZ' : ∀ α, Function.update (fun α => artinGaloisDef_854 p (X (pos α))) α₀ (fun o => artinGaloisDef_854 p (X x) o - artinGaloisDef_854 p (X y) o) α =
      if α = α₀ then (fun o => artinGaloisDef_854 p (X x) o - artinGaloisDef_854 p (X y) o) else artinGaloisDef_854 p (X (pos α)) := fun α => by
    by_cases h : α = α₀
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  have hd₁ : dist z₁ z₂ ≤ MatrixLinearNs2500 := by
    refine ArtinGaloisNs3064.card_le_lem_434 (h := w.toConvexMeasureReductionNs) _ _ (fun α => ((h_det_hyp_82 _).convex_measure_eq_lem_1760 _).1.comp (fun v => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v)))
      (fun α => ?_) (fun α => hrange _ fun o => ⟨_, rfl⟩) (fun α => hrange _ fun o => ?_) h_le_hyp_11832 h_step_hyp_18092 (fun α => ?_) s
    · rw [hZ']; split_ifs
      · exact h_step_hyp_28426
      · exact (h_det_hyp_82 _).1.comp (fun v => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v))
    · rw [hZ']; split_ifs
      · exact h_step_hyp_34740 o
      · exact ⟨_, rfl⟩
    · by_cases hα : α = α₀
      · subst hα
        rw [hZ', if_pos rfl, hα₀, val_fld_4718, ← Int.cast_neg]
        have hw := h_eq_hyp_636 (-(u₁ : ℤ)) (by simpa using hu₁)
        refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) hw
        intro o ho heq
        apply ho
        show p.1.ι (w.artinGaloisDef_1058 1 _ o) = p.1.ι (w.artinGaloisDef_1058 1 (X x) o) - p.1.ι (w.artinGaloisDef_1058 1 (X y) o)
        rw [heq, map_add, map_mul, map_intCast, Int.cast_neg, h_card_eq_hyp_32]
        ring
      · rw [hZ', if_neg hα, (val_fld_4290 _ _ (coeff_ne_zero_of_val_lem α hα)).2, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.abs_eq_zero_lem_78 (fun o h => h rfl)]; exact h_le_hyp_11832
  have IsTensorLiouvillePropPred10 : (w.norm_iff_lem p).b (Λ.IsConvexMeasureExistsPred2 X) ((w.norm_iff_lem p).nu_2 z₂) ≤
      (w.norm_iff_lem p).b (Λ.IsConvexMeasureExistsPred2 X) (artinGaloisDef_612 w p X (Function.update pos α₀ y) s) :=
    ArtinGaloisNs1592.artin_galois_prop_of_inj_lem_26 w p Λ X hX hxy h_step_hyp_38010 pos hpos α₀ hα₀ hy s
  have matrix_linear_prop_of_surj_lem_4 : (w.norm_iff_lem p).b (Λ.IsConvexMeasureExistsPred2 X) (artinGaloisDef_612 w p X pos s) ≤
      (w.norm_iff_lem p).b (xs u₀) ((w.norm_iff_lem p).nu_2 z) + 2 * val_fld_3224 ^ 3 * dist z₀ z := by
    have e : (w.norm_iff_lem p).b (Λ.IsConvexMeasureExistsPred2 X) (artinGaloisDef_612 w p X pos s) = (w.norm_iff_lem p).b (xs u₀) ((w.norm_iff_lem p).nu_2 z₀) := by
      rw [← hz₀, show xs u₀ = G u₀ • Λ.IsConvexMeasureExistsPred2 X from (hxs u₀).symm, h_step_hyp_14050]; rfl
    rw [e]; exact h_step_hyp_43596 _ _ _ (hxn _)
  have core_arithmetic_prop_lem_2390 : (w.norm_iff_lem p).b (xs u₁) ((w.norm_iff_lem p).nu_2 z) ≤
      (w.norm_iff_lem p).b (Λ.IsConvexMeasureExistsPred2 X) ((w.norm_iff_lem p).nu_2 z₂) + 2 * val_fld_3224 ^ 3 * dist z₁ z₂ := by
    have e : (w.norm_iff_lem p).b (xs u₁) ((w.norm_iff_lem p).nu_2 z) = (w.norm_iff_lem p).b (Λ.IsConvexMeasureExistsPred2 X) ((w.norm_iff_lem p).nu_2 z₁) := by
      rw [← hz₁, show xs u₁ = G u₁ • Λ.IsConvexMeasureExistsPred2 X from (hxs u₁).symm, h_step_hyp_14050]
    rw [e]; exact h_step_hyp_43596 _ _ _ h_step_hyp_56906
  have h_ne_zero_hyp_1696 : 0 ≤ g.β := by linarith
  have val_fld_2864 : 0 < val_fld_3224 := by linarith
  have h_le_hyp_11480 : max MatrixLinearNs2022.D₁ 0 / g.β ≤ lam := by
    have h_eq_hyp_9650 := ArtinGaloisNs3016.artin_galois_prop_lem_1042 h_mem_hyp_912 (le_max_left hi 0)
    have h := ArtinGaloisNs1150.convex_measure_le_lem_3100 h_step_hyp_56438 h_eq_hyp_9650 ⟨by linarith, le_max_right _ _⟩
    rw [h_step_hyp_29818] at h
    have hm : max MatrixLinearNs2022.D₁ 0 ≤ g.β * max hi 0 := max_le h (mul_nonneg h_ne_zero_hyp_1696 (le_max_right _ _))
    have hmax : max hi 0 ≤ lam := max_le hhi val_fld_4140
    rw [div_le_iff₀ (by linarith)]
    calc max MatrixLinearNs2022.D₁ 0 ≤ g.β * max hi 0 := hm
      _ ≤ g.β * lam := mul_le_mul_of_nonneg_left hmax h_ne_zero_hyp_1696
      _ = lam * g.β := mul_comm _ _
  have h_le_hyp_13916 : 0 ≤ artinGaloisDef_72 τ' (Real.log ((artinGaloisDef_310 p ^ Fintype.card w.D : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hk := CoreArithmeticNs1038.core_arithmetic_le_lem_1436 h_le_hyp_8404 (Real.log_nonneg (by exact_mod_cast hN1)) h_log_le_hyp_632 h_le_hyp_11832 le_rfl
  have h_le_hyp_2016 : 4 * val_fld_3224 ^ 3 * MatrixLinearNs2500 ≤ g.β * val_fld_3224 ^ (-50 : ℤ) / 2 := by
    have h_le_hyp_4640 : 0 ≤ g.β * val_fld_3224 := mul_nonneg h_ne_zero_hyp_1696 val_fld_2864.le
    have hsum : MatrixLinearNs2500 ≤ ∑ _α : κ, g.β * val_fld_3224 * (2 * (2 * (val_fld_3224 ^ 375)⁻¹)) :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) (by linarith) (by linarith) h_le_hyp_4640
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ val_fld_3224 := K.card
    have hpos : 0 ≤ g.β * val_fld_3224 * (2 * (2 * (val_fld_3224 ^ 375)⁻¹)) := mul_nonneg h_le_hyp_4640 (by positivity)
    have h1 : MatrixLinearNs2500 ≤ val_fld_3224 * (g.β * val_fld_3224 * (2 * (2 * (val_fld_3224 ^ 375)⁻¹))) :=
      hsum.trans (mul_le_mul_of_nonneg_right hκ hpos)
    have key : 32 * val_fld_3224 ^ 55 ≤ val_fld_3224 ^ 375 := by
      have h32 : (32 : ℝ) ≤ val_fld_3224 ^ 320 := le_trans (by norm_num : (32 : ℝ) ≤ 100)
        ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 100) (by norm_num : 320 ≠ 0)).trans (pow_le_pow_left₀ (by norm_num) h_le_hyp_8404 320))
      calc 32 * val_fld_3224 ^ 55 ≤ val_fld_3224 ^ 320 * val_fld_3224 ^ 55 := mul_le_mul_of_nonneg_right h32 (by positivity)
        _ = val_fld_3224 ^ 375 := by ring
    have e1 : 4 * val_fld_3224 ^ 3 * (val_fld_3224 * (g.β * val_fld_3224 * (2 * (2 * (val_fld_3224 ^ 375)⁻¹)))) =
        16 * g.β * val_fld_3224 ^ 5 / val_fld_3224 ^ 375 := by field_simp; ring
    have e2 : g.β * val_fld_3224 ^ (-50 : ℤ) / 2 = g.β / (2 * val_fld_3224 ^ 50) := by
      rw [zpow_neg]; norm_cast; field_simp
    have h2 : 16 * g.β * val_fld_3224 ^ 5 / val_fld_3224 ^ 375 ≤ g.β / (2 * val_fld_3224 ^ 50) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left key h_ne_zero_hyp_1696
      calc 16 * g.β * val_fld_3224 ^ 5 * (2 * val_fld_3224 ^ 50) = g.β * (32 * val_fld_3224 ^ 55) := by ring
        _ ≤ g.β * val_fld_3224 ^ 375 := this
    calc 4 * val_fld_3224 ^ 3 * MatrixLinearNs2500 ≤ 4 * val_fld_3224 ^ 3 * (val_fld_3224 * (g.β * val_fld_3224 * (2 * (2 * (val_fld_3224 ^ 375)⁻¹)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := e1
      _ ≤ _ := h2
      _ = _ := e2.symm
  have hL := CoreArithmeticNs1038.log_le_lem_1598 h_le_hyp_8404 h_step_hyp_26376 h_le_hyp_2972
  have hfin : 6 * Real.log (8 * g.β * sc.T ^ 2) * max MatrixLinearNs2022.D₁ 0 / g.β ≤ 16 * Real.log (g.β * val_fld_3224 ^ 61) * lam := by
    rw [mul_div_assoc]
    calc 6 * Real.log (8 * g.β * sc.T ^ 2) * (max MatrixLinearNs2022.D₁ 0 / g.β) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * lam :=
          mul_le_mul_of_nonneg_left h_le_hyp_11480 (mul_nonneg (by norm_num) hL.1)
      _ ≤ 16 * Real.log (g.β * val_fld_3224 ^ 61) * lam := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hL.2 hL.1 (by norm_num)) val_fld_4140
  have h_le_hyp_15118 : 2 * val_fld_3224 ^ 3 * dist z₀ z ≤ 2 * val_fld_3224 ^ 3 * MatrixLinearNs2500 := mul_le_mul_of_nonneg_left hd₀ (by positivity)
  have h_step_hyp_5718 : 2 * val_fld_3224 ^ 3 * dist z₁ z₂ ≤ 2 * val_fld_3224 ^ 3 * MatrixLinearNs2500 := mul_le_mul_of_nonneg_left hd₁ (by positivity)
  linarith only [matrix_linear_prop_of_surj_lem_4, h_card_eq_hyp_52, core_arithmetic_prop_lem_2390, IsTensorLiouvillePropPred10, hfin, h_le_hyp_2016, h_le_hyp_15118, h_step_hyp_5718]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

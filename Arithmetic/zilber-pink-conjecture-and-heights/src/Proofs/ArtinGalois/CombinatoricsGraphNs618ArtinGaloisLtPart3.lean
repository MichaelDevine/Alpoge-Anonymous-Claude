module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearExpansion
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLePart3
public import Proofs.CombinatoricsGraph.PolynomialRingsNs2332CombinatoricsGraphEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart56

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1448

theorem artin_galois_lt_lem_878 (t : ℝ) (k : ℤ) : (t ^ 30) ^ k = t ^ (30 * k) := by
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

theorem abs_eq_lem_82 {t : ℝ} (ht : 0 < t) (a b : ℤ) : t ^ a * t ^ b = t ^ (a + b) :=
  (zpow_add₀ ht.ne' a b).symm

theorem core_arithmetic_le_lem_1202 {t : ℝ} (ht : 1 ≤ t) {a b : ℤ} (h : a ≤ b) : t ^ a ≤ t ^ b :=
  zpow_le_zpow_right₀ ht h

theorem matrix_linear_prop_of_matrix_lem {t : ℝ} (ht : 100 ≤ t) : 20 * t ^ (-600 : ℤ) + t ^ (-142 : ℤ) ≤ t ^ (-140 : ℤ) := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have h1 : t ^ (-600 : ℤ) ≤ t ^ (-142 : ℤ) := core_arithmetic_le_lem_1202 (by linarith) (by norm_num)
  have h2 : t ^ (2 : ℤ) * t ^ (-142 : ℤ) = t ^ (-140 : ℤ) := by rw [abs_eq_lem_82 matrix_linear_exists_lem_1318]; norm_num
  have h3 : (21 : ℝ) ≤ t ^ (2 : ℤ) := by
    have : t ^ (2 : ℤ) = t ^ 2 := by exact_mod_cast zpow_natCast t 2
    rw [this]; nlinarith
  have h4 : 0 ≤ t ^ (-142 : ℤ) := by positivity
  nlinarith

theorem artin_galois_le_lem_3316 {t x : ℝ} (ht : 100 ≤ t) (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ t ^ 6) :
    (x + 1) * (t ^ 30) ^ (-8 : ℤ) ≤ t ^ (-200 : ℤ) := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  rw [artin_galois_lt_lem_878]
  have matrix_linear_eq_lem_9940 : t ^ (3 : ℤ) = t ^ 3 := by exact_mod_cast zpow_natCast t 3
  have hx3 : x ≤ t ^ 3 := by
    have hp : 0 < x + t ^ 3 := by positivity
    nlinarith
  have h1 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have h3 : x + 1 ≤ 2 * t ^ (3 : ℤ) := by rw [matrix_linear_eq_lem_9940]; linarith
  have h4 : (2 : ℝ) ≤ t ^ (37 : ℤ) := by
    have : t ^ (37 : ℤ) = t ^ 37 := by exact_mod_cast zpow_natCast t 37
    rw [this]; nlinarith [le_self_pow₀ (show (1 : ℝ) ≤ t by linarith) (show (37 : ℕ) ≠ 0 by norm_num)]
  have ha : 0 ≤ t ^ ((30 : ℤ) * (-8 : ℤ)) := by positivity
  calc (x + 1) * t ^ ((30 : ℤ) * (-8 : ℤ)) ≤ (2 * t ^ (3 : ℤ)) * t ^ ((30 : ℤ) * (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_right h3 ha
    _ = 2 * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) := by ring
    _ ≤ t ^ (37 : ℤ) * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = t ^ (-200 : ℤ) := by rw [abs_eq_lem_82 matrix_linear_exists_lem_1318, abs_eq_lem_82 matrix_linear_exists_lem_1318]; norm_num

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1448

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1760

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (S : ArtinGaloisNs1760 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

set_option maxHeartbeats 800000 in
theorem jump (ζ : ConvexMeasureNs1422 (primePrimeDef_4 p.1.P) (w.A.res p.1.P).M) (IsFinrankExistsPred28 HI : ℝ≥0) (mvpolyPolyProdDef_8 sumDef_106 : ℝ)
    (matrix_eq_zero_lem_168 : S.IsArtinGaloisLePred80 ζ IsFinrankExistsPred28 HI mvpolyPolyProdDef_8 sumDef_106) (h_le_hyp_7166 : g.β ≤ IsFinrankExistsPred28) (h_le_hyp_10156 : (IsFinrankExistsPred28 : ℝ) ≤ g.β * S.val_fld_3224 ^ 2)
    (h_le_hyp_3086 : (IsFinrankExistsPred28 : ℝ) = S.E.MatrixLinearNs2022.MatrixLinearNs298) (h_step_hyp_59124 : (IsFinrankExistsPred28 : ℝ) ≤ S.E.lo) (h_le_hyp_4914 : 1 ≤ HI) (h_le_hyp_2306 : S.E.hi ≤ HI)
    (h_step_hyp_358 : (HI : ℝ) ≤ g.β * sc.T ^ 2) (h_le_hyp_9258 : (HI : ℝ) ≤ g.β * S.val_fld_3224 ^ 3) (h_card_le_hyp_296 : (HI : ℝ) ≤ Fintype.card C * IsFinrankExistsPred28 / 2) :
    tensorLiouvilleDef_126 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ tensorLiouvilleDef_126 ζ S.E.polynomialRingsDef_44 + S.val_fld_3224 ^ (-31 : ℤ) := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨S.D.c₀⟩
  obtain ⟨h_lt_hyp_1466, h_exists_hyp_54, hJ1, hJ2, val_fld_5744, val_fld_6672⟩ := matrix_eq_zero_lem_168
  have h_le_hyp_13692 : (100 : ℝ) ≤ S.val_fld_3224 := S.prop_fld_1224
  have val_fld_2864 : 0 < S.val_fld_3224 := by linarith
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have h_card_le_hyp_202 : (1 : ℝ) ≤ sc.T := by rw [S.T_eq]; exact one_le_pow₀ (by linarith)
  have h_le_hyp_2972 : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := S.E.exp_eventually_lem_18
    exact (one_le_pow₀ h_card_le_hyp_202).trans h3
  have h_lt_hyp_1870 : (0 : ℝ) ≤ IsFinrankExistsPred28 := IsFinrankExistsPred28.2
  have h_lt_hyp_1806 : (0 : ℝ) ≤ HI := HI.2
  have h_lt_hyp_232 : 0 < IsFinrankExistsPred28 := by
    have : (0 : ℝ) < IsFinrankExistsPred28 := lt_of_lt_of_le h_ne_zero_hyp_1696 h_le_hyp_7166
    exact_mod_cast this
  have h_lt_hyp_786 : 0 < HI := lt_of_lt_of_le one_pos h_le_hyp_4914
  have h_le_hyp_14022 : ((S.δ : ℝ≥0) : ℝ) = S.val_fld_3224 ^ (-40 : ℤ) := Real.coe_toNNReal _ (by positivity)
  have hδ : 0 < S.δ := Real.toNNReal_pos.2 (by positivity)
  have hδ1 : S.δ ≤ 1 := by
    have : S.val_fld_3224 ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    exact Real.toNNReal_le_one.2 this
  have h_eq_hyp_2892 : 0 ≤ S.artinGaloisDef_392 := by unfold artinGaloisDef_392; positivity
  have ho₁ : (0 : ℝ) ≤ S.val_fld_3224 ^ (-200 : ℤ) := by positivity
  have h_step_hyp_57148 : S.E.o = 20 * g.β * S.val_fld_3224 ^ (-600 : ℤ) := by
    unfold ArtinGaloisNs750.o; rw [S.T_eq, ArtinGaloisNs1448.artin_galois_lt_lem_878]; norm_num
  have h_norm_lt_hyp_26 := ArtinGaloisNs1448.matrix_linear_prop_of_matrix_lem h_le_hyp_13692
  have h_step_hyp_11756 : S.val_fld_3224 ^ (-143 : ℤ) ≤ S.val_fld_3224 ^ (-142 : ℤ) := ArtinGaloisNs1448.core_arithmetic_le_lem_1202 (by linarith) (by norm_num)
  have h_step_hyp_60252 : S.val_fld_3224 ^ (-198 : ℤ) ≤ S.val_fld_3224 ^ (-142 : ℤ) := ArtinGaloisNs1448.core_arithmetic_le_lem_1202 (by linarith) (by norm_num)
  have e2 : S.val_fld_3224 ^ 2 * S.val_fld_3224 ^ (-145 : ℤ) = S.val_fld_3224 ^ (-143 : ℤ) := by
    rw [← zpow_natCast, ArtinGaloisNs1448.abs_eq_lem_82 val_fld_2864]; norm_num
  have matrix_linear_eq_lem_9940 : S.val_fld_3224 ^ 3 * S.val_fld_3224 ^ (-145 : ℤ) = S.val_fld_3224 ^ (-142 : ℤ) := by
    rw [← zpow_natCast, ArtinGaloisNs1448.abs_eq_lem_82 val_fld_2864]; norm_num
  have h_finrank_eq_hyp_16 : S.val_fld_3224 ^ 2 * S.val_fld_3224 ^ (-200 : ℤ) = S.val_fld_3224 ^ (-198 : ℤ) := by
    rw [← zpow_natCast, ArtinGaloisNs1448.abs_eq_lem_82 val_fld_2864]; norm_num
  have h_step_hyp_31164 : S.artinGaloisDef_392 = g.β * S.val_fld_3224 ^ (-140 : ℤ) := rfl
  have hinj : Function.Injective S.E.IsConvexMeasureExistsPred2 := fun a b h => S.E.inj (OnePoint.coe_injective h)
  obtain ⟨matrixLinearDef_936, hleft⟩ : ∃ matrixLinearDef_936 : OnePoint (PrimeZmodPrimeStruct p.1.P) → C, ∀ v, matrixLinearDef_936 (S.E.IsConvexMeasureExistsPred2 v) = v :=
    ⟨Function.invFun S.E.IsConvexMeasureExistsPred2, Function.leftInverse_invFun hinj⟩
  set V : Finset (OnePoint (PrimeZmodPrimeStruct p.1.P)) := Finset.univ.image S.E.IsConvexMeasureExistsPred2 with h_step_hyp_56340
  have h_eq_hyp_6144 : (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct p.1.P)) ∉ V := by
    simp [h_step_hyp_56340, ArtinGaloisNs750.IsConvexMeasureExistsPred2]
  have hcard : V.card = Fintype.card C := by
    rw [h_step_hyp_56340, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have h_card_le_hyp_418 : (HI : ℝ) ≤ V.card * IsFinrankExistsPred28 / 2 := by rw [hcard]; exact h_card_le_hyp_296
  have hoff : ∀ v v', S.E.MatrixLinearNs2022.τ • S.D.ul v ≠ (S.E.cur.cN v' : 𝓞 L) := by
    intro v v'; have := S.E.off v v'; rwa [S.val_fld_4746] at this
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := by
    intro v
    have hH := S.E.inf_place_exp_le_lem_6 v
    rw [S.val_fld_4746] at hH
    have h_ne_zero_hyp_280 : 0 ≤ NumberField.house (S.D.ul v : L) := NumberField.house_nonneg _
    have h_le_hyp_10758 : (100 : ℝ) ≤ sc.T := by
      rw [S.T_eq]; exact h_le_hyp_13692.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h_le_hyp_9790 : 1 ≤ sc.T ^ 62 := one_le_pow₀ h_card_le_hyp_202
    have h1 : 1 + NumberField.house (S.D.ul v : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 63 = sc.T * sc.T ^ 62 := by ring
      rw [this]; nlinarith
    have h2 : Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ 63 * Real.log sc.T := by
      have e : Real.log (sc.T ^ 63) = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      rw [← e]; exact Real.log_le_log (by linarith) h1
    have h3 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos (show 0 < sc.T by linarith); linarith
    nlinarith
  have h_step_hyp_22684 : 20 * (g.β * S.val_fld_3224 ^ (-600 : ℤ)) + g.β * S.val_fld_3224 ^ (-142 : ℤ) ≤ g.β * S.val_fld_3224 ^ (-140 : ℤ) := by
    have := mul_le_mul_of_nonneg_left h_norm_lt_hyp_26 h_ne_zero_hyp_1696.le
    linarith
  have h_step_hyp_22576 : g.β * S.val_fld_3224 ^ (-143 : ℤ) ≤ g.β * S.val_fld_3224 ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left h_step_hyp_11756 h_ne_zero_hyp_1696.le
  have h_step_hyp_30702 : g.β * S.val_fld_3224 ^ (-198 : ℤ) ≤ g.β * S.val_fld_3224 ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left h_step_hyp_60252 h_ne_zero_hyp_1696.le
  have h_le_hyp_10710 : 0 ≤ g.β * S.val_fld_3224 ^ (-600 : ℤ) := by positivity
  have h_le_hyp_8012 : 0 ≤ g.β * S.val_fld_3224 ^ (-142 : ℤ) := by positivity
  have hx0 : 0 ≤ norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.us S.D.c₀)) := dist_nonneg
  have hs := ArtinGaloisNs1448.artin_galois_le_lem_3316 h_le_hyp_13692 hx0 S.artin_galois_le_lem_2124
  have h_step_hyp_27326 : norm_integral_eq_of_measurable_lem S.E.polynomialRingsDef_44 ^ 2 ≤ S.wittSubspaceDef_592 + S.val_fld_3224 ^ (-200 : ℤ) := by
    obtain ⟨V₀, h_step_hyp_53970, hpr, matrix_linear_mem_lem_1702⟩ := S.prop_fld_1694 S.D.c₀
    have h := S.E.artin_galois_le_of_log_lem_2 (S.D.ul S.D.c₀) (hoff S.D.c₀) (hh S.D.c₀) V₀ h_step_hyp_53970 hpr _ matrix_linear_mem_lem_1702
    rw [S.T_eq] at h
    unfold ArtinGaloisNs1760.wittSubspaceDef_592 ArtinGaloisNs1760.u
    linarith
  have h_witt_hyp_30 : 0 ≤ S.E.sumDef_106 := by
    unfold ArtinGaloisNs750.sumDef_106 IsPrimeSumIntegralNeZeroPred
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hFs : ∀ z ∈ V, S.E.CoreArithmeticNs2796 S.E.Y ⊞₂ (fun z => S.E.CoreArithmeticNs2796 fun o => (S.E.zmodDef_102 (matrixLinearDef_936 z) o, S.E.MatrixLinearNs2022.T₀ o)) z =
      w.primeDef_126 p (S.B.top w.W) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact ArtinGaloisNs2740.artin_galois_eq_lem_6712 S v
  have hΦ : ∀ z ∈ V, norm_integral_eq_of_measurable_lem ((fun z => S.Φ (matrixLinearDef_936 z)) z) ^ 2 = S.artinGaloisDef_908 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, ArtinGaloisNs1760.Φ, ArtinGaloisNs1760.artinGaloisDef_908, S.artin_galois_eq_lem_6740 v]
  have hu : ∀ z ∈ V, norm_integral_eq_of_measurable_lem ((fun z => S.u (matrixLinearDef_936 z)) z) ^ 2 = S.wittSubspaceDef_592 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, ArtinGaloisNs1760.u, ArtinGaloisNs1760.wittSubspaceDef_592, S.artin_galois_eq_lem_10364 v]
  have he : ∀ z ∈ V, tensorLiouvilleDef_126 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ tensorLiouvilleDef_126 ((fun z => S.Φ (matrixLinearDef_936 z)) z) ((fun z => S.u (matrixLinearDef_936 z)) z) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, ArtinGaloisNs1760.Φ, ArtinGaloisNs1760.u]
    exact le_of_eq (S.integral_eq_lem_164 v).symm
  have h_le_hyp_4070 : -S.artinGaloisDef_392 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (HI • S.E.CoreArithmeticNs2796 S.E.Y) S.E.polynomialRingsDef_44 - S.E.polynomialRingsDef_44.matrix_linear_le_lem_12 := by
    have h := S.E.artin_galois_le_lem_3584 HI h_le_hyp_4914 h_le_hyp_2306 h_step_hyp_358
    have : (0 : ℝ) ≤ HI * S.E.sumDef_106 := mul_nonneg h_lt_hyp_1806 h_witt_hyp_30
    rw [h_step_hyp_31164]
    linarith
  have h_mem_hyp_4274 : ∀ z ∈ V, (IsFinrankExistsPred28 : ℝ) * mvpolyPolyProdDef_8 - S.artinGaloisDef_392 ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 z (IsFinrankExistsPred28 • (fun z => S.E.CoreArithmeticNs2796 fun o => (S.E.zmodDef_102 (matrixLinearDef_936 z) o, S.E.MatrixLinearNs2022.T₀ o)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact hJ2 v
  have h_mem_hyp_4382 : ∀ z ∈ V, (IsFinrankExistsPred28 : ℝ) * S.wittSubspaceDef_592 - S.artinGaloisDef_392 ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 z (IsFinrankExistsPred28 • (fun z => S.E.CoreArithmeticNs2796 fun o => (S.E.zmodDef_102 (matrixLinearDef_936 z) o, S.E.MatrixLinearNs2022.T₀ o)) z) S.E.polynomialRingsDef_44 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    have h := S.E.artin_galois_le_lem_948 v IsFinrankExistsPred28 h_step_hyp_59124
    have h1 : (IsFinrankExistsPred28 : ℝ) * S.wittSubspaceDef_592 ≤ IsFinrankExistsPred28 * (S.E.mvpolyPolyProdDef_8 + S.matrix_linear_eq_lem_3834) := mul_le_mul_of_nonneg_left S.convex_measure_le_lem_568 h_lt_hyp_1870
    have h2 : (IsFinrankExistsPred28 : ℝ) * S.matrix_linear_eq_lem_3834 ≤ g.β * S.val_fld_3224 ^ 2 * S.val_fld_3224 ^ (-145 : ℤ) :=
      mul_le_mul h_le_hyp_10156 S.prop_fld_2132 S.prop_fld_1604 (by positivity)
    rw [mul_assoc, e2] at h2
    rw [h_step_hyp_31164]
    linarith
  have h_mem_hyp_3754 : ∀ z ∈ V, ((S.δ * IsFinrankExistsPred28 : ℝ≥0) : ℝ) * S.artinGaloisDef_908 - S.artinGaloisDef_392 ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 z ((S.δ * IsFinrankExistsPred28) • (fun z => S.Φ (matrixLinearDef_936 z)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact val_fld_5744 v
  have h_mem_hyp_884 : ∀ z ∈ V, (IsFinrankExistsPred28 : ℝ) * S.wittSubspaceDef_592 - S.artinGaloisDef_392 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 z (IsFinrankExistsPred28 • (fun z => S.u (matrixLinearDef_936 z)) z) S.E.polynomialRingsDef_44 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    obtain ⟨V₁, hV₁, h_step_hyp_42662, h_step_hyp_56138⟩ := S.prop_fld_1694 v
    have h := S.E.artin_galois_prop_of_log_lem_12 (S.D.ul v) (hoff v) (hh v) v (by rw [S.val_fld_4746]) V₁ hV₁ h_step_hyp_42662 (S.us v) h_step_hyp_56138 IsFinrankExistsPred28 h_le_hyp_3086.le
    rw [S.artin_galois_eq_lem_10364 v, S.T_eq] at h
    have h3 : (IsFinrankExistsPred28 : ℝ) * ((norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.us S.D.c₀)) + 1) * (S.val_fld_3224 ^ 30) ^ (-8 : ℤ)) ≤
        g.β * S.val_fld_3224 ^ 2 * S.val_fld_3224 ^ (-200 : ℤ) := mul_le_mul h_le_hyp_10156 hs (by positivity) (by positivity)
    rw [mul_assoc, h_finrank_eq_hyp_16] at h3
    unfold ArtinGaloisNs1760.wittSubspaceDef_592 ArtinGaloisNs1760.u
    rw [h_step_hyp_31164]
    linarith
  have h_step_hyp_49250 : -(HI : ℝ) * S.wittSubspaceDef_592 - S.artinGaloisDef_392 ≤ HI * tensorLiouvilleDef_126 S.E.polynomialRingsDef_44 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) (w.primeDef_126 p (S.B.mvpoly_poly_eq_lem_14 w.W))) := by
    have hB' : S.B.Is fun o => (S.E.MatrixLinearNs2022.X o, S.E.MatrixLinearNs2022.T₀ o, S.E.Y o) := by
      rw [S.X_eq, S.val_fld_5640, S.witt_subspace_eq_lem_2884]; exact S.hB
    have h := S.E.artin_galois_le_lem_2224 S.B hB'
    have h1 := mul_le_mul_of_nonneg_left h h_lt_hyp_1806
    have hm := mul_le_mul_of_nonneg_left S.artin_galois_le_lem_1582 h_lt_hyp_1806
    have h_le_hyp_4572 : 0 ≤ S.E.o := by rw [h_step_hyp_57148]; positivity
    have hr : (HI : ℝ) / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ h_step_hyp_358 (by positivity)
    have h2 : (HI : ℝ) * (S.E.o / (g.β * sc.T ^ 2)) ≤ S.E.o := by
      rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      exact mul_le_of_le_one_right h_le_hyp_4572 hr
    have h3 : (HI : ℝ) * S.matrix_linear_eq_lem_3834 ≤ g.β * S.val_fld_3224 ^ 3 * S.val_fld_3224 ^ (-145 : ℤ) :=
      mul_le_mul h_le_hyp_9258 S.prop_fld_2132 S.prop_fld_1604 (by positivity)
    rw [mul_assoc, matrix_linear_eq_lem_9940] at h3
    unfold ArtinGaloisNs1760.wittSubspaceDef_592 ArtinGaloisNs1760.u
    rw [h_step_hyp_31164]
    linarith
  have key := AnalyticZeroFree.Field.PolynomialRingsNs2332.combinatorics_graph_prop_of_card_lem_24 (K := PrimeZmodPrimeStruct p.1.P) (M := (w.A.res p.1.P).M) (p.1.P : ℕ) V h_eq_hyp_6144 hq IsFinrankExistsPred28 HI S.δ
    h_lt_hyp_232 h_lt_hyp_786 h_card_le_hyp_418 hδ hδ1 h_eq_hyp_2892 ho₁ (T := w.primeDef_126 p (S.B.top w.W)) (T' := w.primeDef_126 p (S.B.mvpoly_poly_eq_lem_14 w.W))
    (matrixLinearDef_1296 := S.E.CoreArithmeticNs2796 S.E.Y) S.val_fld_462 (fun z => S.E.CoreArithmeticNs2796 fun o => (S.E.zmodDef_102 (matrixLinearDef_936 z) o, S.E.MatrixLinearNs2022.T₀ o))
    (fun z => S.Φ (matrixLinearDef_936 z)) (fun z => S.u (matrixLinearDef_936 z)) hFs mvpolyPolyProdDef_8 sumDef_106 S.artinGaloisDef_908 S.wittSubspaceDef_592 (tensorLiouvilleDef_126 (S.Φ S.D.c₀) (S.u S.D.c₀)) hΦ hu he
    (ξ := ζ) (η := S.E.polynomialRingsDef_44) h_lt_hyp_1466 S.E.convex_measure_eq_lem_2858 h_exists_hyp_54 h_step_hyp_27326 hJ1 h_le_hyp_4070 h_mem_hyp_4274 h_mem_hyp_4382 h_mem_hyp_3754 h_mem_hyp_884 val_fld_6672 h_step_hyp_49250
  rw [h_le_hyp_14022, h_step_hyp_31164] at key
  have hnum := core_arithmetic_le_lem_6094 (nN := S.artinGaloisDef_908) (wittSubspaceDef_592 := S.wittSubspaceDef_592) h_le_hyp_13692 h_le_hyp_2972 h_le_hyp_7166 (sq_nonneg _) S.artin_galois_le_lem_128 (sq_nonneg _) S.artin_galois_le_lem_2124
  refine key.trans ?_
  show tensorLiouvilleDef_126 ζ S.E.polynomialRingsDef_44 + S.val_fld_3224 ^ (-40 : ℤ) * (S.artinGaloisDef_908 + S.wittSubspaceDef_592) / 2 + 12 * (g.β * S.val_fld_3224 ^ (-140 : ℤ)) / ((S.val_fld_3224 ^ (-40 : ℤ)) ^ 2 * IsFinrankExistsPred28) +
    2 * S.val_fld_3224 ^ (-200 : ℤ) / S.val_fld_3224 ^ (-40 : ℤ) ≤ tensorLiouvilleDef_126 ζ S.E.polynomialRingsDef_44 + S.val_fld_3224 ^ (-31 : ℤ)
  linarith

end ArtinGaloisNs1760

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinear1008
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLog
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsLeZmodPart2
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
import Proofs.CoreArithmetic.FieldSumEqZero
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisGaloisPart2
import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdealPart3
import Proofs.CoreArithmetic.CoreArithmeticNs326CoreArithmeticLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs326CoreArithmetic1510
import Proofs.CoreArithmetic.CoreArithmeticNs326CoreArithmeticLe
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart13
import Proofs.CoreArithmetic.CoreArithmeticNs326LogLe1434
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLe
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exp_exists_of_prime_lem_2 (hH : IsExpGaloisExistsPred L) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g →
    ∀ (p₀ : CoreArithmeticNs226 L), ((p₀.1.P : ℕ) ∈ AnalyticZeroFree.primeAbsDef_8 L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 → 0 < R →
    ∀ (C : Chain2 g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∃ (sc' : CoreArithmeticNs3364) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (hR : G.n = R) (G₀ e₀ ε₀ κ : ℝ)
      (MatrixLinearNs1768 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc'.ω τ' (G.CoreArithmeticNs3984 k) sc'.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc'.τ ε₀)
      (MatrixLinearNs1444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc'.ω τ' (G.M k) sc'.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc'.τ ε₀),
      G.MatrixLinearNs364 w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ ∧ G.q₀ = p₀.1.P ∧
      G.M 0 ≤ N₀ * u ∧
      (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - G.M 0) ≤ sc'.τ / 4 * ((N₀ * u : ℕ) : ℝ) ∧
      (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.artinGaloisDef_44, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
        (G.N : ℝ) * w.artinGaloisDef_1328 ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (G.N : ℝ) ∧ (G.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 ∧
      100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹ ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * (G.M 0 : ℝ) ∧
      (∀ r k τ' (X : towerBound → convexMeasureDef_696 w.D (G.CoreArithmeticNs3984 k)), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((MatrixLinearNs1768 r k τ').Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : towerBound → Γ), Loc Z → H Z ≤ sc.T → ∀ r k τ' (X : towerBound → convexMeasureDef_696 w.D (G.M k)), MatrixLinearNs1134 X →
        -κ ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ((MatrixLinearNs1444 r k τ').Y X)) ∧
      ∃ J' : w.PolynomialRingsNs1196 sc' (G.M 0) (fun τ' => (C.S R τ').convex_measure_eq_lem_2594), ∀ τ', (J' τ').Y = (MatrixLinearNs1444 G.n 0 τ').Y := by
  obtain ⟨cH, hF⟩ := log_card_le_of_galois_lem L hH
  obtain ⟨CoreArithmeticNs966, h_compact_hyp_6⟩ : ∃ CoreArithmeticNs966, CoreArithmeticNs966 = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * CoreArithmeticNs966 + 5 := ⟨_, rfl⟩
  obtain ⟨aH, h_mem_hyp_4096⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨mvpoly_poly_det_exists_lem_2, h_diff_on_diff_hyp_6⟩ : ∃ mvpoly_poly_det_exists_lem_2, mvpoly_poly_det_exists_lem_2 = aH + a + 200 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (mvpoly_poly_det_exists_lem_2 + aH + 2 * a + CoreArithmeticNs966 + 10) + 120 * (c₁ + aH) + 80 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc g hR p₀ hsplit hq₀ R τ₀ τ₁ h_le_hyp_3060 h_step_hyp_14068 CoreArithmeticNs812 N₀ u hN₀ hcop hu prod_prop_lem diff_on_diff_exists_lem_8
  obtain ⟨⟨⟨he, h_mem_hyp_2884⟩, hK, h_le_hyp_7728, h_step_hyp_55652, hlo, hΛ, h_step_hyp_57014, h_step_hyp_14172, h_mem_hyp_2592⟩, -, h_step_hyp_37880, h_le_hyp_13716⟩ := hR
  have h_le_hyp_13692 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := by nlinarith
  have h_step_hyp_19836 : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ val_fld_5822 hm).trans h_step_hyp_55652
  have h_le_hyp_8634 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ h_mem_hyp_3552 hm
  have h_eq_hyp_9586 := CoreArithmeticNs326.core_arithmetic_le_lem_1380 sc
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [h_eq_hyp_9586.2]
  have h_le_hyp_8126 : (sc.n : ℝ) ≤ sc.T := CoreArithmeticNs326.combinatorics_graph_le_lem_3096 sc
  have h_step_hyp_35408 : sc.T ≤ sc.T ^ a := le_self_pow₀ val_fld_5822 (by omega)
  have h_le_hyp_12366 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_7234 : 1 ≤ sc.T ^ 20 := val_fld_5822.trans h_le_hyp_12366
  have h_step_hyp_28838 := w.val_fld_6436.artin_galois_prop_of_galois_lem_18 1
  have h_ne_hyp_148 : 1 ≤ w.artinGaloisDef_1328 := h_step_hyp_28838.one_le
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ≤ sc.T := (le_self_pow₀ h_ne_hyp_148 (by norm_num : (10 : ℕ) ≠ 0)).trans h_le_hyp_13716
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 (w.matrix_linear_eq_of_mvpoly_poly_lem 1).index_nonempty
    exact_mod_cast this
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ sc.T := h_step_hyp_28838.card_le.trans h_lt_hyp_1864
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast (p₀.1.P).2.one_lt.le
  have hRT : (R : ℝ) ≤ sc.T + 1 := by
    have : (R : ℝ) ≤ (sc.n : ℝ) + 1 := by exact_mod_cast h_le_hyp_3060
    linarith
  obtain ⟨π, h_step_hyp_19106, h_step_hyp_24270, h_step_hyp_8312⟩ := CoreArithmeticNs326.ideal_norm_ideal_sum_le_lem w p₀ hsplit R h_step_hyp_14068 τ₀ τ₁
  have h_le_hyp_3738 : 1 ≤ w.artinGaloisDef_1328 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_ne_hyp_148) (one_le_pow₀ polynomial_rings_eq_lem_774)
  have hV1 : 1 ≤ w.artinGaloisDef_1328 ^ 4 * (w.artinGaloisDef_1328 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_ne_hyp_148) h_le_hyp_3738
  have h_dvd_hyp_98 : 1 ≤ 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 8 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this core_arithmetic_eq_lem_3242) h_le_hyp_2972
  have h_step_hyp_45072 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ h_le_hyp_7234
  have hX1 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) * (w.artinGaloisDef_1328 ^ 4 * (w.artinGaloisDef_1328 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) *
      (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_hyp_45072 hV1) h_dvd_hyp_98
  have h_le_hyp_10588 := CoreArithmeticNs326.core_arithmetic_prop_lem_1510 (T := sc.T) (β := g.β) (Y := sc.Y) (artinGaloisDef_1328 := w.artinGaloisDef_1328)
    (q := ((p₀.1.P : ℕ) : ℝ)) (d := (Fintype.card w.D : ℝ)) (M := ((N₀ * u : ℕ) : ℝ)) (n := sc.n) (R := R)
    (c₁ := c₁ + aH) (c := c) h_le_hyp_13692 h_le_hyp_2972 h_le_hyp_11368 h_ne_hyp_148 h_lt_hyp_1864 polynomial_rings_eq_lem_774 hq₀ core_arithmetic_eq_lem_3242 h_step_hyp_60940 h_le_hyp_3060 h_le_hyp_8126 (by omega) prod_prop_lem
  obtain ⟨e, R', B₀, he1, h_step_hyp_32862, h_le_hyp_8068, hdvd, h_det_hyp_82, huX, h_le_hyp_7042, h_step_hyp_14024, hSB, val_fld_2332⟩ :=
    CoreArithmeticNs326.core_arithmetic_le_of_prime_lem_30 p₀.1.P (R := R) (T := sc.T) (d := (Fintype.card w.D : ℝ)) (β := g.β)
      (M := N₀ * u) h_step_hyp_14068 val_fld_5822 hq₀ hX1 (by positivity) hV1 core_arithmetic_eq_lem_3242 h_le_hyp_2972 h_le_hyp_10588
  have : NeZero B₀ := ⟨h_le_hyp_8068.ne'⟩
  have : NeZero R' := ⟨h_step_hyp_32862.ne'⟩
  have h_le_hyp_6386 : w.artinGaloisDef_1328 ^ 4 * (w.artinGaloisDef_1328 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ h_det_hyp_82
    calc w.artinGaloisDef_1328 ^ 4 * (w.artinGaloisDef_1328 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)
        = 1 * (w.artinGaloisDef_1328 ^ 4 * (w.artinGaloisDef_1328 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) * 1 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨G, h_card_hyp_48, h_step_hyp_26470, h_step_hyp_55716, h_log_le_hyp_542, h_step_hyp_18880, h_step_hyp_61504, h_step_hyp_17152, hGH, -⟩ :=
    AnalyticZeroFree.Field.CoreArithmeticNs3528.sum_eq_zero_of_submodule_card_lem (b := w.matrix_linear_eq_of_mvpoly_poly_lem 1) (c := w.artinGaloisDef_1328) p₀.1.P e R ⌈sc.T ^ 8⌉₊ B₀ R' π
      (w.artinGaloisDef_1328 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) h_step_hyp_28838 he1 h_le_hyp_3738 h_step_hyp_19106 h_le_hyp_6386 h_step_hyp_14024 hdvd (fun _ : towerBound => ()) (ConvexMeasureNs72.measurable_abs_eq_lem_2 ())
  have h_le_hyp_10908 : 1 ≤ G.n := h_step_hyp_55716 ▸ h_step_hyp_14068
  have h_step_hyp_52998 : G.M 0 = (p₀.1.P : ℕ) ^ (2 * e * R) * B₀ := by
    simp only [CoreArithmeticNs3528.M, h_card_hyp_48, h_step_hyp_26470, h_step_hyp_55716, h_step_hyp_18880, Nat.sub_zero]
  have h_step_hyp_57528 : G.PolynomialRingsNs134 = (p₀.1.P : ℕ) ^ (2 * e * R) * R' := by
    simp only [CoreArithmeticNs3528.PolynomialRingsNs134, h_card_hyp_48, h_step_hyp_26470, h_step_hyp_55716, h_step_hyp_61504]
  have h_eq_hyp_2174 : ((G.u : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    simp only [CoreArithmeticNs3528.u, h_card_hyp_48, h_step_hyp_26470]
  have h_le_hyp_4582 : G.M 0 ≤ N₀ * u := h_step_hyp_52998 ▸ hSB
  have h_le_hyp_11844 : ∀ k, G.CoreArithmeticNs3984 k ≤ G.M 0 := CoreArithmeticNs326.core_arithmetic_le_lem_6588 G h_le_hyp_10908
  have h_le_hyp_12490 : ∀ k, G.M k ≤ G.M 0 := CoreArithmeticNs326.core_arithmetic_le_lem_1318 G
  have h_le_hyp_3734 : ∀ k, G.B₀ ≤ G.CoreArithmeticNs3984 k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have h_le_hyp_7160 : ∀ k, G.B₀ ≤ G.M k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have h_eq_hyp_6348 : ((G.M 0 : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ (2 * e * R) * B₀ : ℕ) : ℝ) := by rw [h_step_hyp_52998]
  have h_step_hyp_27264 : 4 * (Fintype.card w.D : ℝ) * g.β * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤
      ((N₀ * u : ℕ) : ℝ) := by rw [h_eq_hyp_6348]; exact val_fld_2332
  have h_le_hyp_7942 : ((G.M 0 : ℕ) : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_4582
  have h_le_hyp_6088 : ((N₀ * u : ℕ) : ℝ) ≤ 2 * ((G.M 0 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ 4 * (Fintype.card w.D : ℝ) * g.β := by
      have := one_le_mul_of_one_le_of_one_le core_arithmetic_eq_lem_3242 h_le_hyp_2972
      linarith only [this]
    have h5 : 0 ≤ ((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ) := by linarith only [h_le_hyp_7942]
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (0 : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by positivity
    linarith only [core_arithmetic_eq_lem_23628, h_step_hyp_27264, h7]
  have hQR : (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) = ((G.PolynomialRingsNs134 : ℕ) : ℝ) := by rw [h_step_hyp_57528]
  have h_le_hyp_7570 : ((G.PolynomialRingsNs134 : ℕ) : ℝ) ≤ ((G.B₀ : ℕ) : ℝ) := by
    rw [← hQR, h_step_hyp_18880]
    have h0 : (0 : ℝ) ≤ (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_left h0 hV1) h_step_hyp_14024
  have h_step_hyp_2130 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n *
      (g.β * sc.T ^ 20) ^ (c₁ + aH) ≤ ((G.PolynomialRingsNs134 : ℕ) : ℝ) := hQR ▸ h_le_hyp_7042
  have h_le_hyp_7576 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 h_le_hyp_7234
  have h32 : 1 ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this core_arithmetic_eq_lem_3242) h_le_hyp_2972
  have h_lt_hyp_922 : 0 ≤ sc.Y ^ sc.n := by positivity
  have h_step_hyp_43626 : sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.B₀ : ℕ) : ℝ) := by
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (le_self_pow₀ h_le_hyp_2972 (by omega)) (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity)
        (by positivity)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, h_mem_hyp_4096]
        _ ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ h_le_hyp_7576 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by gcongr
      _ = 1 * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by ring
      _ ≤ (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by
          gcongr
      _ = _ := by ring
      _ ≤ _ := h_step_hyp_2130.trans h_le_hyp_7570
  have h_step_hyp_57970 : ∀ q : ℕ, G.B₀ ≤ q → q ≤ G.M 0 →
      sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := by
    intro q h1 h2
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by
      have : 0 < q := lt_of_lt_of_le G.core_arithmetic_lt_lem_826 h1
      exact_mod_cast this
    refine ⟨h_step_hyp_43626.trans (by exact_mod_cast h1), ?_⟩
    have h3 : (q : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by
      have : q ≤ N₀ * u := h2.trans h_le_hyp_4582
      exact_mod_cast this
    have h4 := Real.log_le_log polynomial_rings_eq_lem_1442 h3
    have h5 : 0 ≤ (Fintype.card w.D : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left h4 h5).trans diff_on_diff_exists_lem_8
  have h_le_hyp_214 : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := CoreArithmeticNs326.convex_measure_le_lem_2408 h_le_hyp_2972 val_fld_2864.le (by omega)
  have h_le_hyp_1442 : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (val_fld_5822.trans h_step_hyp_35408)
  obtain ⟨h_le_hyp_7136, h_le_hyp_10536, h_le_hyp_6442, h_le_hyp_11560, h_step_hyp_416⟩ := CoreArithmeticNs326.core_arithmetic_le_lem_3690 (a := a) (cH := cH) (aH := aH) (c := c)
    h_le_hyp_13692 h_step_hyp_55652 hΛ h_mem_hyp_4096 (by omega) (by omega) (by omega)
  let prop_fld_1632 : CoreArithmeticNs3364 := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.computable_exists_lem_38, sc.core_arithmetic_le_lem_838, sc.log_le_fld_60, sc.artin_galois_le_lem_1846, h_le_hyp_7136, by positivity, h_le_hyp_10536, by positivity, h_le_hyp_6442, h_le_hyp_11560⟩
  have hee : sc.e ≤ (sc.T ^ (20 * CoreArithmeticNs966))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  obtain ⟨h_le_hyp_322, h_le_hyp_7892, h_le_hyp_11672, h_le_hyp_7236⟩ := CoreArithmeticNs326.core_arithmetic_le_lem_5344 (G := sc.G) (e := sc.e) (CoreArithmeticNs966 := CoreArithmeticNs966) (mvpoly_poly_det_exists_lem_2 := mvpoly_poly_det_exists_lem_2)
    (c := c) h_le_hyp_13692 h_step_hyp_55652 hΛ sc.polynomial_rings_le_lem_1844 sc.polynomial_rings_lt_lem_40 sc.prop_fld_1558 hee (by omega) (by omega) (by omega) (by omega)
  let sc' : CoreArithmeticNs3364 := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * CoreArithmeticNs966))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ mvpoly_poly_det_exists_lem_2), sc.lo,
    sc.Y, sc.computable_exists_lem_38, sc.core_arithmetic_le_lem_838, sc.log_le_fld_60.trans h_le_hyp_12366, sc.artin_galois_le_lem_1846.trans h_le_hyp_12366, h_le_hyp_322, by positivity, h_le_hyp_7892, by positivity,
    h_le_hyp_11672, h_le_hyp_7236⟩
  have h_le_hyp_3334 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← h_mem_hyp_4096]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_eq_hyp_6304 : w.ArtinGaloisNs2642 cH prop_fld_1632 g (sc.T ^ a) := by
    have h_le_hyp_2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, h_mem_hyp_4096]
        _ ≤ (g.β * sc.T) ^ c := h_le_hyp_8634 _ (by omega)
    exact ⟨⟨hK.trans h_step_hyp_35408, h_le_hyp_7728.trans h_step_hyp_35408, h_le_hyp_3334.trans h_step_hyp_55652, h_le_hyp_2.trans hlo, h_le_hyp_2.trans hΛ, h_step_hyp_57014,
      CoreArithmeticNs326.core_arithmetic_le_lem_4248 h_step_hyp_14172 (inv_anti₀ (by positivity) h_le_hyp_3334), h_mem_hyp_2592⟩,
      CombinatoricsGraphNs232.ArtinGaloisNs718.mono w (inv_anti₀ (by positivity) h_le_hyp_3334) h_step_hyp_37880, h_le_hyp_13716.trans h_step_hyp_35408⟩
  have matrix_eq_zero_lem_168 : ∀ (q : ℕ) [NeZero q] (τ' : L ≃ₐ[ℚ] L) (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.ConvexMeasureNs1206 prop_fld_1632 τ' q (CoreArithmeticNs812.S r τ').convex_measure_eq_lem_2594) := by
    intro q _ τ' r h1 h2
    exact hF w τ' prop_fld_1632 g (sc.T ^ a) h_step_hyp_35408 le_rfl h_eq_hyp_6304 (pow_le_pow_right₀ h_le_hyp_1442 (by omega))
      (inv_anti₀ (by positivity) (h_le_hyp_3334.trans h_step_hyp_55652)) le_rfl _ q (WittSubspaceNs8.measurable_lt_lem_22 _ (CoreArithmeticNs812.val_le_lem_24 r τ'))
      (WittSubspaceNs8.convex_measure_le_lem_3280 _) (WittSubspaceNs8.convex_measure_le_lem_1214 _) h1 h2
  have h_le_hyp_9864 : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.CoreArithmeticNs3984 k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.CoreArithmeticNs3984 k : ℕ) ≤ sc.T := fun k => h_step_hyp_57970 _ (h_le_hyp_3734 k) (h_le_hyp_11844 k)
  have hMk : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.M k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.M k : ℕ) ≤ sc.T := fun k => h_step_hyp_57970 _ (h_le_hyp_7160 k) (h_le_hyp_12490 k)
  let MatrixLinearNs1768 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc'.ω τ' (G.CoreArithmeticNs3984 k) sc'.n (CoreArithmeticNs812.S r τ').convex_measure_eq_lem_2594
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (matrix_eq_zero_lem_168 (G.CoreArithmeticNs3984 k) τ' r (h_le_hyp_9864 k).1 (h_le_hyp_9864 k).2)).toArtinGaloisNs814
  let MatrixLinearNs1444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc'.ω τ' (G.M k) sc'.n (CoreArithmeticNs812.S r τ').convex_measure_eq_lem_2594
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (matrix_eq_zero_lem_168 (G.M k) τ' r (hMk k).1 (hMk k).2)).toArtinGaloisNs814
  have h_ne_zero_hyp_798 : g.β ≠ 0 := h_ne_zero_hyp_1696.ne'
  obtain ⟨matrix_linear_exists_lem_574, matrix_linear_exists_of_card_lem_4, h_step_hyp_43804, h_step_hyp_2226, h_step_hyp_59464, h_step_hyp_34128, h_step_hyp_58296, h_step_hyp_468, h_step_hyp_47334, h_step_hyp_31980⟩ :=
    CoreArithmeticNs326.core_arithmetic_le_of_log_lem_20 (T := sc.T) (β := g.β) (Y := sc.Y) (d := (Fintype.card w.D : ℝ)) (artinGaloisDef_1328 := w.artinGaloisDef_1328)
      (n := sc.n) (R := R) (a := a) (cH := cH) (aH := aH) (mvpoly_poly_det_exists_lem_2 := mvpoly_poly_det_exists_lem_2) (CoreArithmeticNs966 := CoreArithmeticNs966) (c := c) h_le_hyp_13692 h_le_hyp_2972 core_arithmetic_eq_lem_3242 h_step_hyp_60940 h_ne_hyp_148
      h_lt_hyp_1864 h_step_hyp_14068 hRT h_le_hyp_11368 (hlo.trans h_eq_hyp_9586.1) sc.core_arithmetic_le_lem_838 sc.log_le_fld_60 ha h_mem_hyp_4096 h_diff_on_diff_hyp_6 (by omega) (by omega)
  have h_le_hyp_4188 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by rw [← pow_mul]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_1398 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
          gcongr; exact CoreArithmeticNs326.convex_measure_le_lem_2408 h_le_hyp_2972 val_fld_2864.le (by norm_num)
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := h_le_hyp_8634 _ (by omega)
  have h_step_hyp_41046 : ((G.n : ℕ) : ℝ) = (R : ℝ) := by rw [h_step_hyp_55716]
  have h_step_hyp_61750 : 1 ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ h_le_hyp_7576
  have h_le_hyp_14442 : 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ h_det_hyp_82
    calc 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β
        = 1 * 1 * (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) := by ring
      _ ≤ _ := by gcongr
  have h_step_hyp_41672 : ArtinGaloisNs1314 c₁ sc' g (sc.T ^ 20) := ⟨hK.trans h_le_hyp_12366, h_le_hyp_7728.trans h_le_hyp_12366, h_le_hyp_4188.trans h_step_hyp_55652, h_le_hyp_1398.trans hlo,
    h_le_hyp_1398.trans hΛ, h_step_hyp_57014, CoreArithmeticNs326.core_arithmetic_le_lem_4248 h_step_hyp_14172 (inv_anti₀ (by positivity) h_le_hyp_4188), h_mem_hyp_2592⟩
  have h_step_hyp_14164 : G.MatrixLinearNs364 w c₁ sc' g p₀ τ₀ τ₁ ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ :=
    { exp_eventually_lem_18 := ⟨⟨⟨by
          show (sc.T ^ (20 * CoreArithmeticNs966))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
          rw [← pow_mul]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)), le_rfl⟩, h_step_hyp_41672⟩,
        h_step_hyp_41672, CombinatoricsGraphNs232.ArtinGaloisNs718.mono w (inv_anti₀ (by positivity) h_le_hyp_4188) h_step_hyp_37880, h_le_hyp_13716.trans h_le_hyp_12366⟩
      prop_fld_8 := h_card_hyp_48.symm
      prop_fld_1742 := by
        intro k hk
        rw [h_step_hyp_55716, h_step_hyp_17152]
        exact h_step_hyp_24270 k (h_step_hyp_55716 ▸ hk)
      prop_fld_2394 := by rw [h_card_hyp_48]; exact hq₀.trans h_le_hyp_12366
      inj_le_lem_42 := h_step_hyp_55716 ▸ h_le_hyp_3060
      card_le := by rw [h_step_hyp_41046]; exact matrix_linear_exists_lem_574
      card_le_fld_26 := by
        show (sc.T ^ 20) ^ c₁ ≤ ((G.u : ℕ) : ℝ)
        rw [h_eq_hyp_2174]
        refine le_trans ?_ h_det_hyp_82
        calc (sc.T ^ 20) ^ c₁ ≤ (sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ h_le_hyp_7234 (by omega)
          _ = (sc.T ^ 20) ^ (c₁ + aH) * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      card_le_fld_20 := by
        show 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / ((G.u : ℕ) : ℝ) ≤ g.β⁻¹
        have hu0 : (0 : ℝ) < ((G.u : ℕ) : ℝ) := by exact_mod_cast pow_pos G.q₀.2.pos _
        rw [h_step_hyp_41046, div_le_iff₀ hu0, ← div_eq_inv_mul, le_div_iff₀ h_ne_zero_hyp_1696, h_eq_hyp_2174]
        exact h_le_hyp_14442
      artin_galois_ne_lem_14 := by
        intro P hP
        show 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / ((G.PolynomialRingsNs134 : ℕ) : ℝ) ≤ g.β⁻¹ / 8
        have h_step_hyp_49020 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) (sc.computable_exists_lem_38 P hP).2 _
        have h1 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤
            ((G.PolynomialRingsNs134 : ℕ) : ℝ) := by
          refine le_trans ?_ h_step_hyp_2130
          calc 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n
              = 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n * 1 := by ring
            _ ≤ _ := by gcongr
        have h_ne_zero_hyp_604 : (0 : ℝ) < ((G.PolynomialRingsNs134 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.PolynomialRingsNs134)
        rw [h_step_hyp_41046, div_le_iff₀ h_ne_zero_hyp_604]
        have h2 : 4 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n =
            g.β⁻¹ / 8 * (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n) := by
          field_simp
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      prop_fld_1504 := by
        show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((G.PolynomialRingsNs134 : ℕ) : ℝ)
        refine le_trans ?_ h_step_hyp_2130
        calc sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ = 1 * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ := by ring
          _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h32 h_lt_hyp_922) (pow_le_pow_right₀ h_le_hyp_7576 (by omega))
              (by positivity) (by positivity)
      size_le := by
        show ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) ≤
          sc.T ^ 20
        exact CoreArithmeticNs326.log_le_lem_1434 G h_le_hyp_13692 (by rw [h_step_hyp_41046]; exact hRT) (by positivity) h_le_hyp_4582
          (by exact_mod_cast h_le_hyp_7570) diff_on_diff_exists_lem_8
      val_fld_4774 := by positivity
      share := by rw [h_step_hyp_41046]; exact matrix_linear_exists_of_card_lem_4
      card_le_fld_24 := by rw [h_step_hyp_41046]; exact h_step_hyp_43804
      prop_fld_4 := one_le_pow₀ h_le_hyp_1442
      log_le_fld_8 := h_step_hyp_59464
      card_le_fld_4 := by rw [h_step_hyp_41046]; exact le_max_of_le_right h_step_hyp_34128
      card_le_fld_16 := by rw [h_step_hyp_41046]; exact h_step_hyp_2226
      card_le_fld_6 := by rw [h_step_hyp_41046]; exact le_max_of_le_right h_step_hyp_58296 }
  have h_le_hyp_9536 : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * CoreArithmeticNs966))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
  have h_eq_hyp_7670 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ mvpoly_poly_det_exists_lem_2) :=
    le_max_of_le_right (h_step_hyp_416.trans (pow_le_pow_right₀ h_mem_hyp_3552 (by omega)))
  have h_eq_hyp_4374 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ g.β⁻¹ * ((G.M 0 : ℕ) : ℝ) := by
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β ≤ ((G.M 0 : ℕ) : ℝ) := by
      have hB : ((G.B₀ : ℕ) : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_7160 0
      refine le_trans ?_ (h_step_hyp_2130.trans (h_le_hyp_7570.trans hB))
      have hR' : (10 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
      calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β
          = 10 * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * 1 := by ring
        _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
          gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ h_ne_zero_hyp_1696]
    exact h1
  have hJ' : ∀ τ' : L ≃ₐ[ℚ] L, ∃ J' : w.ConvexMeasureNs1206 sc' τ' (G.M 0) (CoreArithmeticNs812.S R τ').convex_measure_eq_lem_2594, J'.Y = (MatrixLinearNs1444 G.n 0 τ').Y := by
    intro τ'
    obtain ⟨J₁, hJ₁⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (sc' := sc')
      (Classical.choice (matrix_eq_zero_lem_168 (G.M 0) τ' G.n (hMk 0).1 (hMk 0).2)) rfl rfl rfl rfl h_le_hyp_12366 h_le_hyp_9536 h_eq_hyp_7670 le_rfl h_eq_hyp_4374
    obtain ⟨J₂, h_le_hyp_5118⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_19904 w J₁ (by rw [h_step_hyp_55716])
    exact ⟨J₂, h_le_hyp_5118.trans hJ₁⟩
  choose J' h_step_hyp_45874 using hJ'
  have hN2 : (G.N : ℝ) ≤ 2 * sc.T ^ 8 := by
    rw [h_log_le_hyp_542]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    have h_dvd_hyp_98 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ val_fld_5822
    linarith
  refine ⟨sc', G, h_step_hyp_55716, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, MatrixLinearNs1768, MatrixLinearNs1444,
    h_step_hyp_14164, h_card_hyp_48, h_le_hyp_4582, ?_, ?_, rfl, by rw [h_log_le_hyp_542]; exact Nat.le_ceil _, hN2, h_step_hyp_19836 20 (by omega), h_step_hyp_31980,
    by positivity, by rw [h_step_hyp_41046]; exact h_step_hyp_468, h_step_hyp_47334, inv_anti₀ (by positivity) (h_step_hyp_19836 40 (by omega)),
    rfl, rfl, rfl, rfl, h_le_hyp_12366, hee, le_max_left _ _, h_mem_hyp_2884, h_eq_hyp_4374, ?_, ?_, ⟨J', h_step_hyp_45874⟩⟩
  · show (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤ g.β⁻¹ / 4 * ((N₀ * u : ℕ) : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ h_ne_zero_hyp_1696]
    linarith only [h_step_hyp_27264]
  · refine ⟨((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)), by positivity, ?_, ?_⟩
    · have h_mem_hyp_2074 : Ideal.span {G.artinGaloisDef_44, (G.S : 𝓞 L)} = Ideal.span {∑ k ∈ Finset.range R,
            (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R} := by
        simp only [CoreArithmeticNs3528.artinGaloisDef_44, CoreArithmeticNs3528.prodDef_2, CoreArithmeticNs3528.s, CoreArithmeticNs3528.S, h_card_hyp_48, h_step_hyp_26470, h_step_hyp_55716, h_step_hyp_17152, Nat.cast_pow, ← pow_mul]
      have hA : (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ))) ^ Fintype.card w.D =
          ((p₀.1.P : ℕ) : ℝ) ^ R := by
        rw [← Real.rpow_natCast _ (Fintype.card w.D), ← Real.rpow_mul (by positivity),
          div_mul_cancel₀ _ (lt_of_lt_of_le one_pos core_arithmetic_eq_lem_3242).ne', Real.rpow_natCast]
      rw [h_mem_hyp_2074, hA]
      exact_mod_cast h_step_hyp_8312 e he1
    · have h_closed_hyp_28 : w.artinGaloisDef_1328 ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) h_lt_hyp_1864 2
      have h_step_hyp_29340 : 4 * sc.T ^ 50 ≤ sc.T ^ c := by
        calc 4 * sc.T ^ 50 ≤ sc.T * sc.T ^ 50 := by gcongr; linarith
          _ = sc.T ^ 51 := by ring
          _ ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
      have val_fld_4070 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      calc (G.N : ℝ) * w.artinGaloisDef_1328 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ * sc.T ^ 40
          ≤ (2 * sc.T ^ 8) * sc.T ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ *
            sc.T ^ 40 := by gcongr
        _ = (4 * sc.T ^ 50) * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by ring
        _ ≤ sc.T ^ c * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by gcongr
        _ = sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ / 2 := by ring
        _ ≤ (u : ℝ) * N₀ / 2 := by gcongr
        _ = ((N₀ * u : ℕ) : ℝ) / 2 := by push_cast; ring
        _ ≤ ((G.M 0 : ℕ) : ℝ) := by linarith only [h_le_hyp_6088]
  · intro r k τ' X hX
    exact CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w (Classical.choice (matrix_eq_zero_lem_168 (G.CoreArithmeticNs3984 k) τ' r (h_le_hyp_9864 k).1 (h_le_hyp_9864 k).2)) hX
  · intro Γ Z IsConvexMeasureExistsPred82 hH r k τ' X hX
    rw [convex_measure_eq_lem_500]
    exact CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_148 w (Classical.choice (matrix_eq_zero_lem_168 (G.M k) τ' r (hMk k).1 (hMk k).2)) h_lt_hyp_1864 hX IsConvexMeasureExistsPred82 hH

end AnalyticZeroFree.Field.Quantitative

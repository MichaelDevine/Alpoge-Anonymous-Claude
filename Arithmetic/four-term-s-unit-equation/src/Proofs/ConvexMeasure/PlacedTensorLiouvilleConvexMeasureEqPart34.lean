module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs744
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTendsto14
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableEq16

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 FilteredRingGrading
namespace Closed2
namespace ConvexMeasureNs744
variable {T : Closed2}

theorem convex_measure_eq_lem_2418 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (A ⊔ B) + T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (A ⊓ B) = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 A + T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 B :=
  ConvexMeasureNs1682.convex_measure_eq_lem_3024 (N := T.toConvexMeasureNs1682) ⟨A, hA⟩ ⟨B, hB⟩

theorem abs_le_lem_2374 (F G : T.toConvexMeasureNs1682.X) : |T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 F.pt.1 - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 G.pt.1| ≤ dist F G := by
  have h := (ConvexMeasureNs2062.abs_le_lem_772 F.pt G.pt).trans (Chain2.cont_le_lem_22 F G)
  rwa [card_eq_lem_390, Real.sqrt_one, one_mul] at h

theorem abs_le_lem_84 {S : T.Sub Unit} (hS : T.ConvexMeasureNs26 S) (F G : T.toConvexMeasureNs1682.X) :
    |T.convexMeasureDef_562 S F.pt.1 - T.convexMeasureDef_562 S G.pt.1| ≤ dist F G := by
  have h₁ := card_le_lem_844 hS F.pt.2 G.pt.2
  have h₂ := card_le_lem_844 hS G.pt.2 F.pt.2
  have h₃ := convex_measure_le_lem_418 F G
  have h₄ := convex_measure_le_lem_418 G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem convex_measure_eq_lem_3062 {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.convexMeasureDef_562 T.o n = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n := by
  simpa [matrix_mem_lem_262] using card_mem_lem_6 (ι := Unit) hn

theorem convex_measure_le_lem_2952 {φ : ℝ} (hφ : 0 ≤ φ) : T.Bounded2 T.o φ :=
  ⟨T.polynomial_rings_le_lem_388 φ hφ _ convex_measure_le_lem_1412, (convex_measure_mem_lem_46 convex_measure_le_lem_1412).ge.trans (convex_measure_le_lem_3892 (neg_nonpos.2 hφ) convex_measure_le_lem_1412)⟩

theorem convex_measure_eq_lem_1074 {S : T.Sub Unit} (hS : T.ConvexMeasureNs26 S) {φ M : ℝ} (h : φ ≤ M) :
    T.tensorPower (-M) S ⊓ T.tensorPower (-φ) T.o = T.tensorPower (-φ) S := by
  have pure := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [matrix_mem_lem_262] at pure
  rw [show -φ = -M + (M - φ) by ring, core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_1412, core_arithmetic_eq_lem_15122 _ _ hS.1,
    ← convex_measure_eq_lem_2640 _ hS.1 (T.submodule_lt_lem_10 _ _ convex_measure_le_lem_1412), pure]

private theorem convex_measure_eq_lem_1046 {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.ConvexMeasureNs26 S) (hG : G ∈ T.L Unit) (hn : n ∈ T.L Unit)
    (hb : T.Bounded2 n φ) (hM : φ ≤ M) (low : T.tensorPower (-φ) S ≤ G) (high : G ≤ T.tensorPower (-M) S ⊔ T.tensorPower φ T.o) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊓ G) = T.convexMeasureDef_562 S n + (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (G ⊓ T.tensorPower φ T.o) - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.tensorPower φ T.o) +
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.tensorPower (-φ) S ⊔ T.tensorPower φ T.o) - φ * T.artinGaloisDef_56 S) := by
  have hE : T.tensorPower φ T.o ∈ T.L Unit := tendsto_mem_lem_8 φ convex_measure_mem_lem_450
  have hW : T.tensorPower (-φ) S ⊔ T.tensorPower φ T.o ∈ T.L Unit := by
    simpa only [matrix_mem_lem_262] using T.prop_fld_1992 φ _ (T.submodule_lt_lem_10 (-φ) S hS.1)
  have meet : n ⊓ G ⊔ T.tensorPower φ T.o = n ⊓ (T.tensorPower (-φ) S ⊔ T.tensorPower φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.tensorPower φ T.o) ≤ T.tensorPower (-φ) T.o ⊓ (T.tensorPower (-M) S ⊔ T.tensorPower φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.tensorPower (-φ) S ⊔ T.tensorPower φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, convex_measure_eq_lem_1074 hS hM]
  have h₁ := convex_measure_eq_lem_2418 ((T.L Unit).inf_mem hn hG) hE
  have h₂ := convex_measure_eq_lem_2418 hn hW
  have h₃ := (convex_measure_mem_lem_230 hS hn φ).2
  rw [← convex_measure_eq_lem_3988 hS hn hb.2, matrix_mem_lem_262] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] {P : T.ConvexMeasureNs744 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem ConvexMeasureNs2106.convex_measure_eq_lem_5196 (h : P.ConvexMeasureNs2106 s G) (hs : ConvexMeasureNs504 s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.Bounded2 n φ) (e : s (-φ) = s φ) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊓ G) - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.o ⊓ G) = T.convexMeasureDef_562 (P.IsPolynomialRingsExistsPred102 (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.convex_measure_exists_lem_244
  have high : G ≤ T.tensorPower (-(R + φ)) (P.IsPolynomialRingsExistsPred102 (s φ)) ⊔ T.tensorPower φ T.o := h.core_arithmetic_le_lem_5160 fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((submodule_abs_le_lem_32 _ (P.convex_measure_le_lem_2116 _) convex_measure_le_lem_1412).2 (P.matrix_le_lem_110 _)).trans
        (convex_measure_le_lem_3892 (by linarith) convex_measure_le_lem_1412)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((submodule_abs_le_lem_32 _ (P.convex_measure_le_lem_2116 _) (P.convex_measure_le_lem_2116 _)).2 (P.IsPolynomialRingsExistsPred102.monotone (e ▸ hs.anti h₁))).trans
        (convex_measure_le_lem_3892 (by linarith) (P.convex_measure_le_lem_2116 _))).trans le_sup_left
    · rw [top β h₂, P.matrix_eq_lem_1346, convex_measure_mem_lem_446]
      exact bot_le
  have hM : φ ≤ R + φ := le_add_of_nonneg_left hR
  rw [convex_measure_eq_lem_1046 (P.pure _) (h.convex_measure_mem_lem_458 hs) hn hb hM (h.le φ) high,
    convex_measure_eq_lem_1046 (P.pure _) (h.convex_measure_mem_lem_458 hs) convex_measure_mem_lem_450 (convex_measure_le_lem_2952 hφ) hM (h.le φ) high, convex_measure_eq_zero_lem_446 (P.pure _)]
  ring

variable (P) in
def IsConvexMeasureEqZeroPred24 (y : FilteredRingGrading 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.convexMeasureDef_562 (P.IsPolynomialRingsExistsPred102 (y.step β)) n - if β < 0 then T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n else 0

theorem convex_measure_eq_zero_lem_430 {y : FilteredRingGrading 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.IsConvexMeasureEqZeroPred24 y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [IsConvexMeasureEqZeroPred24, h₂, P.core_arithmetic_eq_lem_14748, convex_measure_eq_lem_3062 hn, ite_eq_left h₁, sub_self]
  · rw [IsConvexMeasureEqZeroPred24, h₂, P.matrix_eq_lem_1346, card_abs_eq_zero_lem_12 hn, ite_eq_right h₁.not_gt, sub_self]

private def IsIntegrableIntegralLePred (F : T.toConvexMeasureNs1682.X) (n : T.Sub Unit) (ξ : ℝ≥0) (a : ℝ) : ℝ :=
  T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊓ T.tensorPower (ξ * a) F.pt.1) - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.o ⊓ T.tensorPower (ξ * a) F.pt.1) -
    if a < 0 then T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n else 0

private theorem integral_eq_lem_428 (F H : T.toConvexMeasureNs1682.X) {ξ : ℝ≥0} (hξ : 0 < ξ) :
    (dist Chain2.o F ^ 2 - dist H F ^ 2) / (2 * ξ) = ∫ a, IsIntegrableIntegralLePred F H.pt.1 ξ a := by
  have h_step_hyp_30254 : (0 : ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt) -
    val ((Chain2.o : T.toConvexMeasureNs1682.X).pt ⊓ ConvexMeasureNs1242.shift β F.pt) -
      if 0 < β then val H.pt - val (Chain2.o : T.toConvexMeasureNs1682.X).pt else 0) (-ξ)
  rw [← Chain2.integral_lt_lem_12, inv_neg, abs_neg, abs_of_pos (inv_pos.2 h_step_hyp_30254), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign : 0 < -(ξ : ℝ) * a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h h_step_hyp_30254.le, mul_neg_of_pos_of_neg h_step_hyp_30254⟩
  have base : val (Chain2.o : T.toConvexMeasureNs1682.X).pt = 0 := ConvexMeasureNs1242.log_card_sum_le_lem_70
  have shift : T.tensorPower (ξ * a) F.pt.1 = (ConvexMeasureNs1242.shift (-ξ * a) F.pt).1 := by rw [convex_measure_eq_lem_2992, neg_mul, neg_neg]
  simp only [IsIntegrableIntegralLePred, sign, base, sub_zero, shift, ← convex_measure_eq_lem_6564]
  rfl

private theorem measurable_prop_lem_84 (F : T.toConvexMeasureNs1682.X) (hn : n ∈ T.L Unit) (ξ : ℝ≥0) :
    Measurable (IsIntegrableIntegralLePred F n ξ) := by
  have anti : ∀ m ∈ T.L Unit, Antitone fun a : ℝ => T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (m ⊓ T.tensorPower (ξ * a) F.pt.1) := fun m hm a b h =>
    convex_measure_le_lem_2628 ((T.L Unit).inf_mem hm (tendsto_mem_lem_8 _ F.pt.2)) ((T.L Unit).inf_mem hm (tendsto_mem_lem_8 _ F.pt.2))
      (inf_le_inf_left m (convex_measure_le_lem_3892 (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.prop_fld_1106 _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ convex_measure_mem_lem_450).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem abs_le_lem_2220 (F H : T.toConvexMeasureNs1682.X) (ξ : ℝ≥0) (a : ℝ) :
    |IsIntegrableIntegralLePred F H.pt.1 ξ a| ≤ 2 * dist H Chain2.o := by
  have h₁ := (ConvexMeasureNs2062.abs_le_lem_772 _ _).trans ((ConvexMeasureNs2062.mono_le_lem_122 H.pt (Chain2.o : T.toConvexMeasureNs1682.X).pt
    ⟨_, tendsto_mem_lem_8 (ξ * a) F.pt.2⟩).trans (Chain2.cont_le_lem_22 H Chain2.o))
  have h₂ := abs_le_lem_2374 H Chain2.o
  rw [card_eq_lem_390, Real.sqrt_one, one_mul] at h₁
  rw [show T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (Chain2.o : T.toConvexMeasureNs1682.X).pt.1 = 0 from T.toConvexMeasureNs1682.convex_measure_eq_zero_lem_570 Unit, sub_zero] at h₂
  have h₃ : |if a < 0 then T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 H.pt.1 else 0| ≤ dist H Chain2.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [IsIntegrableIntegralLePred, ← convex_measure_eq_lem_6564, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

variable {y : FilteredRingGrading 𝔏} {F : T.toConvexMeasureNs1682.X} {ξ : ℝ≥0} {φ : ℝ}

private theorem convex_measure_eq_lem_5958 (hy : (range y.step).Finite) (h : P.ConvexMeasureNs2106 (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    (hn : n ∈ T.L Unit) (hφ : 0 ≤ φ) (hb : T.Bounded2 n φ) {a : ℝ} (e₁ : y.step (a - φ / ξ) = y.step a)
    (e₂ : y.step (a + φ / ξ) = y.step a) : IsIntegrableIntegralLePred F n ξ a = P.IsConvexMeasureEqZeroPred24 y n a := by
  have h_step_hyp_30254 : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := convex_measure_eq_lem_3180 (abs_eq_lem_826 hy ξ)
  have step : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [convex_measure_eq_lem_7182 hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.tensorPower hs (-(ξ * a))).convex_measure_eq_lem_5196 (hs.core_arithmetic_prop_lem_12 _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [IsIntegrableIntegralLePred, this, IsConvexMeasureEqZeroPred24]

variable {γ : ℝ≥0 → T.toConvexMeasureNs1682.X} {c : ℝ}

private theorem integral_eq_lem_38 (hy : (range y.step).Finite) (h : ∀ ξ, P.ConvexMeasureNs2106 (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = Chain2.o) (H : T.toConvexMeasureNs1682.X) (hφ : 0 ≤ φ) (hb : T.Bounded2 H.pt.1 φ) :
    convexMeasureDef_398 γ H = ∫ β, P.IsConvexMeasureEqZeroPred24 y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (convex_measure_eq_lem_3180 hy).convex_measure_exists_lem_244
  have small : Tendsto (fun ξ : ℝ≥0 => φ / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine core_arithmetic_eq_of_tendsto_lem_2 (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => IsIntegrableIntegralLePred (γ ξ) H.pt.1 ξ) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H Chain2.o)
    (.of_forall fun ξ => (measurable_prop_lem_84 _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [tendstoDef_14, h₀, integral_eq_lem_428 _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha]
      exact abs_le_lem_2220 _ _ _ _
    have h₁ : φ / ξ ≤ φ := div_le_self hφ hξ
    have h₂ : 0 ≤ φ / ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [convex_measure_eq_lem_5958 hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), convex_measure_eq_zero_lem_430 H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [convex_measure_eq_lem_5958 hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), convex_measure_eq_zero_lem_430 H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [convex_measure_eventually_lem_144 hy] with a ha
    have l₁ : Tendsto (fun ξ : ℝ≥0 => a - φ / ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂ : Tendsto (fun ξ : ℝ≥0 => a + φ / ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (convex_measure_eq_lem_5958 hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm

theorem integrable_eq_lem_216 (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.IsConvexMeasureEqZeroPred24 y n) := by
  have int := integrable_eq_lem_136 hy (fun S => T.convexMeasureDef_562 (P.IsPolynomialRingsExistsPred102 S) n - val S * T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n)
    (by rw [P.matrix_eq_lem_1346, card_abs_eq_zero_lem_12 hn, CoreArithmeticExtendNs4.val_bot, zero_mul, sub_self])
    (by rw [P.core_arithmetic_eq_lem_14748, convex_measure_eq_lem_3062 hn, ← mass_2, P.convex_measure_eq_lem_1214, one_mul, sub_self])
  refine (int.add ((convex_measure_eq_lem_3180 hy).integrable_eq_lem_70.mul_const (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n))).congr (.of_forall fun β => ?_)
  simp only [Pi.add_apply, core_arithmetic_eq_of_matrix_lem_476, IsConvexMeasureEqZeroPred24, P.convex_measure_eq_lem_1214]
  split_ifs <;> ring

private theorem integral_eq_of_cont_lem_10 (hy : (range y.step).Finite) :
    Continuous fun H : T.toConvexMeasureNs1682.X => ∫ β, P.IsConvexMeasureEqZeroPred24 y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (convex_measure_eq_lem_3180 hy).convex_measure_exists_lem_244
  refine (LipschitzWith.of_dist_le' (K := 2 * R * 2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (integrable_eq_lem_216 hy H.pt.2) (integrable_eq_lem_216 hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (abs_le_lem_84 (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (abs_le_lem_2374 H H')
      rw [indicator_of_mem hβ, IsConvexMeasureEqZeroPred24, IsConvexMeasureEqZeroPred24, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, convex_measure_eq_zero_lem_430 H.pt.2 off, convex_measure_eq_zero_lem_430 H'.pt.2 off, sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem integral_eq_lem_344 (hy : (range y.step).Finite) (h : ∀ ξ, P.ConvexMeasureNs2106 (ξ • y).step (γ ξ).pt.1)
    (convex_measure_eq_lem_4730 : CoreArithmeticNs1718 γ c) (h₀ : γ 0 = Chain2.o) (H : T.toConvexMeasureNs1682.X) : convexMeasureDef_398 γ H = ∫ β, P.IsConvexMeasureEqZeroPred24 y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := tendsto_eq_lem_608 H
  refine tendsto_nhds_unique ((convex_measure_eq_lem_4730.convex_measure_eq_of_cont_lem_12.tendsto H).comp lim)
    ((((integral_eq_of_cont_lem_10 hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := convex_measure_le_lem_2952 (T := T) (Nat.cast_nonneg φ)
  refine (integral_eq_lem_38 hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩

end ConvexMeasureNs744
end Closed2
end PlacedTensorLiouville

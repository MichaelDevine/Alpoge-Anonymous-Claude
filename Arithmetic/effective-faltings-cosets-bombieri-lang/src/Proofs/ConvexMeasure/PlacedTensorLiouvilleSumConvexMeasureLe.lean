module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoEq12
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38
public import Proofs.MatrixLinear.PlacedTensorLiouvilleLogExpAbs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342} {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)
  {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (𝔘 : CoreArithmeticExtendNs4.TensorLiouvilleNs12 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem convex_measure_le_lem_568 (A : MatrixLinearNs110) (_J : ℕ) : mass_2 (A.M.Sub Unit) ≤ 1 := A.mass.le
def IsSubmoduleIffPred (lam : ℕ → ℕ) (y : ℕ → A.M.F) : FilteredRingGrading 𝔏 :=
  (𝔘.core_arithmetic_eq_lem_13310 1 (convex_measure_le_lem_568 A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure MatrixLinearNs364 (σ : ConvexMeasureNs1342) (lam : ℕ → ℕ) : Prop where
  tendsto_eq_lem_376 : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem MatrixLinearNs364.matrix_linear_ne_zero_lem_18 (hl : MatrixLinearNs364 σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tendsto_eq_lem_376.eventually_ne_atTop 0

private theorem convex_measure_mem_lem_332 (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) :
    tensorLiouvilleDef_126 (IsSubmoduleIffPred 𝔘 lam y) (IsSubmoduleIffPred 𝔘 lam z) = tendstoDef_26 σ.𝒰 (fun J => tensorLiouvilleDef_126 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.core_arithmetic_eq_lem_13310 1 (convex_measure_le_lem_568 A)).choose (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        IsSubmoduleIffPred 𝔘 lam y ⊞₂ IsSubmoduleIffPred 𝔘 lam z ∧
      ∀ a, (IsSubmoduleIffPred 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.core_arithmetic_eq_lem_13310 1 (convex_measure_le_lem_568 A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 (hy.computable_exists_lem_38 J), FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 (hz.computable_exists_lem_38 J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩

theorem convex_measure_mem_lem_424 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (β : ℝ) :
    (IsSubmoduleIffPred 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(convex_measure_mem_lem_332 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.core_arithmetic_eq_lem_25524 (hl.matrix_linear_ne_zero_lem_18.mono fun J matrix_eq_zero_lem_168 => FilteredRingGrading.convex_measure_eq_lem_1524 matrix_eq_zero_lem_168 _ _)
theorem convex_measure_le_lem_1098 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) {b β : ℝ} (h : b < β) :
    (IsSubmoduleIffPred 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (convex_measure_mem_lem_424 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem convex_measure_le_lem_2906 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (IsSubmoduleIffPred 𝔘 lam y).step β := by
  rw [convex_measure_mem_lem_424 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem convex_measure_prop_lem_852 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) : (IsSubmoduleIffPred 𝔘 lam y).ConvexMeasureNs78 c where
  low a ha := by
    refine top_le_iff.1 (𝔘.tensor_liouville_eq_lem_266.ge.trans (le_trans (𝔘.core_arithmetic_eq_lem_25524 ?_).le (convex_measure_le_lem_2906 𝔘 hl hy a)))
    filter_upwards [hl.matrix_linear_ne_zero_lem_18] with J matrix_eq_zero_lem_168
    rw [← FilteredRingGrading.convex_measure_eq_lem_1524 matrix_eq_zero_lem_168, (hy.computable_exists_lem_38 J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((convex_measure_le_lem_1098 𝔘 hl hy h₂).trans ((𝔘.core_arithmetic_eq_lem_25524 ?_).trans 𝔘.tensor_liouville_exists_lem_110).le)
    filter_upwards [hl.matrix_linear_ne_zero_lem_18] with J matrix_eq_zero_lem_168
    rw [← FilteredRingGrading.convex_measure_eq_lem_1524 matrix_eq_zero_lem_168, (hy.computable_exists_lem_38 J).high b h₁, Pi.bot_apply]
theorem tendsto_eq_lem_532 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) :
    Tendsto (fun J => tensorLiouvilleDef_126 (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (tensorLiouvilleDef_126 (IsSubmoduleIffPred 𝔘 lam y) (IsSubmoduleIffPred 𝔘 lam z))) := by
  have bound : ∀ J, |tensorLiouvilleDef_126 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (abs_le_lem_606 _ _).trans (mul_le_mul ((hy.computable_exists_lem_38 J).abs_le_lem_2132 c.cast_nonneg (convex_measure_le_lem_568 A J))
      ((hz.computable_exists_lem_38 J).abs_le_lem_2132 c.cast_nonneg (convex_measure_le_lem_568 A J)) (convex_measure_eq_zero_lem_728 _) c.cast_nonneg)
  rw [(convex_measure_mem_lem_332 𝔘 hy hz).1]
  refine (tendsto_eq_lem_214 σ.𝒰 (.of_forall bound)).congr' (hl.matrix_linear_ne_zero_lem_18.mono fun J _ => ?_)
  simp only [convex_measure_le_lem_1476, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem convex_measure_eq_lem_3550 (hl : MatrixLinearNs364 σ lam) : (IsSubmoduleIffPred 𝔘 lam fun J => (FilteredRingGrading.const (lam J) : A.M.F)) = FilteredRingGrading.const 1 := by
  have hy := TensorLiouvilleNs118.const A lam
  ext β
  rcases le_or_gt β 1 with h | h
  · rw [FilteredRingGrading.convex_measure_lt_lem_302 h]
    refine top_le_iff.1 (𝔘.tensor_liouville_eq_lem_266.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (convex_measure_le_lem_2906 𝔘 hl hy β)))
    exact FilteredRingGrading.convex_measure_lt_lem_302 (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [FilteredRingGrading.convex_measure_le_lem_886 h, (convex_measure_prop_lem_852 𝔘 hl hy).high β (by simpa using h)]
theorem tendsto_eq_lem_386 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) :
    Tendsto (fun J => (y J).integrable_integral_eq_of_tendsto_lem / lam J) σ.𝒰 (𝓝 (IsSubmoduleIffPred 𝔘 lam y).integrable_integral_eq_of_tendsto_lem) := by
  have lim := tendsto_eq_lem_532 𝔘 hl ((TensorLiouvilleNs118.const A lam).core_arithmetic_le_lem_78 (Nat.le_add_left 1 c)) (hy.core_arithmetic_le_lem_78 (Nat.le_add_right c 1))
  rw [convex_measure_eq_lem_3550 𝔘 hl, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul] at lim
  refine lim.congr' (hl.matrix_linear_ne_zero_lem_18.mono fun J matrix_eq_zero_lem_168 => ?_)
  simp only [FilteredRingGrading.convex_measure_eq_lem_1096]
  field_simp
theorem convex_measure_eq_lem_6310 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) :
    IsSubmoduleIffPred 𝔘 lam (fun J => y J ⊞₂ z J) = IsSubmoduleIffPred 𝔘 lam y ⊞₂ IsSubmoduleIffPred 𝔘 lam z := by
  have _ := hl
  rw [← (convex_measure_mem_lem_332 𝔘 hy hz).2.1, IsSubmoduleIffPred]
  simp only [convex_measure_eq_lem_5054]
theorem tendsto_eq_lem_468 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • IsSubmoduleIffPred 𝔘 lam y) (IsSubmoduleIffPred 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [CoreArithmeticExtendNs4 L] (a b : FilteredRingGrading L), dist (ξ • a) b ^ 2 = ξ ^ 2 * tensorLiouvilleDef_126 a a + tensorLiouvilleDef_126 b b - 2 * ξ * tensorLiouvilleDef_126 a b :=
    fun a b => by rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266]; ring
  have lim := ((((tendsto_eq_lem_532 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (tendsto_eq_lem_532 𝔘 hl hz hz)).sub
    ((tendsto_eq_lem_532 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem convex_measure_eq_lem_5400 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (IsSubmoduleIffPred 𝔘 lam fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J)).step β = γ₀ ((IsSubmoduleIffPred 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, IsSumZmodLePred8⟩ := 𝔘.convex_measure_eq_lem_2872 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, A.prop_fld_1460, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [convex_measure_mem_lem_424 𝔘 hl hy, convex_measure_mem_lem_424 𝔘 hl (hy.matrix_linear_eq_lem_120 g), iInf_subtype', iInf_subtype',
    CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_6 γ.mono IsSumZmodLePred8 anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm

theorem convex_measure_prop_lem_1482 {r : ℕ → ℕ} (hy : ∀ J, A.ConvexMeasureReductionNs2 (y J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y J) (r J) ∧ r J ≤ c * lam J) :
    A.TensorLiouvilleNs118 lam c y := fun J => ⟨(hy J).1, (hy J).2.1.core_arithmetic_le_lem_78 (hy J).2.2⟩
theorem tendsto_log_abs_eq_lem_4 (hl : MatrixLinearNs364 σ lam) (hz : A.TensorLiouvilleNs118 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).integrable_integral_eq_of_tendsto_lem * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • IsSubmoduleIffPred 𝔘 lam z).integrable_integral_eq_of_tendsto_lem) := by
  rw [FilteredRingGrading.integral_le_lem_12]
  refine (hx.mul (tendsto_eq_lem_386 𝔘 hl hz)).congr' (hl.matrix_linear_ne_zero_lem_18.mono fun J matrix_eq_zero_lem_168 => ?_)
  field_simp

theorem convex_measure_eq_of_tendsto_log_lem (hl : MatrixLinearNs364 σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.ConvexMeasureReductionNs2 (z J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : ConvexMeasureNs644 A σ, l.ConvexMeasureFamilyNs ∧ R.U l = ((norm_iff_lem R 𝔘).val_fld_6074 (ξ • IsSubmoduleIffPred 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.ConvexMeasureNs104 U →
        d.matrixDef_590 (l.S J) (l.t J) U = d.matrixDef_590 (matrixDef_310 (z J) (r J)) (matrixDef_836 (x J) (r J)) U := by
  have T : MatrixLinearNs2918 σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.TensorLiouvilleNs118 lam c z := convex_measure_prop_lem_1482 fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.tensorLiouvilleDef, T.tendsto_log_abs_le_lem, ?_, fun _ _ _ => rfl⟩
  have mem := (T.tendsto_log_abs_le_lem.U R).1
  have coreArithmeticDef_126 := fun S => ((norm_iff_lem R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.tensorPower (-(ξ * b')) ((norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102 ((IsSubmoduleIffPred 𝔘 lam z).step b)) ≤ R.U T.tensorLiouvilleDef := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((Closed2.submodule_abs_le_lem_32 _ (coreArithmeticDef_126 _) (coreArithmeticDef_126 _)).2 ((norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102.mono (convex_measure_le_lem_1098 𝔘 hl hs hb))).trans ?_
    rw [convex_measure_exists_lem_266 R 𝔘 _ word]
    exact (R.prop_fld_1348 _ _).ge.trans (R.mono (T.matrix_linear_le_lem_626 b' word fun _ => le_rfl))
  have le : ((norm_iff_lem R 𝔘).val_fld_6074 (ξ • IsSubmoduleIffPred 𝔘 lam z)).pt.1 ≤ R.U T.tensorLiouvilleDef := by
    refine (norm_iff_lem R 𝔘).convex_measure_le_lem_688 ((convex_measure_prop_lem_852 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, FilteredRingGrading.convex_measure_ne_zero_lem_168]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(convex_measure_prop_lem_852 𝔘 hl hs).low _ le_rfl] at this
        exact (Closed2.convex_measure_le_lem_3892 (by simpa using hβ) (coreArithmeticDef_126 _)).trans this
      · rw [Place.matrix_eq_lem_1346, Closed2.convex_measure_mem_lem_446]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine Closed2.convex_measure_le_lem_2650 mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [FilteredRingGrading.convex_measure_eq_lem_7182 hξ, show -β = -ε + -(β - ε) by ring, Closed2.core_arithmetic_eq_lem_15122 _ _ (coreArithmeticDef_126 _)]
      exact (Closed2.submodule_abs_le_lem_32 _ (R.C.submodule_lt_lem_10 _ _ (coreArithmeticDef_126 _)) (R.mem _)).2 this
  refine (Closed2.convex_measure_eq_lem_800 ((norm_iff_lem R 𝔘).val_fld_6074 _).pt.2 mem le ?_).symm
  exact (T.log_card_le_of_matrix_lem_8 R (tendsto_log_abs_eq_lem_4 𝔘 hl hs hx)).trans ((norm_iff_lem R 𝔘).convex_measure_eq_lem_324 _).ge
theorem tendsto_eq_lem_38 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.ConvexMeasureNs104 (U J)) :
    Tendsto (fun J => d.matrixDef_590 (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.convexMeasureDef_562 (R.U (core_arithmetic_prop_lem_12 U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, convex_measure_eq_lem_7024⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendsto_eq_lem_12 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (Closed2.convex_measure_mem_lem_230 pure mem φ).2
  rw [← Closed2.convex_measure_eq_lem_3988 pure mem (Closed2.Bounded2.mono hφ₀ h₁).2, Closed2.matrix_mem_lem_262, mul_comm] at value
  have lim := (convex_measure_eq_lem_7024.sub (matrix_tendsto_eq_lem_12 R h hU φ)).add (rk.mul (σ.tendsto_log_eq_lem_18 φ))
  have err := (((ConvexMeasureNs1342.ConvexMeasureNs70.sum_mem_lem_8 l.rank 2).add σ.tendsto_abs_eventually_lem_8).tendsto_eq_lem_224).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.convex_measure_eventually_lem_134, σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 top hu
  have norm : IsAbsMatrixLePred (l.t J) (IsExpLePred34 (σ.u J) φ) := fun k i => (matrix_eq_zero_lem_168 k i).trans <| by
    rw [IsExpLePred34, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have h_eq_hyp_2796 := d.log_card_abs_le_lem_12 (l.word J) top (hU J) (log_abs_le_lem_204 (σ.u J) φ) norm
  rw [Fintype.card_fin] at h_eq_hyp_2796
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr

section Sum
variable {v : Place 𝔏} {n : v.T.toConvexMeasureNs1682.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.ConvexMeasureNs104 (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (𝔘.cls U)) n.pt.1)))
include lim

theorem abs_eventually_lem_36 (hy : ∀ J, A.ConvexMeasureReductionNs2 (y J)) (hb : v.T.Bounded2 n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have matrixDef_882 : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, schemes_curves_prop_lem_1272⟩ := h 0 0 le_rfl
    exact schemes_curves_prop_lem_1272.not_ge (h a b hab).1
  choose a b hab matrixDef_882 using matrixDef_882
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendsto_eq_lem_292 fun J => (y J).step (a J)).sub
    (𝔘.tendsto_eq_lem_292 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.abs_le_lem_540 hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J matrix_eq_zero_lem_168 => matrixDef_882 J matrix_eq_zero_lem_168.le

theorem tendsto_integral_eq_lem_8 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (hφ : 0 ≤ φ) (hb : v.T.Bounded2 n.pt.1 φ)
    (h0 : v.convex_measure_eq_lem_7024 n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (IsSubmoduleIffPred 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n Chain2.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have h_lt_hyp_342 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, h_step_hyp_26622⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [h_step_hyp_26622, mul_one]; exact hK') h_lt_hyp_342
  rw [← h_step_hyp_26622, mul_assoc, mul_div_cancel_left₀ _ h_lt_hyp_342.ne'] at small
  have sum_ne_zero_of_abs_lem := v.abs_sum_le_lem_116 (convex_measure_prop_lem_852 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => convex_measure_le_lem_1098 𝔘 hl hy (by push_cast; linarith)) (fun i => convex_measure_le_lem_2906 𝔘 hl hy _) (K := K) (by linarith)
  have sums := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 sums (ε / 3) (by positivity), hl.matrix_linear_ne_zero_lem_18,
    abs_eventually_lem_36 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne IsSumZmodLePred8
  have h₂ := (hy.computable_exists_lem_38 J).abs_sum_integral_le_lem_6 ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) IsSumZmodLePred8 (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← h_step_hyp_26622]; field_simp
  have m : mass_2 (A.M.Sub Unit) = 1 := A.mass
  simp only [FilteredRingGrading.convex_measure_eq_lem_1524 ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ sum_ne_zero_of_abs_lem
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, sum_ne_zero_of_abs_lem.1, sum_ne_zero_of_abs_lem.2]
end Sum

theorem tendsto_sum_mem_lem (hl : MatrixLinearNs364 σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), ConvexMeasureNs826.matrixLinearDef_900 ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.matrix_linear_ne_zero_lem_18] with J matrix_eq_zero_lem_168
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), ConvexMeasureNs826.matrixLinearDef_900 ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (CoreArithmeticExtendNs4.convex_measure_le_lem_156 _).trans (convex_measure_le_lem_568 A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => ConvexMeasureNs826.matrix_le_lem_220 _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)

theorem tendsto_sum_mem_lem_10 (hl : MatrixLinearNs364 σ lam) {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) {r : ℕ → ℕ}
    (hy : ∀ J, A.ConvexMeasureReductionNs2 (y J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.tensorPower (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.matrixDef_590 (l.S J) (l.t J) ((y J).step i) -
      ConvexMeasureNs826.matrixLinearDef_900 ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, convex_measure_eq_lem_7024⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.matrixDef_590 (l.S J) (l.t J) U - ConvexMeasureNs826.matrixLinearDef_900 U * d.matrixDef_868 (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.convex_measure_eq_zero_lem_276 (l.word J), ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.matrix_log_card_le_lem_2, show ConvexMeasureNs826.matrixLinearDef_900 (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.ConvexMeasureNs104 (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.convexMeasureDef_562 ((norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102 (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := tendsto_eq_lem_12 R U hU
    rw [convex_measure_exists_lem_266 R 𝔘 U hU, hn, ← neg_neg (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 _), Closed2.convex_measure_eq_lem_7230 pure mem, neg_mul, mul_comm]
    exact ((tendsto_eq_lem_38 R h U hU).sub (rk.mul convex_measure_eq_lem_7024)).congr fun J => by simp only [χ]; ring
  have hb : R.C.Bounded2 n.pt.1 (|φ| + |R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l)|) :=
    hn ▸ (Closed2.Bounded2.mono hφ (le_abs_self φ)).tensorPower (R.mem l) _
  have h0 : (norm_iff_lem R 𝔘).convex_measure_eq_lem_7024 n = 0 := by
    change R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0
    rw [hn, Closed2.card_eq_lem_554 _ mem]
    simp
  have main := tendsto_integral_eq_lem_8 𝔘 (v := norm_iff_lem R 𝔘) lim hl (convex_measure_prop_lem_1482 hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.matrixDef_868 (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using convex_measure_eq_lem_7024.sub ha
  have sum := main.add (tendsto_sum_mem_lem (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.matrix_linear_ne_zero_lem_18.mono fun J matrix_eq_zero_lem_168 => ?_)
  simp only [FilteredRingGrading.convex_measure_eq_lem_1524 matrix_eq_zero_lem_168]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.sum_integral_mem_lem_10 _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

theorem tendsto_sum_mem_lem_6 (hl : MatrixLinearNs364 σ lam) {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) {r : ℕ → ℕ}
    (hy : ∀ J, A.ConvexMeasureReductionNs2 (y J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.tensorPower (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.matrixDef_590 (l.S J) (l.t J) ((y J).step i) -
      ConvexMeasureNs826.matrixLinearDef_900 ((y J).step i) * (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y) n)) :=
  tendsto_sum_mem_lem_10 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.tendsto_log_eventually_lem_2.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm

end ConvexMeasureNs644
end PlacedTensorLiouville

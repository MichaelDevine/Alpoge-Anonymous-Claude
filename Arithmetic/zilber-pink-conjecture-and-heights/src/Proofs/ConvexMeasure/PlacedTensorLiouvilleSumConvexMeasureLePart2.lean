module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoEq12Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogExpAbs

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
theorem MatrixLinearNs364.matrix_linear_ne_zero_lem_18 (hl : MatrixLinearNs364 σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 :=
  hl.tendsto_eq_lem_376.eventually_ne_atTop 0
private theorem convex_measure_le_lem_2782 (hy : A.TensorLiouvilleNs118 lam c y) (J : ℕ) :
    ((lam J : ℝ≥0)⁻¹ • y J).convex_measure_le_lem_8 c = (lam J : ℝ≥0)⁻¹ • y J :=
  FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 (by rw [NNReal.coe_natCast]; exact hy.computable_exists_lem_38 J)
private theorem convex_measure_mem_lem_332 (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) :
    tensorLiouvilleDef_126 (IsSubmoduleIffPred 𝔘 lam y) (IsSubmoduleIffPred 𝔘 lam z) =
             tendstoDef_26 σ.𝒰 (fun J => tensorLiouvilleDef_126 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.core_arithmetic_eq_lem_13310 1 (convex_measure_le_lem_568 A)).choose
          (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        IsSubmoduleIffPred 𝔘 lam y ⊞₂ IsSubmoduleIffPred 𝔘 lam z ∧
      ∀ a, (IsSubmoduleIffPred 𝔘 lam y).step a =
        ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.core_arithmetic_eq_lem_13310 1 (convex_measure_le_lem_568 A)).choose_spec _ _ fun ε hε =>
    ⟨c, .of_forall fun J => by simp [convex_measure_le_lem_2782 hy, convex_measure_le_lem_2782 hz, hε.le]⟩
private theorem tensor_liouville_eq_lem_620 (hy : A.TensorLiouvilleNs118 lam c y) : FilteredRingGrading.TensorLiouvilleNs82 σ.𝒰 fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  .convex_measure_prop_lem_4 c (.of_forall (convex_measure_le_lem_2782 hy))
private theorem convex_measure_eq_lem_2096 (hy : A.TensorLiouvilleNs118 lam c y) :
    IsSubmoduleIffPred 𝔘 lam y = 𝔘.convexMeasureDef_2 fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  FilteredRingGrading.ext (funext fun a => ((convex_measure_mem_lem_332 𝔘 hy hy).2.2 a).trans (𝔘.tensor_liouville_mem_lem_18 (tensor_liouville_eq_lem_620 hy) a).symm)
theorem convex_measure_mem_lem_424 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (β : ℝ) :
    (IsSubmoduleIffPred 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(convex_measure_mem_lem_332 𝔘 hy hy).2.2]
  refine iInf_congr fun b => iInf_congr fun _ => 𝔘.core_arithmetic_eq_lem_25524 ?_
  filter_upwards [hl.matrix_linear_ne_zero_lem_18] with J matrix_eq_zero_lem_168 using FilteredRingGrading.convex_measure_eq_lem_1524 matrix_eq_zero_lem_168 _ _
theorem convex_measure_le_lem_1098 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) {b β : ℝ} (h : b < β) :
    (IsSubmoduleIffPred 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [convex_measure_mem_lem_424 𝔘 hl hy]
  exact iInf₂_le b h
theorem convex_measure_le_lem_2906 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (IsSubmoduleIffPred 𝔘 lam y).step β := by
  rw [convex_measure_mem_lem_424 𝔘 hl hy]
  exact le_iInf₂ fun b hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (Nat.cast_nonneg _))
theorem convex_measure_prop_lem_852 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) : (IsSubmoduleIffPred 𝔘 lam y).ConvexMeasureNs78 c := by
  have w := FilteredRingGrading.convex_measure_prop_lem_1338 (IsSubmoduleIffPred 𝔘 lam y) c
  rw [NNReal.coe_natCast, convex_measure_eq_lem_2096 𝔘 hy, ← 𝔘.tensor_liouville_eq_lem_176 (tensor_liouville_eq_lem_620 hy)] at w
  rw [convex_measure_eq_lem_2096 𝔘 hy]
  simpa only [convex_measure_le_lem_2782 hy] using w
theorem tendsto_eq_lem_532 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) :
    Tendsto (fun J => tensorLiouvilleDef_126 (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰
      (𝓝 (tensorLiouvilleDef_126 (IsSubmoduleIffPred 𝔘 lam y) (IsSubmoduleIffPred 𝔘 lam z))) := by
  rw [convex_measure_eq_lem_2096 𝔘 hy, convex_measure_eq_lem_2096 𝔘 hz]
  refine (𝔘.tendsto_eq_lem_540 (tensor_liouville_eq_lem_620 hy) (tensor_liouville_eq_lem_620 hz)).congr fun J => ?_
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_lem_500, CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_lem_500 (z J)]
  push_cast
  ring
theorem tendsto_eq_lem_386 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) :
    Tendsto (fun J => (y J).integrable_integral_eq_of_tendsto_lem / lam J) σ.𝒰 (𝓝 (IsSubmoduleIffPred 𝔘 lam y).integrable_integral_eq_of_tendsto_lem) := by
  rw [convex_measure_eq_lem_2096 𝔘 hy]
  refine (𝔘.tendsto_eventually_lem_26 (tensor_liouville_eq_lem_620 hy)).congr fun J => ?_
  rw [FilteredRingGrading.integral_le_lem_12]
  push_cast
  ring
theorem convex_measure_eq_lem_6310 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) :
    IsSubmoduleIffPred 𝔘 lam (fun J => y J ⊞₂ z J) = IsSubmoduleIffPred 𝔘 lam y ⊞₂ IsSubmoduleIffPred 𝔘 lam z := by
  rw [← (convex_measure_mem_lem_332 𝔘 hy hz).2.1]
  exact congrArg (𝔘.core_arithmetic_eq_lem_13310 1 (convex_measure_le_lem_568 A)).choose (funext fun J => CoreArithmeticNs3666.convex_measure_eq_lem_5054 _ _ _)
theorem tendsto_eq_lem_468 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰
      (𝓝 (dist (ξ • IsSubmoduleIffPred 𝔘 lam y) (IsSubmoduleIffPred 𝔘 lam z))) := by
  have hξ := 𝔘.convex_measure_eq_of_tendsto_lem_12 (tensor_liouville_eq_lem_620 hy) (t := fun _ => ξ) tendsto_const_nhds
  rw [convex_measure_eq_lem_2096 𝔘 hy, convex_measure_eq_lem_2096 𝔘 hz, ← hξ.2]
  refine (𝔘.tendsto_eq_lem_554 hξ.1 (tensor_liouville_eq_lem_620 hz)).congr fun J => ?_
  rw [smul_smul, mul_comm, ← smul_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  push_cast
  ring
theorem convex_measure_eq_lem_5400 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (IsSubmoduleIffPred 𝔘 lam fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J)).step β = γ₀ ((IsSubmoduleIffPred 𝔘 lam y).step β) := by
  have matrixLinearDef_900 : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S) = val S :=
    fun J => A.prop_fld_1460 (g J) Unit
  obtain ⟨F, hF, -⟩ := 𝔘.convex_measure_eq_lem_2872 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [matrixLinearDef_900, matrixLinearDef_900, one_mul]⟩)
  have core_arithmetic_eq_lem_15176 : ∀ S, val (F S) = val S := fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.prop_fld_402, matrixLinearDef_900]
  have ht : F ⊤ = ⊤ := by
    rw [← 𝔘.tensor_liouville_eq_lem_266, hF]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).matrix_linear_eq_lem_13016)
  have e := 𝔘.tensor_liouville_eq_lem_328 𝔘 (fun J => ⟨(A.act.hom (g J)).app Unit, OrderHomClass.mono _⟩)
    (fun J => A.prop_fld_1460 (g J) Unit) (fun J => (A.act.hom (g J)).matrix_linear_eq_lem_13016) F core_arithmetic_eq_lem_15176 ht hF (tensor_liouville_eq_lem_620 hy)
  simp only [FilteredRingGrading.convex_measure_eq_zero_lem_1044] at e
  obtain ⟨S, hS⟩ := 𝔘.surj ((IsSubmoduleIffPred 𝔘 lam y).step β)
  rw [convex_measure_eq_lem_2096 𝔘 (hy.matrix_linear_eq_lem_120 g), ← hS, h, ← hF, hS, convex_measure_eq_lem_2096 𝔘 hy, ← FilteredRingGrading.convex_measure_eq_lem_466 F core_arithmetic_eq_lem_15176 ht, e]
  rfl
theorem convex_measure_prop_lem_1482 {r : ℕ → ℕ}
    (hy : ∀ J, A.ConvexMeasureReductionNs2 (y J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y J) (r J) ∧ r J ≤ c * lam J) : A.TensorLiouvilleNs118 lam c y :=
  fun J => ⟨(hy J).1, (hy J).2.1.core_arithmetic_le_lem_78 (hy J).2.2⟩
theorem tendsto_log_abs_eq_lem_4 (hl : MatrixLinearNs364 σ lam) (hz : A.TensorLiouvilleNs118 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).integrable_integral_eq_of_tendsto_lem * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰
      (𝓝 (ξ • IsSubmoduleIffPred 𝔘 lam z).integrable_integral_eq_of_tendsto_lem) := by
  rw [FilteredRingGrading.integral_le_lem_12, mul_comm (ξ : ℝ)]
  refine ((tendsto_eq_lem_386 𝔘 hl hz).mul hx).congr' ?_
  filter_upwards [hl.matrix_linear_ne_zero_lem_18] with J matrix_eq_zero_lem_168
  rw [div_mul_div_comm, mul_left_comm, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 matrix_eq_zero_lem_168)]
theorem convex_measure_eq_of_tendsto_log_lem (hl : MatrixLinearNs364 σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.ConvexMeasureReductionNs2 (z J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : ConvexMeasureNs644 A σ, l.ConvexMeasureFamilyNs ∧ R.U l = ((norm_iff_lem R 𝔘).val_fld_6074 (ξ • IsSubmoduleIffPred 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.ConvexMeasureNs104 U →
        d.matrixDef_590 (l.S J) (l.t J) U = d.matrixDef_590 (matrixDef_310 (z J) (r J)) (matrixDef_836 (x J) (r J)) U := by
  have h : MatrixLinearNs2918 σ lam c z r x ξ := ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1,
    fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hy : A.TensorLiouvilleNs118 lam c z := convex_measure_prop_lem_1482 fun J => ⟨(hz J).1, (hz J).2.1, (hz J).2.2.1⟩
  have hU := (h.tendsto_log_abs_le_lem.U R).1
  refine ⟨h.tensorLiouvilleDef, h.tendsto_log_abs_le_lem, (Closed2.convex_measure_eq_lem_800 ((norm_iff_lem R 𝔘).val_fld_6074 _).pt.2 hU ?_
    ((h.log_card_le_of_matrix_lem_8 R (tendsto_log_abs_eq_lem_4 𝔘 hl hy hx)).trans ((norm_iff_lem R 𝔘).convex_measure_eq_lem_324 _).ge)).symm,
    fun _ _ _ => rfl⟩
  refine (norm_iff_lem R 𝔘).convex_measure_le_lem_688 ((convex_measure_prop_lem_852 𝔘 hl hy).smul ξ) hU fun β =>
    Closed2.convex_measure_le_lem_2650 hU fun ε hε => ?_
  by_cases hbot : ξ = 0 ∧ 0 < β
  · obtain ⟨rfl, h0⟩ := hbot
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, FilteredRingGrading.convex_measure_ne_zero_lem_168, if_neg (not_le.2 h0), Place.matrix_eq_lem_1346, Closed2.convex_measure_mem_lem_446]
    exact bot_le
  obtain ⟨b₀, b, hb, hβ, hs⟩ : ∃ b₀ b : ℝ, b < b₀ ∧ β ≤ ε + ξ * b ∧
      (ξ • IsSubmoduleIffPred 𝔘 lam z).step β ≤ (IsSubmoduleIffPred 𝔘 lam z).step b₀ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · refine ⟨-c, -c - 1, by linarith, ?_,
        le_top.trans_eq ((convex_measure_prop_lem_852 𝔘 hl hy).low _ le_rfl).symm⟩
      simp only [NNReal.coe_zero, zero_mul, add_zero]
      linarith [not_lt.1 fun h => hbot ⟨rfl, h⟩]
    · have hp : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine ⟨β / ξ, (β - ε) / ξ, (div_lt_div_iff_of_pos_right hp).2 (by linarith), ?_,
        (FilteredRingGrading.convex_measure_eq_lem_7182 hξ _ _).le⟩
      rw [mul_div_cancel₀ _ hp.ne']
      linarith
  have w : ∀ J, A.ConvexMeasureNs104 ((z J).step (b * lam J)) := fun J => (hz J).1.2 _
  have hY := (tendsto_eq_lem_12 R _ w).1.1
  calc R.C.tensorPower (-β) ((norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102 ((ξ • IsSubmoduleIffPred 𝔘 lam z).step β))
    _ ≤ R.C.tensorPower (-β) (R.U (core_arithmetic_prop_lem_12 _ w)) := (Closed2.submodule_abs_le_lem_32 _ ((norm_iff_lem R 𝔘).pure _).1 hY).2
        (((norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102.mono (hs.trans (convex_measure_le_lem_1098 𝔘 hl hy hb))).trans (convex_measure_exists_lem_266 R 𝔘 _ w).le)
    _ ≤ R.C.tensorPower (-ε + -(ξ * b)) (R.U (core_arithmetic_prop_lem_12 _ w)) := Closed2.convex_measure_le_lem_3892 (by linarith) hY
    _ = R.C.tensorPower (-ε) (R.U (mvpolyPolyDef_12 (ξ * b) (core_arithmetic_prop_lem_12 _ w))) := by
      rw [Closed2.core_arithmetic_eq_lem_15122 _ _ hY]; exact congrArg _ (R.prop_fld_1348 _ _).symm
    _ ≤ R.C.tensorPower (-ε) (R.U h.tensorLiouvilleDef) :=
      (Closed2.submodule_abs_le_lem_32 _ (R.mem _) (R.C.prop_fld_1106 _ hU)).2 (R.mono (h.matrix_linear_le_lem_626 b w fun _ => le_rfl))
theorem tendsto_eq_lem_38 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (U : ℕ → A.M.Sub Unit)
    (hU : ∀ J, A.ConvexMeasureNs104 (U J)) :
    Tendsto (fun J => d.matrixDef_590 (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰
      (𝓝 (R.C.convexMeasureDef_562 (R.U (core_arithmetic_prop_lem_12 U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, convex_measure_eq_lem_7024⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendsto_eq_lem_12 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ :=
    ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (Closed2.convex_measure_mem_lem_230 pure mem φ).2
  rw [← Closed2.convex_measure_eq_lem_3988 pure mem (Closed2.Bounded2.mono hφ₀ h₁).2, Closed2.matrix_mem_lem_262] at value
  have err := ((ConvexMeasureNs1342.ConvexMeasureNs70.sum_mem_lem_8 l.rank 2).add σ.tendsto_abs_eventually_lem_8).tendsto_eq_lem_224.const_mul 3
  rw [mul_zero] at err
  rw [value, mul_comm φ]
  refine ((convex_measure_eq_lem_7024.sub (matrix_tendsto_eq_lem_12 R h hU φ)).add (rk.mul (σ.tendsto_log_eq_lem_18 φ))).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.convex_measure_eventually_lem_134, σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 top hu
  have norm : IsAbsMatrixLePred (l.t J) (IsExpLePred34 (σ.u J) φ) := fun k i => (matrix_eq_zero_lem_168 k i).trans <| by
    rw [IsExpLePred34, if_pos h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have app := d.log_card_abs_le_lem_12 (l.word J) top (hU J) (log_abs_le_lem_204 (σ.u J) φ) norm
  rw [Fintype.card_fin] at app
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div,
    abs_of_pos hu, abs_sub_comm]
  exact div_le_div_of_nonneg_right app hu.le
section Sum
variable {v : Place 𝔏} {n : v.T.toConvexMeasureNs1682.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.ConvexMeasureNs104 (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (𝔘.cls U)) n.pt.1)))
include lim

theorem abs_eventually_lem_36 (hy : ∀ J, A.ConvexMeasureReductionNs2 (y J)) (hb : v.T.Bounded2 n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  let E J a b := |χ J ((y J).step a) - χ J ((y J).step b)| ≤
    φ * (val ((y J).step a) - val ((y J).step b)) + ε
  have pick : ∀ J, ∃ a b, a ≤ b ∧ (E J a b → ∀ a b, a ≤ b → E J a b) := fun J => by
    by_contra! h
    obtain ⟨a, b, hab, schemes_curves_prop_lem_1272⟩ := (h 0 0 le_rfl).2
    exact schemes_curves_prop_lem_1272 (h a b hab).1
  choose a b hab hp using pick
  have lhs := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have rhs := (((𝔘.tendsto_eq_lem_292 fun J => (y J).step (a J)).sub
    (𝔘.tendsto_eq_lem_292 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.abs_le_lem_540 hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [lhs.eventually_lt rhs lt] with J matrix_eq_zero_lem_168 using hp J matrix_eq_zero_lem_168.le
theorem tendsto_integral_eq_lem_8 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (hφ : 0 ≤ φ)
    (hb : v.T.Bounded2 n.pt.1 φ) (h0 : v.convex_measure_eq_lem_7024 n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰
      (𝓝 (v.b (IsSubmoduleIffPred 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h_norm_le_hyp_60⟩ := exists_pos_mul_lt (div_pos hε three_pos) (2 * dist n Chain2.o + 2 * φ)
  obtain ⟨K, hK⟩ := exists_nat_ge ((c + δ) / δ)
  rw [div_le_iff₀ hδ] at hK
  have h_le_hyp_11792 : (0 : ℝ) < δ * (2 * K) := by linarith [c.cast_nonneg (α := ℝ)]
  obtain ⟨η, hη, e⟩ : ∃ η : ℝ, 0 < η ∧ δ * (2 * K) * η = ε / 3 :=
    ⟨ε / 3 / (δ * (2 * K)), by positivity, mul_div_cancel₀ _ h_le_hyp_11792.ne'⟩
  have sum_ne_zero_of_abs_lem := v.abs_sum_le_lem_116 (convex_measure_prop_lem_852 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => convex_measure_le_lem_1098 𝔘 hl hy (by push_cast; linarith)) (fun i => convex_measure_le_lem_2906 𝔘 hl hy _) hK
  have sums := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  filter_upwards [Metric.tendsto_nhds.1 sums (ε / 3) (by positivity), hl.matrix_linear_ne_zero_lem_18,
    abs_eventually_lem_36 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne IsSumZmodLePred8
  have h₂ := (hy.computable_exists_lem_38 J).abs_sum_integral_le_lem_6 ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J)
    IsSumZmodLePred8 (K := K) (by linarith)
  simp only [FilteredRingGrading.convex_measure_eq_lem_1524 ne _ (_ * δ), show mass_2 (A.M.Sub Unit) = 1 from A.mass, mul_one,
    mul_add δ] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ sum_ne_zero_of_abs_lem
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, sum_ne_zero_of_abs_lem.1, sum_ne_zero_of_abs_lem.2, e]
end Sum

theorem tendsto_sum_mem_lem (hl : MatrixLinearNs364 σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), ConvexMeasureNs826.matrixLinearDef_900 ((y J).step i) * a J) / (lam J * σ.u J))
      σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.matrix_linear_ne_zero_lem_18, σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 hu
  have hp : (0 : ℝ) < lam J * σ.u J := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero matrix_eq_zero_lem_168)) hu
  have hs := Finset.sum_le_card_nsmul (Finset.Ioc (-(r J : ℤ)) (r J))
    (fun i => ConvexMeasureNs826.matrixLinearDef_900 ((y J).step i)) 1 fun i _ =>
      (CoreArithmeticExtendNs4.convex_measure_le_lem_156 ((y J).step i)).trans_eq A.mass
  rw [Int.card_Ioc, show ((r J : ℤ) - -(r J : ℤ)).toNat = 2 * r J by omega, nsmul_eq_mul,
    mul_one] at hs
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← Finset.sum_mul, abs_mul, div_le_iff₀ hp, abs_div,
    abs_of_pos hu, abs_of_nonneg (Finset.sum_nonneg fun (i : ℤ) _ =>
      show (0 : ℝ) ≤ ConvexMeasureNs826.matrixLinearDef_900 ((y J).step i) from CoreArithmeticExtendNs4.convex_measure_le_lem_4022 ((y J).step i))]
  have hr' : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  calc _ ≤ 2 * c * lam J * |a J| := by gcongr; push_cast at hs; linarith
    _ = _ := by field_simp
theorem tendsto_sum_mem_lem_10 (hl : MatrixLinearNs364 σ lam) {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) {r : ℕ → ℕ}
    (hy : ∀ J, A.ConvexMeasureReductionNs2 (y J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.tensorPower (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.matrixDef_590 (l.S J) (l.t J) ((y J).step i) -
      ConvexMeasureNs826.matrixLinearDef_900 ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, convex_measure_eq_lem_7024⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.matrixDef_590 (l.S J) (l.t J) U - ConvexMeasureNs826.matrixLinearDef_900 U * d.matrixDef_868 (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.convex_measure_eq_zero_lem_276 (l.word J), ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by
    simp [χ, d.matrix_log_card_le_lem_2, show ConvexMeasureNs826.matrixLinearDef_900 (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.ConvexMeasureNs104 (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.convexMeasureDef_562 ((norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102 (𝔘.cls U)) n.pt.1)) :=
    fun U hU => by
      obtain ⟨pure, rk⟩ := tendsto_eq_lem_12 R U hU
      rw [convex_measure_exists_lem_266 R 𝔘 U hU, hn, ← neg_neg (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 _), Closed2.convex_measure_eq_lem_7230 pure mem,
        neg_mul, mul_comm, ← sub_eq_add_neg]
      exact ((tendsto_eq_lem_38 R h U hU).sub (rk.mul convex_measure_eq_lem_7024)).congr fun J => by simp only [χ]; ring
  have h0 : (norm_iff_lem R 𝔘).convex_measure_eq_lem_7024 n = 0 := by
    change R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0
    rw [hn, Closed2.card_eq_lem_554 _ mem]
    simp
  have main := tendsto_integral_eq_lem_8 𝔘 (v := norm_iff_lem R 𝔘) lim hl (convex_measure_prop_lem_1482 hy) (by positivity)
    (hn ▸ (Closed2.Bounded2.mono hφ (le_abs_self φ)).tensorPower (R.mem l) _) h0 bot top
  have diff : Tendsto (fun J => (d.matrixDef_868 (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using convex_measure_eq_lem_7024.sub ha
  have sum := main.add (tendsto_sum_mem_lem (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' ?_
  filter_upwards [hl.matrix_linear_ne_zero_lem_18, σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 hu
  have h_ne_zero_hyp_608 : (lam J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 matrix_eq_zero_lem_168
  simp only [FilteredRingGrading.convex_measure_eq_lem_1524 matrix_eq_zero_lem_168]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)),
    (hy J).2.1.sum_integral_mem_lem_10 _ (bot J) (top J), abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
    smul_eq_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [χ]; field_simp; ring
theorem tendsto_sum_mem_lem_6 (hl : MatrixLinearNs364 σ lam) {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) {r : ℕ → ℕ}
    (hy : ∀ J, A.ConvexMeasureReductionNs2 (y J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.tensorPower (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.matrixDef_590 (l.S J) (l.t J) ((y J).step i) -
      ConvexMeasureNs826.matrixLinearDef_900 ((y J).step i) * (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y) n)) :=
  tendsto_sum_mem_lem_10 R 𝔘 hl h hy n hn (tendsto_const_nhds.congr'
    (σ.tendsto_log_eventually_lem_2.mono fun J hu => (mul_div_cancel_right₀ _ hu.ne').symm))
end ConvexMeasureNs644
end PlacedTensorLiouville

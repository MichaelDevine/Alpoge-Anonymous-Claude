module
public import Proofs.ConvexMeasure.FieldZmodLeSum
public import Proofs.CoreArithmetic.FieldCoreArithmeticLePart3
public import Proofs.ConvexMeasure.FieldConvexMeasureEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)


theorem matrix_linear_prop_of_inj_lem_36 {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) {V : Type} [Fintype V]
    (u : V → O) (hu : Function.Injective fun v => ι (u v)) {T₀ h_step_hyp_18052 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.primeDef_126 T₀ ⊞₂ Z.primeDef_126 h_step_hyp_18052 = 0) (hF : ∀ v, Z.primeDef_126 F₁ ⊞₂ Z.primeDef_126 (F₂ v) = Z.primeDef_126 T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : ConvexMeasureNs836 y n) (hx : ∀ v, ConvexMeasureNs836 (x v) n) {δ : ℝ}
    (h_step_hyp_37684 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.matrixLinearDef_38.matrixDef_630 (matrixDef_26 OnePoint.infty) y n - D.matrixLinearDef_38.matrix_linear_le_lem_12)
    (h₂ : ∀ v, α₂ ≤ D.matrixLinearDef_38.matrixDef_630 (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, tensorLiouvilleDef_126 (D.z w) h_step_hyp_18052)
    (hr : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ r) (v' : V) :
    ∑ v, Z.CoreArithmeticNs28 D.matrixLinearDef_38 (ι (u v) : OnePoint (PrimeZmodPrimeStruct P)) q ≤
      (hi / lo : ℝ) * Z.CoreArithmeticNs28 D.matrixLinearDef_38 (ι (u v') : OnePoint (PrimeZmodPrimeStruct P)) q +
        ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with h_step_hyp_39250
  have h_step_hyp_56588 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_le_hyp_5262 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_step_hyp_56588.le
  have h_step_hyp_12678 : κ * lo = hi := by rw [h_step_hyp_39250]; field_simp
  have hr0 : 0 ≤ r := le_trans (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) hr
  set convexMeasureDef_152 : OnePoint (PrimeZmodPrimeStruct P) := (ι (u v') : OnePoint (PrimeZmodPrimeStruct P)) with hxv
  set p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P := matrixMatrixDef_62 (matrixDef_26 convexMeasureDef_152) with h_step_hyp_616
  have hp : p ≠ 0 := by
    intro h0
    have h2 : p.2 = 1 := rfl
    rw [h0] at h2
    exact zero_ne_one h2
  set H := Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p with hH
  have hp' : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have h_le_hyp_10888 : norm_integral_eq_of_measurable_lem H ≤ r := by
    have h_step_hyp_28838 := Z.core_arithmetic_eq_lem_11348 D.matrixLinearDef_38 hp hp'
    have h1 : norm_integral_eq_of_measurable_lem H ^ 2 = norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
      rw [FilteredRingGrading.integral_eq_lem_364, FilteredRingGrading.integral_eq_lem_364, hH, h_step_hyp_28838]
    have ha := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 H
    have hb' := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1))
    nlinarith
  have hV : OnePoint.infty ∉ Finset.univ.image fun v => (ι (u v) : OnePoint (PrimeZmodPrimeStruct P)) := by
    simp [Finset.mem_image]
  have hI := Z.sum_le_lem_780 D.matrixLinearDef_38 hy (Finset.univ.image fun v => (ι (u v) : OnePoint (PrimeZmodPrimeStruct P))) hV q hp
  rw [Finset.sum_image (fun a _ b _ hab => hu (OnePoint.coe_injective hab)), CoreArithmeticNs3666.convex_measure_eq_lem_500] at hI
  have hg : (!![(1 : O), -u v'; 0, 1]).det = 1 := by simp [Matrix.det_fin_two]
  have hgx : (!![(1 : O), -u v'; 0, 1]).map ι = matrixDef_26 convexMeasureDef_152 := by
    rw [show matrixDef_26 convexMeasureDef_152 = !![1, -ι (u v'); 0, 1] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h_step_hyp_47430 := Z.core_arithmetic_le_of_matrix_det_lem_10 D.matrixLinearDef_38 hg hgx (hx v') hq
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, ← h_step_hyp_616, ← hH] at h_step_hyp_47430
  have hpos := Z.sum_le_lem_520 D hp h_step_hyp_18052
  rw [← hH] at hI hpos
  have h_mem_hyp_1012 := CoreArithmeticNs3666.convex_measure_le_lem_3684 H (Z.primeDef_126 T₀) (Z.primeDef_126 h_step_hyp_18052)
  rw [hT, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128] at h_mem_hyp_1012
  have h_eq_hyp_5354 := CoreArithmeticNs3666.convex_measure_le_lem_3684 H (Z.primeDef_126 F₁) (Z.primeDef_126 (F₂ v'))
  rw [hF v'] at h_eq_hyp_5354
  have hy1 : |tensorLiouvilleDef_126 H (Z.primeDef_126 y) - tensorLiouvilleDef_126 H (Z.primeDef_126 (hi • F₁))| ≤ norm_integral_eq_of_measurable_lem H * dist (Z.primeDef_126 y) (Z.primeDef_126 (hi • F₁)) :=
    CoreArithmeticNs3666.abs_le_lem_896 _ _ _
  have hx1 : |tensorLiouvilleDef_126 H (Z.primeDef_126 (x v')) - tensorLiouvilleDef_126 H (Z.primeDef_126 (lo • F₂ v'))| ≤
      norm_integral_eq_of_measurable_lem H * dist (Z.primeDef_126 (x v')) (Z.primeDef_126 (lo • F₂ v')) := CoreArithmeticNs3666.abs_le_lem_896 _ _ _
  have hdy : dist (Z.primeDef_126 y) (Z.primeDef_126 (hi • F₁)) ≤ δ := le_trans (Z.core_arithmetic_le_of_prime_lem_46 _ _) h_step_hyp_37684
  have hdx : dist (Z.primeDef_126 (x v')) (Z.primeDef_126 (lo • F₂ v')) ≤ δ := le_trans (Z.core_arithmetic_le_of_prime_lem_46 _ _) (hxd v')
  rw [Z.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_lem_5064] at hy1
  rw [Z.convex_measure_eq_lem_6320] at hdy
  rw [Z.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_lem_5064] at hx1
  rw [Z.convex_measure_eq_lem_6320] at hdx
  have hny : norm_integral_eq_of_measurable_lem H * dist (Z.primeDef_126 y) (hi • Z.primeDef_126 F₁) ≤ r * δ :=
    mul_le_mul h_le_hyp_10888 hdy dist_nonneg hr0
  have hnx : norm_integral_eq_of_measurable_lem H * dist (Z.primeDef_126 (x v')) (lo • Z.primeDef_126 (F₂ v')) ≤ r * δ :=
    mul_le_mul h_le_hyp_10888 hdx dist_nonneg hr0
  have hy2 := (abs_le.1 hy1).2
  have hx2 := (abs_le.1 hx1).2
  have hc : (lo : ℝ) * tensorLiouvilleDef_126 H (Z.primeDef_126 (F₂ v')) ≥ α₂ - Z.CoreArithmeticNs28 D.matrixLinearDef_38 convexMeasureDef_152 q - r * δ := by
    have := h₂ v'; linarith
  have hc' : (hi : ℝ) * tensorLiouvilleDef_126 H (Z.primeDef_126 (F₂ v')) ≥ κ * (α₂ - Z.CoreArithmeticNs28 D.matrixLinearDef_38 convexMeasureDef_152 q - r * δ) := by
    have := mul_le_mul_of_nonneg_left hc h_le_hyp_5262
    rw [← h_step_hyp_12678]; nlinarith [this]
  have hbt : tensorLiouvilleDef_126 H (Z.primeDef_126 T₀) ≤ b := by linarith
  have ha : (hi : ℝ) * tensorLiouvilleDef_126 H (Z.primeDef_126 F₁) ≤ (hi : ℝ) * (b - tensorLiouvilleDef_126 H (Z.primeDef_126 (F₂ v'))) :=
    mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
  nlinarith [h₁, hI, h_step_hyp_47430, hy2, hny, hc', ha]

theorem sum_le_of_card_lem_24 {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {κ o θ : ℝ} (hθ : 0 < θ) (h_le_hyp_10488 : θ ≤ 1) (hκ : κ ≤ (Fintype.card V : ℝ) * (1 - θ))
    (h_eq_hyp_322 : ∀ v', ∑ v, f v ≤ κ * f v' + o) : ∑ v, f v ≤ (1 / θ) * max o 0 := by
  classical
  obtain ⟨core_arithmetic_eq_lem_9548, -, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set m := f core_arithmetic_eq_lem_9548 with hm
  have hm0 : 0 ≤ m := hf core_arithmetic_eq_lem_9548
  have hsum : (Fintype.card V : ℝ) * m ≤ ∑ w, f w := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => artin_galois_exists_of_submodule_matrix_lem w hw
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hk := h_eq_hyp_322 core_arithmetic_eq_lem_9548
  have h_card_le_hyp_188 : κ * m ≤ (Fintype.card V : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right hκ hm0
  set M := max o 0 with hM
  have h_step_hyp_46306 : o ≤ M := le_max_left _ _
  have prop_fld_1538 : 0 ≤ M := le_max_right _ _
  have h_eq_hyp_274 : (Fintype.card V : ℝ) * m * θ ≤ M := by nlinarith
  have h_step_hyp_1450 : (Fintype.card V : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have h1 : (1 / θ) * M = M / θ := by ring
  rw [h1]
  have h4 : (Fintype.card V : ℝ) * m * (1 - θ) ≤ M / θ * (1 - θ) :=
    mul_le_mul_of_nonneg_right h_step_hyp_1450 (by linarith)
  have h5 : M / θ * (1 - θ) + M = M / θ := by field_simp; ring
  have core_arithmetic_eq_lem_23628 : (Fintype.card V : ℝ) * (1 - θ) * m = (Fintype.card V : ℝ) * m * (1 - θ) := by ring
  rw [← hm] at hk
  linarith

theorem matrix_linear_exists_lem_456 {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (h_le_hyp_10488 : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O) (hu : Function.Injective fun v => ι (u v))
    (h_eq_hyp_4880 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ)) {T₀ h_step_hyp_18052 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.primeDef_126 T₀ ⊞₂ Z.primeDef_126 h_step_hyp_18052 = 0) (hF : ∀ v, Z.primeDef_126 F₁ ⊞₂ Z.primeDef_126 (F₂ v) = Z.primeDef_126 T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : ConvexMeasureNs836 y n) (hx : ∀ v, ConvexMeasureNs836 (x v) n) {δ : ℝ}
    (h_step_hyp_37684 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.matrixLinearDef_38.matrixDef_630 (matrixDef_26 OnePoint.infty) y n - D.matrixLinearDef_38.matrix_linear_le_lem_12)
    (h₂ : ∀ v, α₂ ≤ D.matrixLinearDef_38.matrixDef_630 (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, tensorLiouvilleDef_126 (D.z w) h_step_hyp_18052)
    (hr : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ r) (v : V) :
    Z.CoreArithmeticNs28 D.matrixLinearDef_38 (ι (u v) : OnePoint (PrimeZmodPrimeStruct P)) q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  have hS := sum_le_of_card_lem_24 (fun w => Z.CoreArithmeticNs28 D.matrixLinearDef_38 (ι (u w) : OnePoint (PrimeZmodPrimeStruct P)) q)
    (fun w => Z.mono_zmod_le_lem D.matrixLinearDef_38 _ q) hθ h_le_hyp_10488 h_eq_hyp_4880
    (Z.matrix_linear_prop_of_inj_lem_36 D hlo u hu F₂ hT hF hq x hy hx h_step_hyp_37684 hxd h₁ h₂ hb hr)
  have core_arithmetic_eq_lem_15176 : Z.CoreArithmeticNs28 D.matrixLinearDef_38 (ι (u v) : OnePoint (PrimeZmodPrimeStruct P)) q ≤ ∑ w, Z.CoreArithmeticNs28 D.matrixLinearDef_38 (ι (u w) : OnePoint (PrimeZmodPrimeStruct P)) q :=
    Finset.single_le_sum (f := fun w => Z.CoreArithmeticNs28 D.matrixLinearDef_38 (ι (u w) : OnePoint (PrimeZmodPrimeStruct P)) q)
      (fun w _ => Z.mono_zmod_le_lem D.matrixLinearDef_38 _ q) (Finset.mem_univ v)
  have prop_fld_1538 := le_max_right ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0
  nlinarith

theorem matrix_linear_prop_of_inj_card_lem {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ}
    (hθ : 0 < θ) (h_le_hyp_10488 : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O)
    (hu : Function.Injective fun v => ι (u v)) (h_eq_hyp_4880 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ))
    {T₀ h_step_hyp_18052 F₁ : M.F} (F₂ : V → M.F) (hT : Z.primeDef_126 T₀ ⊞₂ Z.primeDef_126 h_step_hyp_18052 = 0)
    (hF : ∀ v, Z.primeDef_126 F₁ ⊞₂ Z.primeDef_126 (F₂ v) = Z.primeDef_126 T₀) {n q : ℕ} (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F)
    (hy : ConvexMeasureNs836 y n) (hx : ∀ v, ConvexMeasureNs836 (x v) n) {δ : ℝ} (h_step_hyp_37684 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.matrixLinearDef_38.matrixDef_630 (matrixDef_26 OnePoint.infty) y n - D.matrixLinearDef_38.matrix_linear_le_lem_12)
    (h₂ : ∀ v, α₂ ≤ D.matrixLinearDef_38.matrixDef_630 (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, tensorLiouvilleDef_126 (D.z w) h_step_hyp_18052)
    (hr : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ r) :
    ∑ v, Z.CoreArithmeticNs28 D.matrixLinearDef_38 (ι (u v) : OnePoint (PrimeZmodPrimeStruct P)) q ≤
      (1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  exact sum_le_of_card_lem_24 (fun w => Z.CoreArithmeticNs28 D.matrixLinearDef_38 (ι (u w) : OnePoint (PrimeZmodPrimeStruct P)) q)
    (fun w => Z.mono_zmod_le_lem D.matrixLinearDef_38 _ q) hθ h_le_hyp_10488 h_eq_hyp_4880
    (Z.matrix_linear_prop_of_inj_lem_36 D hlo u hu F₂ hT hF hq x hy hx h_step_hyp_37684 hxd h₁ h₂ hb hr)

end CoreArithmeticNs2216

end AnalyticZeroFree.Field

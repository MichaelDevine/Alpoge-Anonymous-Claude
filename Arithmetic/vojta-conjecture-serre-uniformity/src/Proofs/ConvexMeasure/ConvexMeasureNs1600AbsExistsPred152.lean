module

public import Proofs.MatrixLinear.ConvexMeasureNs1600StateMatrixLinear1454
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureMeasurable

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)

def IsAbsExistsPred152 : Set (M.F × M.F) :=
  {g | ∃ δ : ConvexMeasureNs884 (p := p), (∃ s t, s ≠ t ∧ g = ((B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 s, (B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 t)) ∨
    (∃ s, g = ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s), (B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s))) ∨ g = ((B.convex_measure_ne_zero_lem_166 δ).V, (B.convex_measure_ne_zero_lem_166 δ).V')}
theorem convex_measure_mem_lem_98 (δ) {s t} (h : s ≠ t) : ((B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 s, (B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 t) ∈ IsAbsExistsPred152 B := ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem convex_measure_mem_lem_468 (δ s) : ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s), (B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s)) ∈ IsAbsExistsPred152 B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem convex_measure_mem_lem_284 (δ) : ((B.convex_measure_ne_zero_lem_166 δ).V, (B.convex_measure_ne_zero_lem_166 δ).V') ∈ IsAbsExistsPred152 B := ⟨δ, .inr (.inr rfl)⟩
theorem abs_mem_lem_266 : ∀ g ∈ IsAbsExistsPred152 B, FilteredRingGrading.ConvexMeasureShiftNs g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  exacts [matrix_linear_eq_lem_6532 _ h, matrix_linear_eq_zero_lem_88 _ (matrix_linear_eq_of_zmod_lem_28 s) (zmod_ne_zero_lem_16 s), matrix_linear_ne_zero_lem_712 _]
theorem convex_measure_prop_lem_1250 (δ ψ s) :
    FilteredRingGrading.WittSubspacePointsNs4 ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s)) ((B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s)) ((B.convex_measure_ne_zero_lem_166 ψ).F (absZmodDef_34 s)) :=
  (B.convex_measure_eq_lem_100 ψ δ).matrix_linear_prop_of_zmod_lem_18 (matrix_linear_eq_of_zmod_lem_28 s) (zmod_ne_zero_lem_16 s) (matrix_linear_ne_zero_of_zmod_lem_20 s) (.inl (zmod_eq_zero_lem_24 s))
theorem abs_mem_lem_16 (ψ) : ∀ g ∈ IsAbsExistsPred152 B, FilteredRingGrading.WittSubspacePointsNs4 g.1 g.2 (B.convex_measure_ne_zero_lem_166 ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (convex_measure_prop_lem_638 (matrix_linear_eq_lem_6532 _ h) (matrix_linear_ne_zero_lem_712 _) ((B.convex_measure_eq_lem_100 δ ψ).matrix_linear_prop_lem_852 s).1 ((B.convex_measure_eq_lem_100 δ ψ).matrix_linear_prop_lem_852 t).1).1
  · rw [matrix_linear_eq_of_zmod_lem_94 _ s]
    exact convex_measure_eq_lem_6714 (matrix_linear_eq_zero_lem_88 _ (matrix_linear_eq_of_zmod_lem_28 s) (zmod_ne_zero_lem_16 s)) (convex_measure_prop_lem_1250 B δ ψ s)
      ((B.convex_measure_eq_lem_100 ψ δ).matrix_linear_prop_of_zmod_lem_18 (matrix_linear_eq_of_zmod_lem_28 s) (zmod_ne_zero_lem_16 s) (zmod_ne_zero_lem_74 s) (.inr ⟨1, by simp⟩))
  · have h₀ := ((B.convex_measure_eq_lem_100 ψ δ).matrix_linear_prop_lem_852 ((0 : ZMod p) : OnePoint (ZMod p))).2.1
    rw [zmod_eq_lem_100] at h₀
    exact convex_measure_eq_lem_6714 (matrix_linear_ne_zero_lem_712 _) h₀ ((B.convex_measure_eq_lem_100 ψ δ).matrix_linear_prop_lem_852 OnePoint.infty).2.1

def ConvexMeasureNs544 (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, tensorLiouvilleDef_126 (z s) ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s)) = 0 ∧ tensorLiouvilleDef_126 (z s) ((B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem ConvexMeasureNs544.polynomial_rings_prop_lem_2038 (hz : ConvexMeasureNs544 B z) (δ s) :
    FilteredRingGrading.WittSubspacePointsNs4 ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s)) ((B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s)) (z s) :=
  ((abs_mem_lem_266 B _ (convex_measure_mem_lem_468 B δ s)).polynomial_rings_iff_lem_330 _).2 (by rw [(hz δ s).1, (hz δ s).2, add_zero])
theorem ConvexMeasureNs544.convex_measure_eq_lem_4278 (hz : ConvexMeasureNs544 B z) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (ψ s) :
    tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V) = tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).F (absZmodDef_34 s))) := by
  have matrix_linear_eq_lem_3368 := σ.matrix_linear_eq_lem_3368 _ (convex_measure_mem_lem_468 B ψ s)
  have h₁ := convex_measure_eq_lem_402 σ.d matrix_linear_eq_lem_3368 (hz.polynomial_rings_prop_lem_2038 ψ s)
  have h₂ := convex_measure_eq_lem_402 σ.d matrix_linear_eq_lem_3368 (convex_measure_prop_lem_1250 B ψ ψ s)
  rw [matrix_linear_eq_of_zmod_lem_94 _ s, (σ.core_arithmetic_eq_lem_24402 (convex_measure_mem_lem_468 B ψ s) (convex_measure_prop_lem_1250 B ψ ψ s)).1,
    ConvexMeasureNs1122.convex_measure_le_lem_3684 matrix_linear_eq_lem_3368 ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h₂.1) ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h₁.1), h₁.2.1, (hz ψ s).1, add_zero]
theorem ConvexMeasureNs544.convex_measure_le_lem_3864 (hz : ConvexMeasureNs544 B z) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (ψ s) :
    tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V) / 2 ≤ tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).convex_measure_eq_lem_6218 s)) := by
  have h₁ := convex_measure_le_lem_3684 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).F (absZmodDef_34 s))) (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).H (absZmodDef_42 s)))
  have h₂ := convex_measure_le_lem_2206 σ.d (z s) ((B.convex_measure_ne_zero_lem_166 ψ).H (absZmodDef_42 s))
  rw [hz.convex_measure_eq_lem_4278, convex_measure_eq_lem_6218, convex_measure_eq_lem_6384, (σ.core_arithmetic_eq_lem_24402 (convex_measure_mem_lem_468 B ψ s) (convex_measure_prop_lem_1250 B ψ ψ s)).2, convex_measure_eq_lem_5064]
  rw [(hz ψ s).2] at h₂
  push_cast
  linarith

def cardSumZmodDef (z : OnePoint (ZMod p) → M.F) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (ψ : ConvexMeasureNs884 (p := p)) : ℝ :=
  ∑ s, tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V)
theorem card_zmod_eq_lem_24 : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  have h : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, ZMod.card, Nat.cast_succ]

theorem convex_measure_eq_zero_lem_184 [IsAlgClosed K] (hM : M.mass_2 = 1) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) {u} (hu : (B.convex_measure_ne_zero_lem_166 u).ConvexMeasureNs1760) :
    zmodDef_400 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s)) = 0 := by
  have hn : ∀ s, norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s) = norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 OnePoint.infty) := fun s => by
    rw [← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _), convex_measure_eq_lem_1862, convex_measure_eq_lem_1862]
  have h₁ : (p - 1) * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 OnePoint.infty) = zmodDef_400 (B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 := by
    rw [← show norm_integral_eq_of_measurable_lem _ = _ from hu, ConvexMeasureNs34.star, zmodDef_400]
    simp only [_root_.one_smul]
  exact convex_measure_eq_zero_of_zmod_lem_52 ((convex_measure_eq_lem_6134 σ.d).trans hM) (fun s => σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s))
    (fun s t h => σ.matrix_linear_eq_lem_3368 ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s, (B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 t) (convex_measure_mem_lem_98 B u h))
    (fun s => (convex_measure_eq_lem_2442 σ.d _).trans (hn s)) (h₁.trans_le (convex_measure_le_of_zmod_lem_152 hM σ.d (B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218))

theorem ConvexMeasureNs544.sum_le_lem_586 [IsAlgClosed K] (hM : M.mass_2 = 1) (hz : ConvexMeasureNs544 B z) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) {u}
    (hu : (B.convex_measure_ne_zero_lem_166 u).ConvexMeasureNs1760) :
    zmodDef_400 z ^ 2 ≤ (p + 1) * ∑ s, norm_integral_eq_of_measurable_lem (z s) ^ 2 - 2 * cardSumZmodDef z σ u + 2 * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).f 0) ^ 2 := by
  have hk : (0 : ℝ) < p + 1 := by positivity
  set L : OnePoint (ZMod p) → σ.N.F := fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s) with hL
  have h₁ : zmodDef_400 z ≤ ∑ s, dist (σ.d.convexMeasureDef_370 (z s)) (L s) := by
    have h := sum_le_of_zmod_lem_38 ((convex_measure_eq_lem_6134 σ.d).trans hM) (fun s => σ.d.convexMeasureDef_370 (z s)) L
    rw [hL, convex_measure_eq_zero_lem_184 hM σ hu, zero_add] at h
    exact (convex_measure_le_of_zmod_lem_152 hM σ.d z).trans h
  have h₂ : ∀ s, (p + 1) * dist (σ.d.convexMeasureDef_370 (z s)) (L s) ^ 2 ≤ (p + 1) * norm_integral_eq_of_measurable_lem (z s) ^ 2 -
      2 * tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 u).V) + 2 * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).f 0) ^ 2 / (p + 1) := fun s => by
    have h := hz.convex_measure_le_lem_3864 σ u s
    rw [abs_le_lem_16, hL, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442, mul_pow, convex_measure_eq_lem_1862]
    push_cast
    have e : ∀ n f i : ℝ, (p + 1 : ℝ) * (n + (2 / (p + 1)) ^ 2 * (f / 2) - 2 * (2 / (p + 1) * i)) =
        (p + 1) * n - 4 * i + 2 * f / (p + 1) := fun n f i => by field_simp; ring
    rw [e]
    linarith
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => dist (σ.d.convexMeasureDef_370 (z s)) (L s))
  rw [Finset.card_univ, card_zmod_eq_lem_24, Finset.mul_sum] at h₃
  have h₄ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₂ s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2 : ℝ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_zmod_eq_lem_24, mul_div_cancel₀ _ hk.ne', ← Finset.mul_sum _ (fun s => norm_integral_eq_of_measurable_lem (z s) ^ 2)] at h₄
  exact ((pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h₁ 2).trans h₃).trans h₄

def zmodDef_58 (z : OnePoint (ZMod p) → M.F) (c : ConvexMeasureNs884 (p := p)) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (ψ : ConvexMeasureNs884 (p := p)) : ℝ :=
  cardSumZmodDef z σ ψ - (p + 1) * convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 ψ) (B.convex_measure_ne_zero_lem_166 c)
variable {c : ConvexMeasureNs884 (p := p)}
theorem convex_measure_eq_lem_6742 (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (t : ℝ≥0) (ψ) : zmodDef_58 z c σ (ψ.smul t) = t * zmodDef_58 z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  simp only [zmodDef_58, cardSumZmodDef, convex_measure_eq_lem_828, matrix_linear_eq_lem_10562 h, convex_measure_ne_lem_114, convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, h.1]
  rw [← Finset.mul_sum, f, convex_measure_eq_lem_4114, convex_measure_eq_lem_1146]
  ring
def IsSumZmodLePred8 (B : ConvexMeasureNs1978 X) (z : OnePoint (ZMod p) → M.F) (c : ConvexMeasureNs884 (p := p)) : ℝ :=
  2 * ∑ s, norm_integral_eq_of_measurable_lem (z s) + (p + 1) * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 c).f 0)
theorem convex_measure_le_lem_406 : 0 ≤ IsSumZmodLePred8 B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => convex_measure_eq_zero_lem_728 _))
    (mul_nonneg (by positivity) (convex_measure_eq_zero_lem_728 _))
theorem convex_measure_le_lem_1848 (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (ψ ψ') :
    zmodDef_58 z c σ ψ ≤ zmodDef_58 z c σ ψ' + IsSumZmodLePred8 B z c * dist ((B.convex_measure_ne_zero_lem_166 ψ).f 0) ((B.convex_measure_ne_zero_lem_166 ψ').f 0) := by
  set ρ := dist ((B.convex_measure_ne_zero_lem_166 ψ).f 0) ((B.convex_measure_ne_zero_lem_166 ψ').f 0) with hρ
  have h₁ : ∀ s, tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V) ≤
      tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ').V) + norm_integral_eq_of_measurable_lem (z s) * (2 * ρ) := fun s => by
    have h := convex_measure_le_lem_66 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ').V)
    have h' := (convex_measure_eq_lem_5392 σ.d).dist_le_mul (B.convex_measure_ne_zero_lem_166 ψ).V (B.convex_measure_ne_zero_lem_166 ψ').V
    rw [NNReal.coe_one, one_mul] at h'
    rw [convex_measure_eq_lem_2442] at h
    linarith [mul_le_mul_of_nonneg_left (h'.trans (convex_measure_le_of_abs_lem_6 (B.convex_measure_eq_lem_100 ψ ψ'))) (convex_measure_eq_zero_lem_728 (z s))]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h₂
  have h₃ := convex_measure_le_lem_66 ((B.convex_measure_ne_zero_lem_166 c).f 0) ((B.convex_measure_ne_zero_lem_166 ψ').f 0) ((B.convex_measure_ne_zero_lem_166 ψ).f 0)
  rw [dist_comm, ← hρ, convex_measure_eq_lem_500, convex_measure_eq_lem_500 ((B.convex_measure_ne_zero_lem_166 c).f 0)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ p + 1 by positivity)
  simp only [zmodDef_58, cardSumZmodDef, IsSumZmodLePred8, convex_measure_eq_lem_828]
  linarith

def ConvexMeasureNs48 (B : ConvexMeasureNs1978 X) (z : OnePoint (ZMod p) → M.F) (c ψ : ConvexMeasureNs884 (p := p)) (C : ℝ) : Prop :=
  ∀ σ : MatrixLinearStateNs (IsAbsExistsPred152 B), zmodDef_58 z c σ ψ ≤ C
theorem ConvexMeasureNs48.core_arithmetic_le_lem_86 {h_eq_hyp_6376 ψ₁ ψ C} (h : ConvexMeasureNs48 B z c h_eq_hyp_6376 C) (hs : ConvexMeasureNs1172 (B.convex_measure_ne_zero_lem_166 h_eq_hyp_6376) (B.convex_measure_ne_zero_lem_166 ψ₁) (B.convex_measure_ne_zero_lem_166 ψ))
    (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) : zmodDef_58 z c σ ψ ≤ C + zmodDef_58 z c σ ψ₁ := by
  obtain ⟨τ, hle, heq, matrix_linear_le_lem_250⟩ := σ.matrix_linear_le_lem_898 (abs_mem_lem_16 B ψ₁)
  have h₁ : cardSumZmodDef z σ ψ ≤ cardSumZmodDef z τ ψ := Finset.sum_le_sum fun s _ => hle (z s) (B.convex_measure_ne_zero_lem_166 ψ).V
  have h₂ : cardSumZmodDef z τ ψ₁ = cardSumZmodDef z σ ψ₁ := Finset.sum_congr rfl fun s _ => heq (z s)
  have h₃ : cardSumZmodDef z τ ψ = cardSumZmodDef z τ h_eq_hyp_6376 + cardSumZmodDef z τ ψ₁ := by
    have hk := abs_mem_lem_16 B h_eq_hyp_6376 _ (convex_measure_mem_lem_284 B ψ₁)
    dsimp only at hk
    rw [cardSumZmodDef, cardSumZmodDef, cardSumZmodDef, ← Finset.sum_add_distrib, matrix_linear_eq_lem_9052 hs, (τ.core_arithmetic_eq_lem_24402 (convex_measure_mem_lem_284 B ψ₁) hk).1]
    exact Finset.sum_congr rfl fun s _ => matrix_linear_le_lem_250 (z s) (B.convex_measure_ne_zero_lem_166 h_eq_hyp_6376).V
  have h₄ := h τ
  rw [zmodDef_58] at h₄
  rw [zmodDef_58, zmodDef_58, hs.convex_measure_eq_lem_828 (B.convex_measure_eq_lem_100 h_eq_hyp_6376 c) (B.convex_measure_eq_lem_100 ψ₁ c)]
  linarith
theorem ConvexMeasureNs48.add {h_eq_hyp_6376 ψ₁ ψ C₀ C₁} (h₀ : ConvexMeasureNs48 B z c h_eq_hyp_6376 C₀) (h₁ : ConvexMeasureNs48 B z c ψ₁ C₁)
    (hs : ConvexMeasureNs1172 (B.convex_measure_ne_zero_lem_166 h_eq_hyp_6376) (B.convex_measure_ne_zero_lem_166 ψ₁) (B.convex_measure_ne_zero_lem_166 ψ)) : ConvexMeasureNs48 B z c ψ (C₀ + C₁) :=
  fun σ => (h₀.core_arithmetic_le_lem_86 hs σ).trans (by linarith [h₁ σ])
theorem ConvexMeasureNs48.convex_measure_prop_lem_1040 {ψ ψ' C ρ} (h : ConvexMeasureNs48 B z c ψ' C) (hρ : dist ((B.convex_measure_ne_zero_lem_166 ψ).f 0) ((B.convex_measure_ne_zero_lem_166 ψ').f 0) ≤ ρ) :
    ConvexMeasureNs48 B z c ψ (C + IsSumZmodLePred8 B z c * ρ) :=
  fun σ => (convex_measure_le_lem_1848 σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ convex_measure_le_lem_406))

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600

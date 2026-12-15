module

public import Proofs.MatrixLinear.ConvexMeasureNs1600StateMatrixLinear1454Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureMeasurablePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)
def IsAbsExistsPred152 : Set (M.F × M.F) :=
  {g | ∃ δ : ConvexMeasureNs884 (p := p), (∃ s t, s ≠ t ∧ g = ((B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 s, (B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 t)) ∨
    (∃ s, g = ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s), (B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s))) ∨
      g = ((B.convex_measure_ne_zero_lem_166 δ).V, (B.convex_measure_ne_zero_lem_166 δ).V')}
theorem convex_measure_mem_lem_98 (δ) {s t} (h : s ≠ t) : ((B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 s, (B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 t) ∈ IsAbsExistsPred152 B :=
  ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem convex_measure_mem_lem_468 (δ s) : ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s), (B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s)) ∈ IsAbsExistsPred152 B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem convex_measure_mem_lem_284 (δ) : ((B.convex_measure_ne_zero_lem_166 δ).V, (B.convex_measure_ne_zero_lem_166 δ).V') ∈ IsAbsExistsPred152 B := ⟨δ, .inr (.inr rfl)⟩
theorem abs_mem_lem_266 : ∀ g ∈ IsAbsExistsPred152 B, FilteredRingGrading.ConvexMeasureShiftNs g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (B.convex_measure_ne_zero_lem_166 δ).matrix_linear_eq_lem_6532 h
  · exact (B.convex_measure_ne_zero_lem_166 δ).matrix_linear_eq_zero_lem_88 (matrix_linear_eq_of_zmod_lem_28 s) (zmod_ne_zero_lem_16 s)
  · exact (B.convex_measure_ne_zero_lem_166 δ).matrix_linear_ne_zero_lem_712
theorem convex_measure_prop_lem_1250 (δ ψ s) :
    FilteredRingGrading.WittSubspacePointsNs4 ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s)) ((B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s)) ((B.convex_measure_ne_zero_lem_166 ψ).F (absZmodDef_34 s)) :=
  (B.convex_measure_eq_lem_100 ψ δ).matrix_linear_prop_of_zmod_lem_18 (matrix_linear_eq_of_zmod_lem_28 s) (zmod_ne_zero_lem_16 s) (matrix_linear_ne_zero_of_zmod_lem_20 s)
    (.inl (zmod_eq_zero_lem_24 s))
theorem abs_mem_lem_16 (ψ) : ∀ g ∈ IsAbsExistsPred152 B, FilteredRingGrading.WittSubspacePointsNs4 g.1 g.2 (B.convex_measure_ne_zero_lem_166 ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · have k := (B.convex_measure_eq_lem_100 δ ψ).matrix_linear_prop_lem_852
    have o : FilteredRingGrading.ConvexMeasureShiftNs ((B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 s) ((B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 t) := (B.convex_measure_ne_zero_lem_166 δ).matrix_linear_eq_lem_6532 h
    refine (o.polynomial_rings_iff_lem_330 _).2 (le_antisymm (o.convex_measure_iff_lem_230 _) ?_)
    linarith [o.convex_measure_iff_lem_230 (B.convex_measure_ne_zero_lem_166 ψ).V', ((B.convex_measure_ne_zero_lem_166 ψ).matrix_linear_ne_zero_lem_712.polynomial_rings_iff_lem_330 _).1 (k s).1,
      ((B.convex_measure_ne_zero_lem_166 ψ).matrix_linear_ne_zero_lem_712.polynomial_rings_iff_lem_330 _).1 (k t).1, convex_measure_eq_lem_500 ((B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 s) (B.convex_measure_ne_zero_lem_166 ψ).V,
      convex_measure_eq_lem_500 ((B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 s) (B.convex_measure_ne_zero_lem_166 ψ).V', convex_measure_eq_lem_500 ((B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 t) (B.convex_measure_ne_zero_lem_166 ψ).V,
      convex_measure_eq_lem_500 ((B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 t) (B.convex_measure_ne_zero_lem_166 ψ).V']
  · rw [ConvexMeasureNs1600.matrix_linear_eq_of_zmod_lem_94 _ s]
    exact ((B.convex_measure_ne_zero_lem_166 δ).matrix_linear_eq_zero_lem_88 (matrix_linear_eq_of_zmod_lem_28 s) (zmod_ne_zero_lem_16 s)).convex_measure_eq_lem_6714
      (convex_measure_prop_lem_1250 B δ ψ s)
      ((B.convex_measure_eq_lem_100 ψ δ).matrix_linear_prop_of_zmod_lem_18 (matrix_linear_eq_of_zmod_lem_28 s) (zmod_ne_zero_lem_16 s) (zmod_ne_zero_lem_74 s)
        (.inr ⟨1, (one_smul _ _).symm⟩))
  · have k := (B.convex_measure_eq_lem_100 ψ δ).matrix_linear_prop_lem_852
    exact (B.convex_measure_ne_zero_lem_166 δ).matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_6714 (by simpa only [zmod_eq_lem_100] using (k (0 : ZMod p)).2.1)
      (k OnePoint.infty).2.1
def ConvexMeasureNs544 (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, tensorLiouvilleDef_126 (z s) ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s)) = 0 ∧ tensorLiouvilleDef_126 (z s) ((B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem ConvexMeasureNs544.polynomial_rings_prop_lem_2038 (hz : ConvexMeasureNs544 B z) (δ s) :
    FilteredRingGrading.WittSubspacePointsNs4 ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s)) ((B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s)) (z s) :=
  (((B.convex_measure_ne_zero_lem_166 δ).matrix_linear_eq_zero_lem_88 (matrix_linear_eq_of_zmod_lem_28 s) (zmod_ne_zero_lem_16 s)).polynomial_rings_iff_lem_330 _).2
    (by rw [(hz δ s).1, (hz δ s).2, add_zero])
private theorem ConvexMeasureNs544.convex_measure_eq_zero_lem_1058 (hz : ConvexMeasureNs544 B z) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (δ s) :
    tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 δ).F (coreArithmeticDef_1870 s))) = 0 ∧
      tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 δ).H (absZmodDef_42 s))) = 0 := by
  obtain ⟨-, h₁, h₂⟩ := convex_measure_eq_lem_402 σ.d (σ.matrix_linear_eq_lem_3368 (_, _) (convex_measure_mem_lem_468 B δ s)) (hz.polynomial_rings_prop_lem_2038 δ s)
  exact ⟨h₁.trans (hz δ s).1, h₂.trans (hz δ s).2⟩
theorem ConvexMeasureNs544.convex_measure_eq_lem_4278 (hz : ConvexMeasureNs544 B z) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (ψ s) :
    tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V) =
      tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).F (absZmodDef_34 s))) := by
  have hg := convex_measure_mem_lem_468 B ψ s
  have o : FilteredRingGrading.ConvexMeasureShiftNs (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).F (coreArithmeticDef_1870 s))) (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).H (absZmodDef_42 s))) :=
    σ.matrix_linear_eq_lem_3368 (_, _) hg
  rw [ConvexMeasureNs1600.matrix_linear_eq_of_zmod_lem_94 _ s, (σ.core_arithmetic_eq_lem_24402 hg (convex_measure_prop_lem_1250 B ψ ψ s)).1,
    ConvexMeasureNs1122.convex_measure_le_lem_3684 o ((o.polynomial_rings_iff_lem_330 _).1 (convex_measure_eq_lem_402 σ.d o (convex_measure_prop_lem_1250 B ψ ψ s)).1)
      ((o.polynomial_rings_iff_lem_330 _).1 (convex_measure_eq_lem_402 σ.d o (hz.polynomial_rings_prop_lem_2038 ψ s)).1), (hz.convex_measure_eq_zero_lem_1058 σ ψ s).1, add_zero]
theorem ConvexMeasureNs544.convex_measure_le_lem_3864 (hz : ConvexMeasureNs544 B z) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (ψ s) :
    tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V) / 2 ≤
      tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).convex_measure_eq_lem_6218 s)) := by
  have hg := convex_measure_mem_lem_468 B ψ s
  have o : FilteredRingGrading.ConvexMeasureShiftNs (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).F (coreArithmeticDef_1870 s))) (σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).H (absZmodDef_42 s))) :=
    σ.matrix_linear_eq_lem_3368 (_, _) hg
  have card_le_lem_444 := (o.polynomial_rings_iff_lem_330 _).1 (convex_measure_eq_lem_402 σ.d o (convex_measure_prop_lem_1250 B ψ ψ s)).1
  have matrix_le_lem_204 := (o.polynomial_rings_iff_lem_330 _).1 (convex_measure_eq_lem_402 σ.d o (hz.polynomial_rings_prop_lem_2038 ψ s)).1
  have e := ConvexMeasureNs1122.convex_measure_le_lem_3684 (x := σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 ψ).F (absZmodDef_34 s))) (z := σ.d.convexMeasureDef_370 (z s)) o.symm
    (by unfold ConvexMeasureNs1122; linarith) (by unfold ConvexMeasureNs1122; linarith)
  rw [hz.convex_measure_eq_lem_4278 σ ψ s, ConvexMeasureNs34.convex_measure_eq_lem_6218, convex_measure_eq_lem_6384, convex_measure_eq_lem_5064,
    (σ.core_arithmetic_eq_lem_24402 hg (convex_measure_prop_lem_1250 B ψ ψ s)).2, e, (hz.convex_measure_eq_zero_lem_1058 σ ψ s).2]
  push_cast; linarith
def cardSumZmodDef (z : OnePoint (ZMod p) → M.F) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (ψ : ConvexMeasureNs884 (p := p)) : ℝ :=
  ∑ s, tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V)
theorem card_zmod_eq_lem_24 : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  exact_mod_cast Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem convex_measure_eq_zero_lem_184 [IsAlgClosed K] (hM : M.mass_2 = 1) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) {u}
    (hu : (B.convex_measure_ne_zero_lem_166 u).ConvexMeasureNs1760) :
    zmodDef_400 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s)) = 0 := by
  refine convex_measure_eq_zero_of_zmod_lem_52 ((convex_measure_eq_lem_6134 σ.d).trans hM) (fun s => σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s))
    (fun s t h => σ.matrix_linear_eq_lem_3368 (_, _) (convex_measure_mem_lem_98 B u h)) (n := norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 OnePoint.infty))
    (fun s => by
      rw [convex_measure_eq_lem_2442, ← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _), convex_measure_eq_lem_1862, convex_measure_eq_lem_1862]) ?_
  have hS : (B.convex_measure_ne_zero_lem_166 u).S = (p - 1) * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 OnePoint.infty) := hu
  rw [← hS, convex_measure_iff_lem_252]
  exact convex_measure_le_of_zmod_lem_152 hM σ.d _
theorem ConvexMeasureNs544.sum_le_lem_586 [IsAlgClosed K] (hM : M.mass_2 = 1) (hz : ConvexMeasureNs544 B z) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B))
    {u} (hu : (B.convex_measure_ne_zero_lem_166 u).ConvexMeasureNs1760) :
    zmodDef_400 z ^ 2 ≤ (p + 1) * ∑ s, norm_integral_eq_of_measurable_lem (z s) ^ 2 - 2 * cardSumZmodDef z σ u + 2 * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).f 0) ^ 2 := by
  have h₂ := sum_le_of_zmod_lem_38 ((convex_measure_eq_lem_6134 σ.d).trans hM) (fun s => σ.d.convexMeasureDef_370 (z s))
    (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s))
  rw [convex_measure_eq_zero_lem_184 hM σ hu, zero_add] at h₂
  set c : ℝ≥0 := 2 / ((p : ℝ≥0) + 1) with hc
  have hk : ((p : ℝ) + 1) * c = 2 := by rw [hc]; push_cast; field_simp
  have hd (s) : dist (σ.d.convexMeasureDef_370 (z s)) (c • σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s)) ^ 2 ≤ norm_integral_eq_of_measurable_lem (z s) ^ 2 +
      c ^ 2 * (norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).f 0) ^ 2 / 2) - c * tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 u).V) := by
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442, convex_measure_eq_lem_5064, mul_pow, convex_measure_eq_lem_1862]
    linarith [mul_le_mul_of_nonneg_left (hz.convex_measure_le_lem_3864 σ u s) c.coe_nonneg]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s => dist (σ.d.convexMeasureDef_370 (z s)) (c • σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s)))
  rw [Finset.card_univ, card_zmod_eq_lem_24] at hcs
  calc zmodDef_400 z ^ 2 ≤ (∑ s, dist (σ.d.convexMeasureDef_370 (z s)) (c • σ.d.convexMeasureDef_370 ((B.convex_measure_ne_zero_lem_166 u).convex_measure_eq_lem_6218 s))) ^ 2 :=
        pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) ((convex_measure_le_of_zmod_lem_152 hM σ.d z).trans h₂) 2
    _ ≤ (p + 1) * ∑ s, (norm_integral_eq_of_measurable_lem (z s) ^ 2 + c ^ 2 * (norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).f 0) ^ 2 / 2) -
        c * tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 u).V)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hd s) (by positivity))
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_zmod_eq_lem_24, ← Finset.mul_sum, cardSumZmodDef]
      linear_combination (norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 u).f 0) ^ 2 / 2 * ((p + 1) * c + 2) -
        ∑ s, tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 u).V)) * hk
def zmodDef_58 (z : OnePoint (ZMod p) → M.F) (c : ConvexMeasureNs884 (p := p)) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B))
    (ψ : ConvexMeasureNs884 (p := p)) : ℝ :=
  cardSumZmodDef z σ ψ - (p + 1) * convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 ψ) (B.convex_measure_ne_zero_lem_166 c)
variable {c : ConvexMeasureNs884 (p := p)}
theorem convex_measure_eq_lem_6742 (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (t : ℝ≥0) (ψ) : zmodDef_58 z c σ (ψ.smul t) = t * zmodDef_58 z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  have hV : (B.convex_measure_ne_zero_lem_166 (ψ.smul t)).V = t • (B.convex_measure_ne_zero_lem_166 ψ).V := (matrix_linear_eq_lem_10562 h).trans (convex_measure_ne_lem_114 t _)
  have hf : (B.convex_measure_ne_zero_lem_166 (ψ.smul t)).f 0 = t • (B.convex_measure_ne_zero_lem_166 ψ).f 0 := h.1
  simp only [zmodDef_58, cardSumZmodDef, ConvexMeasureNs34.convex_measure_eq_lem_828, hV, hf, convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_1146, ← Finset.mul_sum]
  ring
def IsSumZmodLePred8 (B : ConvexMeasureNs1978 X) (z : OnePoint (ZMod p) → M.F) (c : ConvexMeasureNs884 (p := p)) : ℝ :=
  2 * ∑ s, norm_integral_eq_of_measurable_lem (z s) + (p + 1) * norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 c).f 0)
theorem convex_measure_le_lem_406 : 0 ≤ IsSumZmodLePred8 B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun s _ => convex_measure_eq_zero_lem_728 _))
    (mul_nonneg (by positivity) (convex_measure_eq_zero_lem_728 _))
theorem convex_measure_le_lem_1848 (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) (ψ ψ') :
    zmodDef_58 z c σ ψ ≤ zmodDef_58 z c σ ψ' + IsSumZmodLePred8 B z c * dist ((B.convex_measure_ne_zero_lem_166 ψ).f 0) ((B.convex_measure_ne_zero_lem_166 ψ').f 0) := by
  have hV := convex_measure_le_of_abs_lem_6 (B.convex_measure_eq_lem_100 ψ ψ')
  have hs : cardSumZmodDef z σ ψ ≤
      cardSumZmodDef z σ ψ' + 2 * (∑ s, norm_integral_eq_of_measurable_lem (z s)) * dist ((B.convex_measure_ne_zero_lem_166 ψ).f 0) ((B.convex_measure_ne_zero_lem_166 ψ').f 0) := by
    rw [Finset.mul_sum, Finset.sum_mul, cardSumZmodDef, cardSumZmodDef, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h₁ := abs_le_lem_896 (σ.d.convexMeasureDef_370 (z s)) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ').V)
    have h₂ : dist (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ).V) (σ.d.convexMeasureDef_370 (B.convex_measure_ne_zero_lem_166 ψ').V) ≤
        dist (B.convex_measure_ne_zero_lem_166 ψ).V (B.convex_measure_ne_zero_lem_166 ψ').V := by
      simpa using (convex_measure_eq_lem_5392 σ.d).dist_le_mul (B.convex_measure_ne_zero_lem_166 ψ).V (B.convex_measure_ne_zero_lem_166 ψ').V
    rw [convex_measure_eq_lem_2442] at h₁
    linarith [(abs_le.1 h₁).2, mul_le_mul_of_nonneg_left (h₂.trans hV) (convex_measure_eq_zero_lem_728 (z s))]
  have hc := abs_le_lem_896 ((B.convex_measure_ne_zero_lem_166 c).f 0) ((B.convex_measure_ne_zero_lem_166 ψ).f 0) ((B.convex_measure_ne_zero_lem_166 ψ').f 0)
  simp only [zmodDef_58, IsSumZmodLePred8, ConvexMeasureNs34.convex_measure_eq_lem_828]
  rw [convex_measure_eq_lem_500 ((B.convex_measure_ne_zero_lem_166 ψ).f 0), convex_measure_eq_lem_500 ((B.convex_measure_ne_zero_lem_166 ψ').f 0)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hc).1 (by positivity : (0 : ℝ) ≤ p + 1)]
def ConvexMeasureNs48 (B : ConvexMeasureNs1978 X) (z : OnePoint (ZMod p) → M.F) (c ψ : ConvexMeasureNs884 (p := p)) (C : ℝ) : Prop :=
  ∀ σ : MatrixLinearStateNs (IsAbsExistsPred152 B), zmodDef_58 z c σ ψ ≤ C
theorem ConvexMeasureNs48.core_arithmetic_le_lem_86 {h_eq_hyp_6376 ψ₁ ψ C} (h : ConvexMeasureNs48 B z c h_eq_hyp_6376 C)
    (hs : ConvexMeasureNs1172 (B.convex_measure_ne_zero_lem_166 h_eq_hyp_6376) (B.convex_measure_ne_zero_lem_166 ψ₁) (B.convex_measure_ne_zero_lem_166 ψ)) (σ : MatrixLinearStateNs (IsAbsExistsPred152 B)) :
    zmodDef_58 z c σ ψ ≤ C + zmodDef_58 z c σ ψ₁ := by
  obtain ⟨τ, hle, hV, hsplit⟩ := σ.matrix_linear_le_lem_898 (abs_mem_lem_16 B ψ₁)
  have hg := convex_measure_mem_lem_284 B ψ₁
  have prod_prop_lem := (τ.core_arithmetic_eq_lem_24402 hg (abs_mem_lem_16 B h_eq_hyp_6376 (_, _) hg)).1
  have hN : cardSumZmodDef z σ ψ ≤ cardSumZmodDef z τ h_eq_hyp_6376 + cardSumZmodDef z σ ψ₁ := by
    rw [cardSumZmodDef, cardSumZmodDef, cardSumZmodDef, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← hV (z s), ← hsplit (z s) (B.convex_measure_ne_zero_lem_166 h_eq_hyp_6376).V, ← prod_prop_lem, ← ConvexMeasureNs1600.matrix_linear_eq_lem_9052 hs]
    exact hle _ _
  have h₀ := h τ
  simp only [zmodDef_58, hs.convex_measure_eq_lem_828 (B.convex_measure_eq_lem_100 h_eq_hyp_6376 c) (B.convex_measure_eq_lem_100 ψ₁ c)] at h₀ ⊢
  linarith
theorem ConvexMeasureNs48.add {h_eq_hyp_6376 ψ₁ ψ C₀ C₁} (h₀ : ConvexMeasureNs48 B z c h_eq_hyp_6376 C₀) (h₁ : ConvexMeasureNs48 B z c ψ₁ C₁)
    (hs : ConvexMeasureNs1172 (B.convex_measure_ne_zero_lem_166 h_eq_hyp_6376) (B.convex_measure_ne_zero_lem_166 ψ₁) (B.convex_measure_ne_zero_lem_166 ψ)) : ConvexMeasureNs48 B z c ψ (C₀ + C₁) := fun σ =>
  (h₀.core_arithmetic_le_lem_86 hs σ).trans (by linarith [h₁ σ])
theorem ConvexMeasureNs48.convex_measure_prop_lem_1040 {ψ ψ' C ρ} (h : ConvexMeasureNs48 B z c ψ' C)
    (hρ : dist ((B.convex_measure_ne_zero_lem_166 ψ).f 0) ((B.convex_measure_ne_zero_lem_166 ψ').f 0) ≤ ρ) :
    ConvexMeasureNs48 B z c ψ (C + IsSumZmodLePred8 B z c * ρ) := fun σ =>
  (convex_measure_le_lem_1848 σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ convex_measure_le_lem_406))

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600

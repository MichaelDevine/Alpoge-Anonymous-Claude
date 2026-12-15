module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_sum_le_lem_72 (w : CombinatoricsGraphNs232 L) {k : ℕ} (hk : 1 ≤ k) (E : w.ArtinGaloisNs1830 k)
    (h₀ : E.MatrixLinearNs2764 (0, 1)) {u : w.W.M.F} {R : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (matrixLinearDef_580 : w.ConvexMeasureReductionNs2 u) (hu : ConvexMeasureExactNs u R)
    (hlo : ∀ v a, (u.convex_measure_eq_lem_126 (-(ρ : ℝ))).step a ≤ (E.z v).step a)
    (hhi : ∀ v a, (E.z v).step a ≤ (u.convex_measure_eq_lem_126 (ρ : ℝ)).step a) :
    w.height_2 (E.convex_measure_eq_lem_120 (0, 1)) ≤ ∑ v, w.height_2 (E.z v) + w.artinGaloisDef_1328 * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * E.H) +
      w.artinGaloisDef_1328 * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
  classical
  have h_step_hyp_14068 : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 : u.step (-R) = ⊥ := hu.2 (-R) (by linarith)
    have val_prod_le_lem_4 : (⊤ : w.W.M.Sub Unit) = ⊥ := hu.1.symm.trans h1
    have hm1 := w.W.mass
    simp only [ConvexMeasureNs826.mass_2, mass_2, val_prod_le_lem_4, CoreArithmeticExtendNs4.val_bot, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at hm1
    norm_num at hm1
  have h_le_hyp_10326 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_lt_hyp_894 : (0 : ℝ) < ρ := by linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_hyp_40126 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  set c : ℕ := ⌈R / ρ⌉₊ with hc
  have hcR : R ≤ (c : ℝ) * ρ := by
    have := Nat.le_ceil (R / ρ)
    rw [div_le_iff₀ h_lt_hyp_894] at this
    linarith
  have h_lt_hyp_436 : (c : ℝ) * ρ < R + ρ := by
    have := Nat.ceil_lt_add_one (div_nonneg h_step_hyp_14068 h_lt_hyp_894.le)
    have h2 : (c : ℝ) < R / ρ + 1 := this
    have h3 : (c : ℝ) * ρ < (R / ρ + 1) * ρ := mul_lt_mul_of_pos_right h2 h_lt_hyp_894
    rwa [add_mul, div_mul_cancel₀ R h_lt_hyp_894.ne', one_mul] at h3
  have hW : w.ArtinGaloisStruct66 E (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) :=
    { anti := fun i j hij => u.anti (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        exact mul_le_mul_of_nonneg_right this h_lt_hyp_894.le)
      word := fun j => matrixLinearDef_580.2 _
      pos := fun _ => hρ
      le := fun v j => by
        have h := hlo v ((j : ℝ) * ρ)
        simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] at h
        have e : ((j + 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - -(ρ : ℝ) := by push_cast; ring
        simpa only [e] using h
      ge := fun v j => by
        have h := hhi v ((j : ℝ) * ρ)
        simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] at h
        have e : ((j - 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - (ρ : ℝ) := by push_cast; ring
        simpa only [e] using h }
  have hm : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) ((c + 1) * (fun _ : Fin k => ρ) v) := by
    intro v
    refine ⟨(E.int v).1, ?_, ?_⟩
    · apply top_unique
      have h := hlo v (-(((c + 1) * ρ : ℕ) : ℝ))
      simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] at h
      refine le_trans ?_ h
      rw [← hu.1]
      apply u.anti
      push_cast
      nlinarith
    · apply le_bot_iff.mp
      have h := hhi v ((((c + 1) * ρ : ℕ) : ℝ) + 1)
      simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] at h
      refine le_trans h (le_of_eq (hu.2 _ ?_))
      push_cast
      nlinarith
  have key := w.val_fld_6436.primePrimeDef_28 E hk h₀ (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) hW (c + 1) hm
  have hsum : ((∑ _v : Fin k, ρ : ℕ) : ℝ) = (k : ℝ) * ρ := by
    simp [Finset.sum_const, Finset.card_univ]
  simp only [hsum] at key
  refine key.trans ?_
  have hL : 0 ≤ Real.log (24 * k * ρ) := Real.log_nonneg (by nlinarith)
  have diff_on_diff_exists_lem_8 : Real.log (24 * ((k : ℝ) * ρ)) = Real.log (24 * k * ρ) := by ring_nf
  rw [diff_on_diff_exists_lem_8]
  have h_eq_hyp_1326 : ((c + 1 : ℕ) + 2 : ℝ) * ((k : ℝ) * ρ) ≤ (k : ℝ) * (R + 4 * ρ) := by
    push_cast
    nlinarith
  have h3 : w.artinGaloisDef_1328 * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ) ≤
      w.artinGaloisDef_1328 * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
    calc w.artinGaloisDef_1328 * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ)
        = w.artinGaloisDef_1328 * (((((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ)) * Real.log (24 * k * ρ)) := by ring
      _ ≤ w.artinGaloisDef_1328 * (((k : ℝ) * (R + 4 * ρ)) * Real.log (24 * k * ρ)) := by gcongr
      _ = w.artinGaloisDef_1328 * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by ring
  linarith

end AnalyticZeroFree.Field.Quantitative

module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace ConvexMeasureNs2026.ConvexMeasureNs1074
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def IsConvexMeasureLePred64 (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem mono_iff_lem_8 (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ IsConvexMeasureLePred64 δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [IsConvexMeasureLePred64, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem mono_abs_le_lem_24 (hδ : 0 < δ) : Monotone (IsConvexMeasureLePred64 δ θ R) := fun a b h =>
  Int.cast_le.2 (Int.floor_mono (max_le_max le_rfl (min_le_min le_rfl (by gcongr))))

theorem abs_le_lem_118 (a : ℝ) : |IsConvexMeasureLePred64 δ θ R a| ≤ R := by
  rw [IsConvexMeasureLePred64, abs_le]
  exact ⟨by exact_mod_cast Int.le_floor.2 (by push_cast; exact le_max_left _ _),
    (Int.floor_le _).trans (max_le (by simp) (min_le_left _ _))⟩

private theorem polynomial_rings_le_lem_68 (a : ℝ) : (R : ℝ) ≤ R * (1 + |a|) :=
  le_mul_of_one_le_right R.cast_nonneg (by linarith [abs_nonneg a])

theorem core_arithmetic_lt_lem_200 (hδ : 0 < δ) : FilteredRingGrading.ConvexMeasureNs412 (IsConvexMeasureLePred64 δ θ R) :=
  ⟨mono_abs_le_lem_24 hδ, R, fun a => (abs_le_lem_118 a).trans (polynomial_rings_le_lem_68 a)⟩

theorem core_arithmetic_lt_lem_336 (hδ : 0 < δ) : FilteredRingGrading.ConvexMeasureNs412 fun a => -IsConvexMeasureLePred64 δ θ R (-a) :=
  ⟨((mono_abs_le_lem_24 hδ).comp_antitone monotone_id.neg).neg, R,
    fun a => by rw [abs_neg]; exact (abs_le_lem_118 _).trans (polynomial_rings_le_lem_68 a)⟩

theorem core_arithmetic_eq_lem_16366 {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    FilteredRingGrading.comp (IsConvexMeasureLePred64 δ θ R) (core_arithmetic_lt_lem_200 hδ) n = convex_measure_eq_lem_3002 R ((δ⁻¹ • n).convex_measure_eq_lem_126 θ) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  have key b : a ≤ IsConvexMeasureLePred64 δ θ R b ↔ _ := Int.ceil_le.symm.trans (Int.cast_le.symm.trans (mono_iff_lem_8 hδ))
  simp [FilteredRingGrading.abs_le_lem_2240, convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_zero_lem_412,
    FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero (NNReal.coe_pos.1 hδ).ne'), div_inv_eq_mul]
  norm_cast
  split_ifs with h₁ h₂
  · exact top_le_iff.1 (n.top.symm.le.trans (iSup_le fun b =>
      le_biSup n.step ((key b).2 (.inl h₁))))
  · exact le_antisymm (iSup₂_le fun b hb => n.anti (((key b).1 hb).resolve_left h₁).2)
      (le_biSup n.step ((key ((⌈a⌉ - θ) * δ)).2 (.inr ⟨h₂, le_rfl⟩)))
  · exact iSup₂_eq_bot.2 fun b hb => (h₂ (((key b).1 hb).resolve_left h₁).1).elim

theorem core_arithmetic_prop_lem_2438 (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (FilteredRingGrading.comp _ (core_arithmetic_lt_lem_336 (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  refine iSup_congr fun b => iSup_congr_Prop ?_ fun _ => rfl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, IsConvexMeasureLePred64 δ θ R (-b) = k := ⟨_, rfl⟩
  have h := mono_iff_lem_8 (θ := θ) (R := R) hδ (m := m) (a := -b)
  rw [or_iff_right (by omega), and_iff_right high] at h
  simp only [Set.mem_ofPred_eq, gt_iff_lt]
  rw [neg_lt, ← not_le, ← h, not_le, hk]
  norm_cast
  omega

end ConvexMeasureNs2026.ConvexMeasureNs1074
end PlacedTensorLiouville

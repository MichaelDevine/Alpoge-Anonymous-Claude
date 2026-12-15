module
public import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmetic740
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908.CoreArithmeticNs2542

open PlacedTensorLiouville CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_8176 {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L}
    (hx : ∀ a : ℝ, x.step a = x.step ((⌈a⌉ : ℤ) : ℝ)) (hy : ∀ a : ℝ, y.step a = y.step ((⌈a⌉ : ℤ) : ℝ)) (c : ℝ) :
    (x ⊞₂ y).step c = (x ⊞₂ y).step ((⌈c⌉ : ℤ) : ℝ) := by
  set F : ℝ → L := fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)
  have hanti : Antitone F := fun c₁ c₂ h =>
    iSup_mono fun a => inf_le_inf_left _ (y.anti (by linarith))
  have h_eq_hyp_322 : ∀ c', F c' ≤ F ((⌈c'⌉ : ℤ) : ℝ) := by
    intro c'
    refine iSup_le fun a => ?_
    refine le_trans ?_ (le_iSup (fun a' => x.step a' ⊓ y.step (((⌈c'⌉ : ℤ) : ℝ) - a')) ((⌈a⌉ : ℤ) : ℝ))
    rw [hx a, hy (c' - a)]
    refine inf_le_inf_left _ (y.anti ?_)
    have h1 := Int.ceil_add_le (c' - a) a
    rw [sub_add_cancel] at h1
    have h2 : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈c' - a⌉ : ℤ) : ℝ) + ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h1
    linarith
  apply le_antisymm
  · rw [FilteredRingGrading.convex_measure_prop_lem_1492 x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c' hc' => ?_
    have prop_fld_290 : c' < ((⌈c⌉ : ℤ) : ℝ) := hc'
    have hn : ⌈c'⌉ ≤ ⌈c⌉ := Int.ceil_le.mpr prop_fld_290.le
    have polynomial_rings_eq_lem_148 := Int.ceil_lt_add_one c
    have hnr : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈c⌉ : ℤ) : ℝ) := by exact_mod_cast hn
    have core_arithmetic_eq_lem_3242 : ((⌈c'⌉ : ℤ) : ℝ) - 1 + c < 2 * c := by linarith
    have has_deriv_eq_lem_62 : (((⌈c'⌉ - 1 : ℤ)) : ℝ) < (((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2 := by push_cast; linarith
    have hm : ⌈c'⌉ - 1 < ⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ := Int.lt_ceil.mpr has_deriv_eq_lem_62
    have hm' : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : ⌈c'⌉ ≤ ⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉)
    calc (x ⊞₂ y).step c ≤ F ((((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2) := by
          rw [FilteredRingGrading.convex_measure_prop_lem_1492]
          exact iInf₂_le _ (Set.mem_Iio.mpr (by linarith))
      _ ≤ F ((⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ : ℤ) : ℝ) := h_eq_hyp_322 _
      _ ≤ F ((⌈c'⌉ : ℤ) : ℝ) := hanti hm'
      _ ≤ F c' := hanti (Int.le_ceil c')
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908.CoreArithmeticNs2542

module
public import Proofs.Polynomial.PolyMatrix4
public import Proofs.Measure.MeasurableMeasureIntegrableEq50

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675.IInfISupNs

open aux_sym_4249 aux_sym_10020

theorem aux_eq_lem_5272 {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L}
    (hx : ∀ a : ℝ, x.step a = x.step ((⌈a⌉ : ℤ) : ℝ)) (hy : ∀ a : ℝ, y.step a = y.step ((⌈a⌉ : ℤ) : ℝ)) (c : ℝ) :
    (x ⊞₂ y).step c = (x ⊞₂ y).step ((⌈c⌉ : ℤ) : ℝ) := by
  set F : ℝ → L := fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)
  have hanti : Antitone F := fun c₁ c₂ h =>
    iSup_mono fun a => inf_le_inf_left _ (y.anti (by linarith))
  have h_step_2030 : ∀ c', F c' ≤ F ((⌈c'⌉ : ℤ) : ℝ) := by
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
  · rw [aux_sym_6440.aux_lem_27740 x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c' hc' => ?_
    have aux_sym_1661 : c' < ((⌈c⌉ : ℤ) : ℝ) := hc'
    have hn : ⌈c'⌉ ≤ ⌈c⌉ := Int.ceil_le.mpr aux_sym_1661.le
    have aux_sym_446 := Int.ceil_lt_add_one c
    have hnr : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈c⌉ : ℤ) : ℝ) := by exact_mod_cast hn
    have aux_sym_1538 : ((⌈c'⌉ : ℤ) : ℝ) - 1 + c < 2 * c := by linarith
    have aux_sym_5488 : (((⌈c'⌉ - 1 : ℤ)) : ℝ) < (((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2 := by push_cast; linarith
    have hm : ⌈c'⌉ - 1 < ⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ := Int.lt_ceil.mpr aux_sym_5488
    have hm' : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : ⌈c'⌉ ≤ ⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉)
    calc (x ⊞₂ y).step c ≤ F ((((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2) := by
          rw [aux_sym_6440.aux_lem_27740]
          exact iInf₂_le _ (Set.mem_Iio.mpr (by linarith))
      _ ≤ F ((⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ : ℤ) : ℝ) := h_step_2030 _
      _ ≤ F ((⌈c'⌉ : ℤ) : ℝ) := hanti hm'
      _ ≤ F c' := hanti (Int.le_ceil c')
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675.IInfISupNs

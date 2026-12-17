module
public import Proofs.Measure.MeasureZmodFilterDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs30

theorem zmod_injective_of_finset_lem {κ m N n : ℕ} {𝓔 : Finset (AuxStruct196 κ m → ℤ)} (hinj : Function.Injective (finsetDef_400 𝓔 N))
    {aux_sym_2776 : ℝ} (hR : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (hn : 2 * aux_sym_2776 < (2 : ℝ) ^ n) :
    Function.Injective fun (x : aux_sym_8954 𝓔 N) (α : AuxStruct196 κ m) => ((finsetDef_400 𝓔 N x α : ℤ) : ZMod (2 ^ n)) := by
  intro x y hxy
  apply hinj
  funext α
  have h : ((finsetDef_400 𝓔 N x α : ℤ) : ZMod (2 ^ n)) = ((finsetDef_400 𝓔 N y α : ℤ) : ZMod (2 ^ n)) := congrFun hxy α
  have hd : ((2 ^ n : ℕ) : ℤ) ∣ finsetDef_400 𝓔 N y α - finsetDef_400 𝓔 N x α :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (finsetDef_400 𝓔 N x α) (finsetDef_400 𝓔 N y α) (2 ^ n)).1 h
  have hr : |(finsetDef_400 𝓔 N y α : ℝ) - finsetDef_400 𝓔 N x α| < (2 : ℝ) ^ n :=
    calc |(finsetDef_400 𝓔 N y α : ℝ) - finsetDef_400 𝓔 N x α| ≤ |(finsetDef_400 𝓔 N y α : ℝ)| + |(finsetDef_400 𝓔 N x α : ℝ)| := abs_sub _ _
      _ ≤ aux_sym_2776 + aux_sym_2776 := add_le_add (hR y α) (hR x α)
      _ = 2 * aux_sym_2776 := by ring
      _ < 2 ^ n := hn
  have hz : |finsetDef_400 𝓔 N y α - finsetDef_400 𝓔 N x α| < ((2 ^ n : ℕ) : ℤ) := by
    have : ((|finsetDef_400 𝓔 N y α - finsetDef_400 𝓔 N x α| : ℤ) : ℝ) < (((2 ^ n : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      exact hr
    exact_mod_cast this
  have := Int.eq_zero_of_abs_lt_dvd hd hz
  linarith

end aux_sym_10207.Filter.MeasureZmodNs30

import Proofs.NumberField.NumberFieldPlaceMvpoly8

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.E.AuxNs5223 (aux_sym_6686 aux_sym_10288)

namespace AuxNs843

theorem aux_sym_420 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold aux_sym_10288 aux_sym_6686
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem finsupp_sum_le_lem {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end AuxNs843

open AuxNs843 in
theorem aux_lem_25199 : numberFieldMvpolyRingHomDef_18 := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ aux_sym_8921 i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (aux_sym_8921 i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (aux_sym_10288 n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (aux_sym_10288 n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          finsupp_sum_le_lem _ _ (aux_sym_420 n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (aux_sym_8921 i))
      _ = (n + 1) * k ^ 3 := by ring

end aux_sym_5167.aux_sym_10058.AuxNs5223

module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2212
open TopologicalSpace SchemesCurvesPointsNs

theorem sum_mem_of_supp_lem_2 {α : Type*} {l : α → ℝ} (hl : l.support.Finite)
    (p : α → Prop) :
    ∃ T : Finset α, (∀ w ∈ T, p w) ∧ ∑ᶠ (w : α) (_ : p w), l w = ∑ w ∈ T, l w := by
  classical
  refine ⟨hl.toFinset.filter p, fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hl.toFinset.filter p)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp [finsum_eq_if, (Finset.mem_filter.1 hw).2]
  · intro w hw
    rw [Function.mem_support, finsum_eq_if] at hw
    split_ifs at hw with hp
    · simp [hp, hw]
    · exact absurd rfl hw

theorem log_ne_zero_lem_22 {F : Type} [Field F] [NumberField F] (w : Place F) : 0 ≤ w.logNorm := by
  cases w with
  | inl v => simp [Place.logNorm]
  | inr v => exact Real.log_natCast_nonneg _

theorem core_arithmetic_ne_lem_24 (hU : SchemesCurvesNs120) {k : Type} [Field k] {V : SchemesCurvesPointsNs k}
    (D : V.SchemesCurvesNs8) (Z : Closeds V.X) (IsConvexMeasureExistsPred82 : Z ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ Z ≤ Z' ∧ D.supp_eventually_lem ⊆ Z' := by
  obtain ⟨-, hsupp, hunion⟩ := hU k V
  obtain ⟨Z₁, h_step_hyp_40950, hs⟩ := hsupp D
  obtain ⟨Z', hZ', hle⟩ :=
    hunion Bool (fun b => if b then Z else Z₁) (by intro b; cases b <;> simpa)
  exact ⟨Z', hZ', by simpa using hle true,
    hs.trans (by simpa using SetLike.coe_subset_coe.2 (hle false))⟩

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2212

module
public import Proofs.SchemesCurves.CompleteVarietiesPlace

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.WittSubspaceNs188
open NumberField Module Arithmetic2.CompleteVarieties

variable {F : Type} [Field F] [NumberField F]
theorem fin_place_finite_of_inf_place_lem {M : Type} [AddCommMonoid M] (f : Place F → M) (hf : (fun v : FinitePlace F => f (.inr v)).support.Finite) :
    ∑ᶠ w, f w = ∑ v : InfinitePlace F, f (.inl v) + ∑ᶠ v : FinitePlace F, f (.inr v) := by
  classical
  have hsub : Function.support f ⊆ ((Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset : Set (Place F)) := by
    rintro (v | v) core_arithmetic_eq_lem_15176
    · simp
    · simpa using core_arithmetic_eq_lem_15176
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_disjSum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset) (by simp)]

theorem inf_place_fin_place_log_ne_zero_lem {x : F} (hx : x ≠ 0) : {w : Place F | w.norm x ≠ 1}.Finite := by
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → Place F)).union
    ((FinitePlace.hasFiniteMulSupport hx).image Sum.inr)).subset ?_
  rintro (v | v) core_arithmetic_eq_lem_15176
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, core_arithmetic_eq_lem_15176, rfl⟩

theorem fin_place_log_eq_zero_of_sum_lem {x : F} (hx : x ≠ 0) : ∑ᶠ w : Place F, Real.log (w.norm x) = 0 := by
  have hpos : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have hfin : (fun v : FinitePlace F => Real.log (Place.norm (Sum.inr v) x)).support.Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v core_arithmetic_eq_lem_15176 => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at core_arithmetic_eq_lem_15176 ⊢
    intro h
    exact core_arithmetic_eq_lem_15176 (by simp [Place.norm, h])
  rw [fin_place_finite_of_inf_place_lem _ hfin]
  simp only [Place.norm]
  rw [← Real.log_finprod hpos, ← Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.2 hx) _).ne',
    ← Real.log_mul (Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.2 hx) _).ne'
      (finprod_ne_zero fun v => (hpos v).ne'), prod_abs_eq_one hx, Real.log_one]
end Arithmetic2.CompleteVarieties.WittSubspaceNs188

module
public import Proofs.WittSubspace.Local2InfPlaceFin

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.Local2
open NumberField

theorem fin_place_eq_lem_4 : InfPlaceFinPlaceLogStruct4 := by
  intro F _ _ x hx
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace F => Real.log (w x)) ⊆
      Function.mulSupport fun w : FinitePlace F => w x := by
    intro w hw h
    exact hw (by simp only at h ⊢; rw [h, Real.log_one])
  refine ⟨hfin.subset hsub, ?_⟩
  have h_finrank_le_hyp_114 : ∀ w : FinitePlace F, 0 < w x := fun w => w.pos_iff.2 hx
  have h_step_hyp_37166 : ∀ v : InfinitePlace F, 0 < v x := fun v => v.pos_iff.2 hx
  have key := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp)] at key
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simpa using hsub)]
  have diff_on_diff_exists_lem_8 := congrArg Real.log key
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => (pow_pos (h_step_hyp_37166 v) _).ne')
    (Finset.prod_ne_zero_iff.2 fun w _ => (h_finrank_le_hyp_114 w).ne'), Real.log_prod (fun v _ => (pow_pos (h_step_hyp_37166 v) _).ne'),
    Real.log_prod (fun w _ => (h_finrank_le_hyp_114 w).ne')] at diff_on_diff_exists_lem_8
  simpa only [Real.log_pow] using diff_on_diff_exists_lem_8

end Arithmetic2.AbelianHeightsRootsNs.Frame.Local2

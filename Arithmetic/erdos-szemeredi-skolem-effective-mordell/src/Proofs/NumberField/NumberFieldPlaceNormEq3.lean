module
public import Proofs.Scheme.SchemeNumberFieldPlace

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs1230
open NumberField Module aux_sym_5167.AuxNs416

variable {F : Type} [Field F] [NumberField F]
theorem place_sum_eq_lem {M : Type} [AddCommMonoid M] (f : aux_sym_9762 F → M) (hf : (fun v : FinitePlace F => f (.inr v)).support.Finite) :
    ∑ᶠ w, f w = ∑ v : InfinitePlace F, f (.inl v) + ∑ᶠ v : FinitePlace F, f (.inr v) := by
  classical
  have hsub : Function.support f ⊆ ((Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset : Set (aux_sym_9762 F)) := by
    rintro (v | v) aux_sym_6589
    · simp
    · simpa using aux_sym_6589
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_disjSum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset) (by simp)]

theorem norm_ne_lem {x : F} (hx : x ≠ 0) : {w : aux_sym_9762 F | w.norm x ≠ 1}.Finite := by
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → aux_sym_9762 F)).union
    ((FinitePlace.hasFiniteMulSupport hx).image Sum.inr)).subset ?_
  rintro (v | v) aux_sym_6589
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, aux_sym_6589, rfl⟩

theorem norm_log_eq_zero_lem {x : F} (hx : x ≠ 0) : ∑ᶠ w : aux_sym_9762 F, Real.log (w.norm x) = 0 := by
  have hpos : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have hfin : (fun v : FinitePlace F => Real.log (aux_sym_9762.norm (Sum.inr v) x)).support.Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v aux_sym_6589 => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at aux_sym_6589 ⊢
    intro h
    exact aux_sym_6589 (by simp [aux_sym_9762.norm, h])
  rw [place_sum_eq_lem _ hfin]
  simp only [aux_sym_9762.norm]
  rw [← Real.log_finprod hpos, ← Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.2 hx) _).ne',
    ← Real.log_mul (Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.2 hx) _).ne'
      (finprod_ne_zero fun v => (hpos v).ne'), prod_abs_eq_one hx, Real.log_one]
end aux_sym_5167.AuxNs416.AuxNs1230

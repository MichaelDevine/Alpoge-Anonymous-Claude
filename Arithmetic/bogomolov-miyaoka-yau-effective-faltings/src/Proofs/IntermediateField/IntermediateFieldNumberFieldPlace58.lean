import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

open NumberField in
theorem aux_lem_28959 : auxDef_4339 := by
  intro aux_sym_1303 hp E _ _ _ T
  have add (y y') (h : auxDef_241 T y) (h' : auxDef_241 T y') :
      auxDef_241 T (fun v => y v + y' v) ∧ T.aux_sym_134 (fun v => y v + y' v) = T.aux_sym_134 y + T.aux_sym_134 y' := by
    refine ⟨(h.union h').subset (Function.support_add _ _), ?_⟩
    simp only [Ext.aux_sym_134, mul_add, Finset.sum_add_distrib]
    rw [finsum_add_distrib h h']
    ring
  have zero : auxDef_241 T (fun _ => 0) ∧ T.aux_sym_134 (fun _ => 0) = 0 := by simp [auxDef_241, Ext.aux_sym_134]
  refine ⟨fun v => ?_, fun y y' h h' => ⟨(add y y' h h').1, (add y y' h h').2, fun c h1 h2 => ?_⟩,
    fun y c h => ⟨h.subset fun v aux_sym_6589 => right_ne_zero_of_mul aux_sym_6589, ?_⟩, fun ι _ y h => ?_, fun a ha => ?_⟩
  · have hna : IsNonarchimedean (fun x : E => v x) := fun a b => FinitePlace.add_le v a b
    obtain ⟨β, hβ⟩ := aux_sym_1303 aux_sym_7787 (T.fin v) fun n => by
      rw [← map_natCast (algebraMap E aux_sym_7787), T.aux_sym_5051]
      exact hna.apply_natCast_le_one (by simp) (map_one v)
    rw [hβ]
    exact of_valuation_nnreal_lem_2 β
  · have h3 : ∑ᶠ v, y (T.fin v) ≤ ∑ᶠ v, y' (T.fin v) := finsum_le_finsum' h h' h2
    have h4 : ∑ v : InfinitePlace E, v.mult * y (T.inf v) ≤ ∑ v : InfinitePlace E, v.mult * (y' (T.inf v) + c) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (Nat.cast_nonneg _)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at h4
    simp only [Ext.aux_sym_134]
    linarith
  · simp only [Ext.aux_sym_134, mul_add, Finset.mul_sum, mul_finsum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa using zero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨(add _ _ (h i) ih.1).1, by rw [(add _ _ (h i) ih.1).2, ih.2]⟩
  · obtain ⟨c, rfl⟩ := ha
    by_cases hc : c = 0
    · simpa [hc] using zero
    have h1 := (hp.sum E T Unit (fun _ => up c) fun _ => ⟨c, rfl⟩).1 fun h => hc (by simpa using congrFun h ())
    have h2 := hp.rel E Unit fun _ => c
    rw [← h2, Height.logHeight_eq_zero_of_subsingleton] at h1
    simpa [auxDef_241] using h1

end aux_sym_5167.AuxNs6225.AuxStruct29

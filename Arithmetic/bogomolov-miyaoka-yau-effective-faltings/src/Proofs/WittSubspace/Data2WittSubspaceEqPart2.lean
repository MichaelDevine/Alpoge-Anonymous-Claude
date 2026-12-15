import Proofs.ArtinGalois.Data2SumProdStruct

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

open NumberField in
theorem witt_subspace_eq_lem_3100 : IsArtinGaloisEqPred698 := by
  intro matrixLinearDef_184 hp E _ _ _ T
  have add (y y') (h : mvpolyPolyDef_48 T y) (h' : mvpolyPolyDef_48 T y') :
      mvpolyPolyDef_48 T (fun v => y v + y' v) ∧ T.matrix_linear_eq_lem_60 (fun v => y v + y' v) = T.matrix_linear_eq_lem_60 y + T.matrix_linear_eq_lem_60 y' := by
    refine ⟨(h.union h').subset (Function.support_add _ _), ?_⟩
    simp only [Ext.matrix_linear_eq_lem_60, mul_add, Finset.sum_add_distrib]
    rw [finsum_add_distrib h h']
    ring
  have zero : mvpolyPolyDef_48 T (fun _ => 0) ∧ T.matrix_linear_eq_lem_60 (fun _ => 0) = 0 := by simp [mvpolyPolyDef_48, Ext.matrix_linear_eq_lem_60]
  refine ⟨fun v => ?_, fun y y' h h' => ⟨(add y y' h h').1, (add y y' h h').2, fun c h1 h2 => ?_⟩,
    fun y c h => ⟨h.subset fun v core_arithmetic_eq_lem_15176 => right_ne_zero_of_mul core_arithmetic_eq_lem_15176, ?_⟩, fun ι _ y h => ?_, fun a ha => ?_⟩
  · have hna : IsNonarchimedean (fun x : E => v x) := fun a b => FinitePlace.add_le v a b
    obtain ⟨β, hβ⟩ := matrixLinearDef_184 ArtinGaloisStruct462 (T.fin v) fun n => by
      rw [← map_natCast (algebraMap E ArtinGaloisStruct462), T.mvpoly_poly_exists_lem_152]
      exact hna.apply_natCast_le_one (by simp) (map_one v)
    rw [hβ]
    exact core_arithmetic_eq_lem_6932 β
  · have h3 : ∑ᶠ v, y (T.fin v) ≤ ∑ᶠ v, y' (T.fin v) := finsum_le_finsum' h h' h2
    have h4 : ∑ v : InfinitePlace E, v.mult * y (T.inf v) ≤ ∑ v : InfinitePlace E, v.mult * (y' (T.inf v) + c) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (Nat.cast_nonneg _)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at h4
    simp only [Ext.matrix_linear_eq_lem_60]
    linarith
  · simp only [Ext.matrix_linear_eq_lem_60, mul_add, Finset.mul_sum, mul_finsum]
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
    simpa [mvpolyPolyDef_48] using h1

end Arithmetic2.Parshin.Data2

import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Filter Module AuxNs5946
open scoped Classical

theorem aux_lem_17859 : auxDef_5242 := by
  intro P I U K _ _ _ φ κ _ a hφ _ S T hS hT f hf
  obtain ⟨s, hsS, hs0⟩ := hS
  obtain ⟨t, htT, aux_sym_9449⟩ := hT
  filter_upwards [eventually_of_filter_lem_4 hφ hf, hφ.aux_sym_356 hs0, hφ.aux_sym_356 aux_sym_9449] with i hi hsi hti
  intro E _ _ _ T' aux_sym_7472
  have hS := (P.sum E T' S (fun x : S => φ i x) fun x => aux_sym_7472 x (Finset.mem_union_left _ x.2)).1
    fun h => hsi (congrFun h ⟨s, hsS⟩)
  have hT := (P.sum E T' T (fun x : T => φ i x) fun x => aux_sym_7472 x (Finset.mem_union_right _ x.2)).1
    fun h => hti (congrFun h ⟨t, htT⟩)
  have hfe : (fun v => f ⟨aux_sym_7787, φ i, v⟩) =
      fun v => Real.log (⨆ x : S, v (φ i x)) - Real.log (⨆ x : T, v (φ i x)) := funext hi
  refine ⟨?_, ?_⟩
  · refine (hS.1.union hT.1).subset fun v aux_sym_6589 => ?_
    rw [Function.mem_support, hi] at aux_sym_6589
    exact Function.support_sub (fun v => Real.log (⨆ x : S, T'.fin v (φ i x)))
      (fun v => Real.log (⨆ x : T, T'.fin v (φ i x))) aux_sym_6589
  · rw [hfe]
    have hsum : ∀ g h : AbsoluteValue aux_sym_7787 ℝ → ℝ, (Function.support fun v => g (T'.fin v)).Finite →
        (Function.support fun v => h (T'.fin v)).Finite →
        T'.aux_sym_134 (fun v => g v - h v) = T'.aux_sym_134 g - T'.aux_sym_134 h := by
      intro g h hg hh
      simp only [Ext.aux_sym_134, mul_sub, Finset.sum_sub_distrib, finsum_sub_distrib hg hh]
      ring
    rw [hsum _ _ hS.1 hT.1, hS.2, hT.2]
    simp only [aux_decl_381]
    ring

end aux_sym_5167.AuxNs6225.aux_sym_170

import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Filter Module DynamicalSetting
open scoped Classical

theorem core_arithmetic_eq_lem_13818 : IsArtinGaloisEqPred850 := by
  intro P I U K _ _ _ φ κ _ a hφ _ S T hS hT f hf
  obtain ⟨s, hsS, hs0⟩ := hS
  obtain ⟨t, htT, matrix_linear_exists_lem_1318⟩ := hT
  filter_upwards [core_arithmetic_eventually_lem_58 hφ hf, hφ.matrix_linear_ne_zero_lem_18 hs0, hφ.matrix_linear_ne_zero_lem_18 matrix_linear_exists_lem_1318] with i hi hsi hti
  intro E _ _ _ T' core_arithmetic_prop_lem_2620
  have hS := (P.sum E T' S (fun x : S => φ i x) fun x => core_arithmetic_prop_lem_2620 x (Finset.mem_union_left _ x.2)).1
    fun h => hsi (congrFun h ⟨s, hsS⟩)
  have hT := (P.sum E T' T (fun x : T => φ i x) fun x => core_arithmetic_prop_lem_2620 x (Finset.mem_union_right _ x.2)).1
    fun h => hti (congrFun h ⟨t, htT⟩)
  have hfe : (fun v => f ⟨ArtinGaloisStruct462, φ i, v⟩) =
      fun v => Real.log (⨆ x : S, v (φ i x)) - Real.log (⨆ x : T, v (φ i x)) := funext hi
  refine ⟨?_, ?_⟩
  · refine (hS.1.union hT.1).subset fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Function.mem_support, hi] at core_arithmetic_eq_lem_15176
    exact Function.support_sub (fun v => Real.log (⨆ x : S, T'.fin v (φ i x)))
      (fun v => Real.log (⨆ x : T, T'.fin v (φ i x))) core_arithmetic_eq_lem_15176
  · rw [hfe]
    have hsum : ∀ g h : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ, (Function.support fun v => g (T'.fin v)).Finite →
        (Function.support fun v => h (T'.fin v)).Finite →
        T'.matrix_linear_eq_lem_60 (fun v => g v - h v) = T'.matrix_linear_eq_lem_60 g - T'.matrix_linear_eq_lem_60 h := by
      intro g h hg hh
      simp only [Ext.matrix_linear_eq_lem_60, mul_sub, Finset.sum_sub_distrib, finsum_sub_distrib hg hh]
      ring
    rw [hsum _ _ hS.1 hT.1, hS.2, hT.2]
    simp only [mvpoly_poly_lin_indep_le_lem]
    ring

end Arithmetic2.Parshin.LinearRecurrenceNs8

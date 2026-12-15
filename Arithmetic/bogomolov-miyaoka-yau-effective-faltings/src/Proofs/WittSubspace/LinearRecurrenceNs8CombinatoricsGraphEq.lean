import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Module NumberField DynamicalSetting Filter
open scoped Classical Pointwise

namespace WittSubspaceNs496

theorem combinatorics_graph_eq_of_prime_lem_104 {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] (T : Ext E)
    {f g : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ} (hf : (Function.support fun v => f (T.fin v)).Finite)
    (hg : (Function.support fun v => g (T.fin v)).Finite) :
    T.matrix_linear_eq_lem_60 (fun v => f v + g v) = T.matrix_linear_eq_lem_60 f + T.matrix_linear_eq_lem_60 g := by
  unfold Ext.matrix_linear_eq_lem_60
  rw [finsum_add_distrib hf hg]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem WittSubspaceStruct202 (hP : WittSubspaceNs2.WittSubspaceNs188) (Z : Finset ArtinGaloisStruct462) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E ArtinGaloisStruct462) (T : Ext E),
      WittSubspaceNs2.Std T ∧ ∀ a ∈ Z, ArtinGaloisNs846 E a := by
  obtain ⟨-, h2, -⟩ := hP.plain ℚ
  obtain ⟨E, _, _, _, -, hE⟩ := h2 Z
  obtain ⟨T, hT⟩ := hP.ext E
  exact ⟨E, _, _, _, T, hT, hE⟩

theorem finrank_matrix_lt_lem (E : Type) [Field E] [NumberField E] : (0 : ℝ) < finrank ℚ E :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem finrank_log_supp_eq_lem (hP : WittSubspaceNs2.WittSubspaceNs188) {K E : Type} [Field K] [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462]
    (T : Ext E) (φ : K → ArtinGaloisStruct462) (S : Finset K) (hE : ∀ s ∈ S, ArtinGaloisNs846 E (φ s)) (hS : ∃ s ∈ S, φ s ≠ 0) :
    (Function.support fun v => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ, T.fin v⟩ S)).Finite ∧
      T.matrix_linear_eq_lem_60 (fun v => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ, v⟩ S)) = finrank ℚ E * mvpoly_poly_lin_indep_le_lem φ S := by
  obtain ⟨s, hs, h0⟩ := hS
  have coeff_ne_zero_of_val_lem : (fun a : S => φ a) ≠ 0 := fun h => h0 (congrFun h ⟨s, hs⟩)
  exact (hP.sum E T S (fun a : S => φ a) (fun a => hE a a.2)).1 coeff_ne_zero_of_val_lem

theorem log_height_le_lem_84 {K : Type} (φ : K → ArtinGaloisStruct462) (S : Finset K) : 0 ≤ mvpoly_poly_lin_indep_le_lem φ S := by
  unfold mvpoly_poly_lin_indep_le_lem height_2
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

theorem artin_galois_eq_lem_30 {K ι : Type} [Fintype ι] [DecidableEq K] (g : K → ℝ) (c : ι → K) :
    (⨆ a : (Finset.univ.image c : Finset K), g a) = ⨆ j, g (c j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty (Finset.univ.image c : Finset K) :=
      ⟨fun ⟨a, ha⟩ => by obtain ⟨j, -, -⟩ := Finset.mem_image.mp ha; exact hι.false j⟩
    simp
  · have : Nonempty (Finset.univ.image c : Finset K) :=
      ⟨⟨c hι.some, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    apply le_antisymm
    · refine ciSup_le fun ⟨a, ha⟩ => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
      exact le_ciSup (Finite.bddAbove_range fun j => g (c j)) j
    · exact ciSup_le fun j => le_ciSup (f := fun a : (Finset.univ.image c : Finset K) => g a)
        (Finite.bddAbove_range _) ⟨c j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

theorem witt_subspace_le_lem_1034 (hP : WittSubspaceNs2.WittSubspaceNs188) {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] (T : Ext E)
    (hT : WittSubspaceNs2.Std T) {A B : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ} {M L : ℕ} (hM : M ≠ 0)
    (hA : (Function.support fun v => A (T.fin v)).Finite) (hB : (Function.support fun v => B (T.fin v)).Finite)
    (h : ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, Real.log (v (M : ArtinGaloisStruct462)) + A v ≤ Real.log L + B v ∧
      (IsNonarchimedean v → Real.log (v (M : ArtinGaloisStruct462)) + A v ≤ B v)) :
    T.matrix_linear_eq_lem_60 A ≤ T.matrix_linear_eq_lem_60 B + finrank ℚ E * Real.log L := by
  obtain ⟨-, -, -, -, hn⟩ := hP.plain E
  obtain ⟨submodule_le_lem_172, hns⟩ := hn M hM
  have hMq : (M : ArtinGaloisStruct462) = up (M : E) := (map_natCast (algebraMap E ArtinGaloisStruct462) M).symm
  have hinf : ∀ u, A (T.inf u) ≤ B (T.inf u) + (Real.log L - Real.log M) := fun u => by
    obtain ⟨σ, hσ⟩ := hT.inf u
    have h1 := (h (T.inf u)).1
    rw [hσ, map_natCast, Complex.norm_natCast] at h1
    linarith
  have hfin : ∀ u : FinitePlace E, A (T.fin u) ≤ B (T.fin u) - Real.log (u (M : E)) := fun u => by
    have h1 := (h (T.fin u)).2 (hT.fin u)
    rw [hMq, T.mvpoly_poly_exists_lem_152] at h1
    linarith
  have hm : (∑ u : InfinitePlace E, (u.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have sInf : ∑ u : InfinitePlace E, (u.mult : ℝ) * A (T.inf u) ≤
      ∑ u : InfinitePlace E, (u.mult : ℝ) * B (T.inf u) + finrank ℚ E * (Real.log L - Real.log M) := by
    calc _ ≤ ∑ u : InfinitePlace E, (u.mult : ℝ) * (B (T.inf u) + (Real.log L - Real.log M)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hinf u) (Nat.cast_nonneg _)
      _ = _ := by rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]; simp only [mul_add]
  have h_sum_hyp_108 : ∑ᶠ u, A (T.fin u) ≤ ∑ᶠ u, B (T.fin u) + finrank ℚ E * Real.log M := by
    have hg : (Function.support fun u : FinitePlace E => B (T.fin u) - Real.log (u (M : E))).Finite :=
      (hB.union submodule_le_lem_172).subset (Function.support_sub _ _)
    calc _ ≤ ∑ᶠ u : FinitePlace E, (B (T.fin u) - Real.log (u (M : E))) := finsum_le_finsum hA hg hfin
      _ = _ := by rw [finsum_sub_distrib hB submodule_le_lem_172, hns]; ring
  unfold Ext.matrix_linear_eq_lem_60
  linarith

end WittSubspaceNs496

open WittSubspaceNs496 in
theorem witt_subspace_eq_lem_2752 : IsArtinGaloisEqPred2128 := by
  unfold IsArtinGaloisEqPred2128 Heights IsArtinGaloisPropPred128
  intro hP hSup h_step_hyp_45124 I U K _ _ _ φ κ _ a hφ _
  refine ⟨fun S T hS hT => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, matrix_linear_exists_lem_1318⟩ := hT
    filter_upwards [core_arithmetic_eventually_lem_58 hφ (hSup K S T).2, core_arithmetic_eventually_lem_58 hφ (hSup K T S).2, hφ.matrix_linear_ne_zero_lem_18 hs0, hφ.matrix_linear_ne_zero_lem_18 matrix_linear_exists_lem_1318,
      hφ.mul s t] with i h1 h2 h3 h4 h5
    refine ⟨log_height_le_lem_84 _ _, ?_⟩
    obtain ⟨E, _, _, _, sum_eq_lem_416, -, hE⟩ := WittSubspaceStruct202 hP ((S ∪ T ∪ S * T).image (φ i))
    have core_arithmetic_prop_lem_2620 : ∀ x ∈ S ∪ T ∪ S * T, ArtinGaloisNs846 E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨IsCoreArithmeticEqPred1338, coreArithmeticDef_1410⟩ := finrank_log_supp_eq_lem hP sum_eq_lem_416 (φ i) S (fun x hx => core_arithmetic_prop_lem_2620 x (by simp [hx])) ⟨s, hsS, h3⟩
    obtain ⟨artinGaloisDef_540, eT⟩ := finrank_log_supp_eq_lem hP sum_eq_lem_416 (φ i) T (fun x hx => core_arithmetic_prop_lem_2620 x (by simp [hx])) ⟨t, htT, h4⟩
    obtain ⟨-, h_step_hyp_39800⟩ := finrank_log_supp_eq_lem hP sum_eq_lem_416 (φ i) (S * T) (fun x hx => core_arithmetic_prop_lem_2620 x (by simp [hx]))
      ⟨s * t, Finset.mul_mem_mul hsS htT, by rw [h5]; exact mul_ne_zero h3 h4⟩
    have h_eq_hyp_9734 : (fun v => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ (S * T))) =
        fun v => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ S) + Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ T) := by
      funext v
      have pS : 0 < ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ S := (h1 v).2.mpr ⟨s, hsS, hs0⟩
      have mvpolyPolyIdealDef_116 : 0 < ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ T := (h2 v).2.mpr ⟨t, htT, matrix_linear_exists_lem_1318⟩
      rw [← Real.log_mul pS.ne' mvpolyPolyIdealDef_116.ne']
      exact congrArg Real.log (h1 v).1
    exact mul_left_cancel₀ (finrank_matrix_lt_lem E).ne' (by rw [← h_step_hyp_39800, h_eq_hyp_9734, combinatorics_graph_eq_of_prime_lem_104 sum_eq_lem_416 IsCoreArithmeticEqPred1338 artinGaloisDef_540, coreArithmeticDef_1410, eT, mul_add])
  · intro hD
    obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, matrix_linear_exists_lem_1318⟩ := hT
    obtain ⟨M, L, hM, hL, hC⟩ := h_step_hyp_45124 K S T hD
    refine ⟨Real.log L, ?_⟩
    filter_upwards [core_arithmetic_eventually_lem_58 hφ hC, core_arithmetic_eventually_lem_58 hφ (hSup K S T).2, core_arithmetic_eventually_lem_58 hφ (hSup K T S).2, hφ.matrix_linear_ne_zero_lem_18 hs0,
      hφ.matrix_linear_ne_zero_lem_18 matrix_linear_exists_lem_1318] with i h1 h2 h3 h4 h5
    obtain ⟨E, _, _, _, sum_eq_lem_416, h_eq_hyp_5802, hE⟩ := WittSubspaceStruct202 hP ((S ∪ T).image (φ i))
    have core_arithmetic_prop_lem_2620 : ∀ x ∈ S ∪ T, ArtinGaloisNs846 E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨IsCoreArithmeticEqPred1338, coreArithmeticDef_1410⟩ := finrank_log_supp_eq_lem hP sum_eq_lem_416 (φ i) S (fun x hx => core_arithmetic_prop_lem_2620 x (by simp [hx])) ⟨s, hsS, h4⟩
    obtain ⟨artinGaloisDef_540, eT⟩ := finrank_log_supp_eq_lem hP sum_eq_lem_416 (φ i) T (fun x hx => core_arithmetic_prop_lem_2620 x (by simp [hx])) ⟨t, htT, h5⟩
    have hMq : (M : ArtinGaloisStruct462) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hle : ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ,
        Real.log (v (M : ArtinGaloisStruct462)) + Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ S) ≤
          Real.log L + Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ T) ∧
        (IsNonarchimedean v → Real.log (v (M : ArtinGaloisStruct462)) + Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ S) ≤
          Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ T)) := by
      intro v
      have core_arithmetic_eq_lem_15176 : 0 < v (M : ArtinGaloisStruct462) := v.pos hMq
      have pS : 0 < ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ S := (h2 v).2.mpr ⟨s, hsS, hs0⟩
      have mvpolyPolyIdealDef_116 : 0 < ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ T := (h3 v).2.mpr ⟨t, htT, matrix_linear_exists_lem_1318⟩
      refine ⟨?_, fun hna => ?_⟩
      · rw [← Real.log_mul core_arithmetic_eq_lem_15176.ne' pS.ne', ← Real.log_mul hL'.ne' mvpolyPolyIdealDef_116.ne']
        exact Real.log_le_log (mul_pos core_arithmetic_eq_lem_15176 pS) (h1 v).1
      · rw [← Real.log_mul core_arithmetic_eq_lem_15176.ne' pS.ne']
        exact Real.log_le_log (mul_pos core_arithmetic_eq_lem_15176 pS) ((h1 v).2 hna)
    have key := witt_subspace_le_lem_1034 hP sum_eq_lem_416 h_eq_hyp_5802 hM IsCoreArithmeticEqPred1338 artinGaloisDef_540 hle
    rw [coreArithmeticDef_1410, eT] at key
    have hd := finrank_matrix_lt_lem E
    nlinarith
  · intro f i
    have : Subsingleton (({f} : Finset K) : Type) :=
      ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)⟩
    unfold mvpoly_poly_lin_indep_le_lem height_2
    rw [Height.logHeight_eq_zero_of_subsingleton, zero_div]
  · intro ι _ c
    filter_upwards [hφ.one] with i h1
    obtain ⟨E, _, _, _, sum_eq_lem_416, -, hE⟩ := WittSubspaceStruct202 hP ((insert 1 (Finset.univ.image c)).image (φ i))
    have core_arithmetic_prop_lem_2620 : ∀ x ∈ insert 1 (Finset.univ.image c), ArtinGaloisNs846 E (φ i x) :=
      fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨-, e1⟩ := finrank_log_supp_eq_lem hP sum_eq_lem_416 (φ i) _ core_arithmetic_prop_lem_2620 ⟨1, Finset.mem_insert_self _ _, by rw [h1]; exact one_ne_zero⟩
    have e2 := (hP.sum E sum_eq_lem_416 ι (fun j => φ i (c j))
      (fun j => core_arithmetic_prop_lem_2620 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))).2.2
    have hsup : ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ (insert 1 (Finset.univ.image c)) =
        max 1 (⨆ j, v (φ i (c j))) := by
      intro v
      obtain ⟨-, hU, -, h_step_hyp_33510, -⟩ := (hSup K {1} (Finset.univ.image c)).1 ⟨ArtinGaloisStruct462, φ i, v⟩
      rw [Finset.insert_eq, hU, h_step_hyp_33510]
      show max (v (φ i 1)) (⨆ a : (Finset.univ.image c : Finset K), v (φ i a)) = _
      rw [h1, map_one, artin_galois_eq_lem_30 (fun x => v (φ i x)) c]
    have h_eq_hyp_9734 : (fun v => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨ArtinGaloisStruct462, φ i, v⟩ (insert 1 (Finset.univ.image c)))) =
        fun v => Real.log (max 1 (⨆ j, v (φ i (c j)))) := by
      funext v
      rw [hsup v]
    exact mul_left_cancel₀ (finrank_matrix_lt_lem E).ne' (by rw [← e1, h_eq_hyp_9734]; exact e2)

end Arithmetic2.Parshin.LinearRecurrenceNs8

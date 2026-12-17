import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Module NumberField AuxNs5946 Filter
open scoped Classical Pointwise

namespace NumberFieldPlaceNs18

theorem aux_eq_lem_14568 {E : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] (T : Ext E)
    {f g : AbsoluteValue aux_sym_7787 ℝ → ℝ} (hf : (Function.support fun v => f (T.fin v)).Finite)
    (hg : (Function.support fun v => g (T.fin v)).Finite) :
    T.aux_sym_134 (fun v => f v + g v) = T.aux_sym_134 f + T.aux_sym_134 g := by
  unfold Ext.aux_sym_134
  rw [finsum_add_distrib hf hg]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem aux_lem_20194 (hP : AuxNs9.AuxNs1230) (Z : Finset aux_sym_7787) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E aux_sym_7787) (T : Ext E),
      AuxNs9.Std T ∧ ∀ a ∈ Z, AuxStruct101 E a := by
  obtain ⟨-, h2, -⟩ := hP.plain ℚ
  obtain ⟨E, _, _, _, -, hE⟩ := h2 Z
  obtain ⟨T, hT⟩ := hP.ext E
  exact ⟨E, _, _, _, T, hT, hE⟩

theorem finrank_lt_lem_4 (E : Type) [Field E] [NumberField E] : (0 : ℝ) < finrank ℚ E :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem finrank_log_eq_of_number_field_lem_4 (hP : AuxNs9.AuxNs1230) {K E : Type} [Field K] [Field E] [NumberField E] [Algebra E aux_sym_7787]
    (T : Ext E) (φ : K → aux_sym_7787) (S : Finset K) (hE : ∀ s ∈ S, AuxStruct101 E (φ s)) (hS : ∃ s ∈ S, φ s ≠ 0) :
    (Function.support fun v => Real.log (AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ, T.fin v⟩ S)).Finite ∧
      T.aux_sym_134 (fun v => Real.log (AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ, v⟩ S)) = finrank ℚ E * aux_decl_381 φ S := by
  obtain ⟨s, hs, h0⟩ := hS
  have aux_sym_8036 : (fun a : S => φ a) ≠ 0 := fun h => h0 (congrFun h ⟨s, hs⟩)
  exact (hP.sum E T S (fun a : S => φ a) (fun a => hE a a.2)).1 aux_sym_8036

theorem aux_le_lem_5620 {K : Type} (φ : K → aux_sym_7787) (S : Finset K) : 0 ≤ aux_decl_381 φ S := by
  unfold aux_decl_381 aux_decl_136
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

theorem finset_i_sup_eq_lem {K ι : Type} [Fintype ι] [DecidableEq K] (g : K → ℝ) (c : ι → K) :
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

theorem aux_le_lem_8173 (hP : AuxNs9.AuxNs1230) {E : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] (T : Ext E)
    (hT : AuxNs9.Std T) {A B : AbsoluteValue aux_sym_7787 ℝ → ℝ} {M L : ℕ} (hM : M ≠ 0)
    (hA : (Function.support fun v => A (T.fin v)).Finite) (hB : (Function.support fun v => B (T.fin v)).Finite)
    (h : ∀ v : AbsoluteValue aux_sym_7787 ℝ, Real.log (v (M : aux_sym_7787)) + A v ≤ Real.log L + B v ∧
      (IsNonarchimedean v → Real.log (v (M : aux_sym_7787)) + A v ≤ B v)) :
    T.aux_sym_134 A ≤ T.aux_sym_134 B + finrank ℚ E * Real.log L := by
  obtain ⟨-, -, -, -, hn⟩ := hP.plain E
  obtain ⟨aux_sym_6672, hns⟩ := hn M hM
  have hMq : (M : aux_sym_7787) = up (M : E) := (map_natCast (algebraMap E aux_sym_7787) M).symm
  have hinf : ∀ u, A (T.inf u) ≤ B (T.inf u) + (Real.log L - Real.log M) := fun u => by
    obtain ⟨σ, hσ⟩ := hT.inf u
    have h1 := (h (T.inf u)).1
    rw [hσ, map_natCast, Complex.norm_natCast] at h1
    linarith
  have hfin : ∀ u : FinitePlace E, A (T.fin u) ≤ B (T.fin u) - Real.log (u (M : E)) := fun u => by
    have h1 := (h (T.fin u)).2 (hT.fin u)
    rw [hMq, T.aux_sym_5051] at h1
    linarith
  have hm : (∑ u : InfinitePlace E, (u.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have sInf : ∑ u : InfinitePlace E, (u.mult : ℝ) * A (T.inf u) ≤
      ∑ u : InfinitePlace E, (u.mult : ℝ) * B (T.inf u) + finrank ℚ E * (Real.log L - Real.log M) := by
    calc _ ≤ ∑ u : InfinitePlace E, (u.mult : ℝ) * (B (T.inf u) + (Real.log L - Real.log M)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hinf u) (Nat.cast_nonneg _)
      _ = _ := by rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]; simp only [mul_add]
  have h_step_20986 : ∑ᶠ u, A (T.fin u) ≤ ∑ᶠ u, B (T.fin u) + finrank ℚ E * Real.log M := by
    have hg : (Function.support fun u : FinitePlace E => B (T.fin u) - Real.log (u (M : E))).Finite :=
      (hB.union aux_sym_6672).subset (Function.support_sub _ _)
    calc _ ≤ ∑ᶠ u : FinitePlace E, (B (T.fin u) - Real.log (u (M : E))) := finsum_le_finsum hA hg hfin
      _ = _ := by rw [finsum_sub_distrib hB aux_sym_6672, hns]; ring
  unfold Ext.aux_sym_134
  linarith

end NumberFieldPlaceNs18

open NumberFieldPlaceNs18 in
theorem aux_lem_25969 : auxDef_13412 := by
  unfold auxDef_13412 AuxNs1028 filterDef_8
  intro hP hSup h_step_39847 I U K _ _ _ φ κ _ a hφ _
  refine ⟨fun S T hS hT => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, aux_sym_9449⟩ := hT
    filter_upwards [eventually_of_filter_lem_4 hφ (hSup K S T).2, eventually_of_filter_lem_4 hφ (hSup K T S).2, hφ.aux_sym_356 hs0, hφ.aux_sym_356 aux_sym_9449,
      hφ.mul s t] with i h1 h2 h3 h4 h5
    refine ⟨aux_le_lem_5620 _ _, ?_⟩
    obtain ⟨E, _, _, _, aux_sym_1862, -, hE⟩ := aux_lem_20194 hP ((S ∪ T ∪ S * T).image (φ i))
    have aux_sym_7472 : ∀ x ∈ S ∪ T ∪ S * T, AuxStruct101 E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨aux_sym_5059, aux_sym_5370⟩ := finrank_log_eq_of_number_field_lem_4 hP aux_sym_1862 (φ i) S (fun x hx => aux_sym_7472 x (by simp [hx])) ⟨s, hsS, h3⟩
    obtain ⟨aux_sym_3610, eT⟩ := finrank_log_eq_of_number_field_lem_4 hP aux_sym_1862 (φ i) T (fun x hx => aux_sym_7472 x (by simp [hx])) ⟨t, htT, h4⟩
    obtain ⟨-, h_step_35144⟩ := finrank_log_eq_of_number_field_lem_4 hP aux_sym_1862 (φ i) (S * T) (fun x hx => aux_sym_7472 x (by simp [hx]))
      ⟨s * t, Finset.mul_mem_mul hsS htT, by rw [h5]; exact mul_ne_zero h3 h4⟩
    have h_step_55675 : (fun v => Real.log (AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ (S * T))) =
        fun v => Real.log (AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ S) + Real.log (AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ T) := by
      funext v
      have pS : 0 < AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ S := (h1 v).2.mpr ⟨s, hsS, hs0⟩
      have aux_sym_5665 : 0 < AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ T := (h2 v).2.mpr ⟨t, htT, aux_sym_9449⟩
      rw [← Real.log_mul pS.ne' aux_sym_5665.ne']
      exact congrArg Real.log (h1 v).1
    exact mul_left_cancel₀ (finrank_lt_lem_4 E).ne' (by rw [← h_step_35144, h_step_55675, aux_eq_lem_14568 aux_sym_1862 aux_sym_5059 aux_sym_3610, aux_sym_5370, eT, mul_add])
  · intro hD
    obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, aux_sym_9449⟩ := hT
    obtain ⟨M, L, hM, hL, hC⟩ := h_step_39847 K S T hD
    refine ⟨Real.log L, ?_⟩
    filter_upwards [eventually_of_filter_lem_4 hφ hC, eventually_of_filter_lem_4 hφ (hSup K S T).2, eventually_of_filter_lem_4 hφ (hSup K T S).2, hφ.aux_sym_356 hs0,
      hφ.aux_sym_356 aux_sym_9449] with i h1 h2 h3 h4 h5
    obtain ⟨E, _, _, _, aux_sym_1862, h_step_33362, hE⟩ := aux_lem_20194 hP ((S ∪ T).image (φ i))
    have aux_sym_7472 : ∀ x ∈ S ∪ T, AuxStruct101 E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨aux_sym_5059, aux_sym_5370⟩ := finrank_log_eq_of_number_field_lem_4 hP aux_sym_1862 (φ i) S (fun x hx => aux_sym_7472 x (by simp [hx])) ⟨s, hsS, h4⟩
    obtain ⟨aux_sym_3610, eT⟩ := finrank_log_eq_of_number_field_lem_4 hP aux_sym_1862 (φ i) T (fun x hx => aux_sym_7472 x (by simp [hx])) ⟨t, htT, h5⟩
    have hMq : (M : aux_sym_7787) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hle : ∀ v : AbsoluteValue aux_sym_7787 ℝ,
        Real.log (v (M : aux_sym_7787)) + Real.log (AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ S) ≤
          Real.log L + Real.log (AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ T) ∧
        (IsNonarchimedean v → Real.log (v (M : aux_sym_7787)) + Real.log (AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ S) ≤
          Real.log (AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ T)) := by
      intro v
      have aux_sym_6589 : 0 < v (M : aux_sym_7787) := v.pos hMq
      have pS : 0 < AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ S := (h2 v).2.mpr ⟨s, hsS, hs0⟩
      have aux_sym_5665 : 0 < AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ T := (h3 v).2.mpr ⟨t, htT, aux_sym_9449⟩
      refine ⟨?_, fun hna => ?_⟩
      · rw [← Real.log_mul aux_sym_6589.ne' pS.ne', ← Real.log_mul hL'.ne' aux_sym_5665.ne']
        exact Real.log_le_log (mul_pos aux_sym_6589 pS) (h1 v).1
      · rw [← Real.log_mul aux_sym_6589.ne' pS.ne']
        exact Real.log_le_log (mul_pos aux_sym_6589 pS) ((h1 v).2 hna)
    have key := aux_le_lem_8173 hP aux_sym_1862 h_step_33362 hM aux_sym_5059 aux_sym_3610 hle
    rw [aux_sym_5370, eT] at key
    have hd := finrank_lt_lem_4 E
    nlinarith
  · intro f i
    have : Subsingleton (({f} : Finset K) : Type) :=
      ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)⟩
    unfold aux_decl_381 aux_decl_136
    rw [Height.logHeight_eq_zero_of_subsingleton, zero_div]
  · intro ι _ c
    filter_upwards [hφ.one] with i h1
    obtain ⟨E, _, _, _, aux_sym_1862, -, hE⟩ := aux_lem_20194 hP ((insert 1 (Finset.univ.image c)).image (φ i))
    have aux_sym_7472 : ∀ x ∈ insert 1 (Finset.univ.image c), AuxStruct101 E (φ i x) :=
      fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨-, e1⟩ := finrank_log_eq_of_number_field_lem_4 hP aux_sym_1862 (φ i) _ aux_sym_7472 ⟨1, Finset.mem_insert_self _ _, by rw [h1]; exact one_ne_zero⟩
    have e2 := (hP.sum E aux_sym_1862 ι (fun j => φ i (c j))
      (fun j => aux_sym_7472 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))).2.2
    have hsup : ∀ v : AbsoluteValue aux_sym_7787 ℝ, AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ (insert 1 (Finset.univ.image c)) =
        max 1 (⨆ j, v (φ i (c j))) := by
      intro v
      obtain ⟨-, hU, -, h_step_29503, -⟩ := (hSup K {1} (Finset.univ.image c)).1 ⟨aux_sym_7787, φ i, v⟩
      rw [Finset.insert_eq, hU, h_step_29503]
      show max (v (φ i 1)) (⨆ a : (Finset.univ.image c : Finset K), v (φ i a)) = _
      rw [h1, map_one, finset_i_sup_eq_lem (fun x => v (φ i x)) c]
    have h_step_55675 : (fun v => Real.log (AuxNs147.aux_decl_213 ⟨aux_sym_7787, φ i, v⟩ (insert 1 (Finset.univ.image c)))) =
        fun v => Real.log (max 1 (⨆ j, v (φ i (c j)))) := by
      funext v
      rw [hsup v]
    exact mul_left_cancel₀ (finrank_lt_lem_4 E).ne' (by rw [← e1, h_step_55675]; exact e2)

end aux_sym_5167.AuxNs6225.aux_sym_170

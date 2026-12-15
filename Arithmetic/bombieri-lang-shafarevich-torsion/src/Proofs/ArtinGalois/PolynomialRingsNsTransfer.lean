import Proofs.PolynomialRings.PolynomialRingsNsArtinGaloisNs56
import Proofs.PolynomialRings.PolynomialRingsNsPolynomialRingsEq
import Proofs.TensorLiouville.SchemesCurvesNs116PolynomialRingsNs1928

namespace PolynomialRingsNs
open MvPolynomial NumberField Height Filter
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra ArtinGaloisStruct462 Φ] [MatrixLinearNs232 ArtinGaloisStruct462 Φ]

theorem ArtinGaloisNs56.transfer (hL : FinPlaceLogHeightCardStruct) (σ : ArtinGaloisNs56 U Φ) {t : Φ} (ht : Transcendental ArtinGaloisStruct462 t) (C : Finset ArtinGaloisStruct462)
    (S S₀ : Finset (Place ArtinGaloisStruct462 Φ)) (hS : ∀ v : Place ArtinGaloisStruct462 Φ, ∀ c ∈ C, v.ArtinGaloisNs3068 (t - algebraMap ArtinGaloisStruct462 Φ c) 1 → v ∈ S ∨ v ∈ S₀)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : Place ArtinGaloisStruct462 Φ, v.ArtinGaloisNs3068 t 0 → v.ArtinGaloisNs3068 g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Finset Φ, ∀ (K : Subfield ArtinGaloisStruct462) [NumberField K], (∀ g ∈ G', g ∈ σ.polynomialRingsDef_34 K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((C.card : ℝ) - 2 - S₀.card / deg_ne_lem ArtinGaloisStruct462 t - ε) * logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n t) ≤ mass_2 T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.ArtinGaloisNs3068 g M → w (σ.core_arithmetic_eq_lem_4396 K n g) ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ ^ M := by
  classical
  have coeff_ne_zero_of_val_lem : ∀ c, t - algebraMap ArtinGaloisStruct462 Φ c ≠ 0 := fun c => sub_ne_zero.2 (matrix_linear_ne_lem_2.1 ht c)
  have hfin : ∀ (v : Place ArtinGaloisStruct462 Φ) c, v.ArtinGaloisNs3068 (t - algebraMap ArtinGaloisStruct462 Φ c) 1 → v.ArtinGaloisNs3068 t 0 := fun v c h => by
    simpa using (h.mono zero_le_one).add (v.artin_galois_eq_lem_1500 c)
  obtain ⟨c₀, haux⟩ := SchemesCurvesNs116.prime_exists_lem_6 (σ := σ) ht
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (c₀ / (ε / 3)))
  have prop_fld_1538 : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM1 : c₀ ≤ M * (ε / 3) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hM.le)
  obtain ⟨A, G₁, h_ne_zero_hyp_1368, h_mem_hyp_2498, hA⟩ := haux (S₀.filter fun v => v.ArtinGaloisNs3068 t 0) M fun v core_arithmetic_eq_lem_15176 => (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2
  obtain ⟨G₂, hG₂⟩ := SchemesCurvesNs116.tensor_liouville_eq_of_fin_place_lem fun c : C => (SchemesCurvesNs116.tensor_liouville_le_lem_42 (σ := σ) ht (coeff_ne_zero_of_val_lem c) ((S ∪ S₀).filter fun v => v.ArtinGaloisNs3068 t 0)
    (fun v core_arithmetic_eq_lem_15176 => Finset.mem_filter.2 ⟨Finset.mem_union.2 (hS v c c.2 core_arithmetic_eq_lem_15176), hfin v c core_arithmetic_eq_lem_15176⟩)
    (fun v core_arithmetic_eq_lem_15176 => (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2) (insert A G) (Finset.forall_mem_insert _ _ _ |>.2 ⟨h_ne_zero_hyp_1368, hG⟩)).core_arithmetic_eq_lem_264
    (SchemesCurvesNs116.tensor_liouville_eq_of_mvpoly_poly_lem_2 ![t, algebraMap ArtinGaloisStruct462 Φ c, t - algebraMap ArtinGaloisStruct462 Φ c] (X 2) (X 0 - X 1) (by simp))
  refine ⟨insert t (C.image (algebraMap ArtinGaloisStruct462 Φ)) ∪ (G₁ ∪ G₂), fun K _ hK T₀ => ?_⟩
  have h_step_hyp_13734 := hK t (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hKC : ∀ c ∈ C, c ∈ K := fun c hc => σ.polynomial_rings_iff_lem_16.1
    (hK _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))))
  obtain ⟨c₁, h1⟩ := hA K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_left _ hg))
  obtain ⟨T₁, h2⟩ := hG₂ K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_right _ hg))
  obtain ⟨c₂, h3⟩ := hL K (C.image (ideal_prime_eq_zero_lem K)) (ε / 3) (by positivity)
  choose T₂ hT₂ using fun c : ArtinGaloisStruct462 => SchemesCurvesNs116.fin_place_le_lem_24 (ideal_prime_eq_zero_lem K c)
  rw [Finset.card_image_of_injOn fun c hc c' hc' e => by rw [← polynomial_rings_eq_lem_5984 (hKC c hc), ← polynomial_rings_eq_lem_5984 (hKC c' hc'), e]] at h3
  have h_le_hyp_1552 := σ.log_height_tendsto_eq_lem ht K h_step_hyp_13734
  filter_upwards [h1, h2, eventually_all.2 fun c : C => SchemesCurvesNs116.tensor_liouville_eventually_lem_68 σ K c,
    eventually_all.2 fun c : C => h_le_hyp_1552.eventually_gt_atTop (logHeight₁ (ideal_prime_eq_zero_lem K c)),
    h_le_hyp_1552.eventually_ge_atTop ((c₂ + mass_2 (T₀ ∪ (T₁ ∪ C.biUnion T₂)) + c₁ / M) / (ε / 3))] with n e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308
  obtain ⟨T, hT, hT'⟩ := h3 (σ.core_arithmetic_eq_lem_4396 K n t) fun h => by
    obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
    exact (matrix_linear_eq_lem_662 ⟨c, hc⟩).ne (congrArg _ e)
  obtain ⟨T', hmem⟩ : ∃ T' : Finset (FinitePlace K), ∀ w, w ∈ T' ↔ w ∈ T ∧ w ∉ T₀ ∧
      ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.ArtinGaloisNs3068 g M → w (σ.core_arithmetic_eq_lem_4396 K n g) ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ ^ M := ⟨T.filter _, fun w => Finset.mem_filter⟩
  refine ⟨T', Finset.disjoint_left.2 fun w hw => ((hmem w).1 hw).2.1, ?_, fun w hw => ((hmem w).1 hw).2.2⟩
  have k := sum_le_of_fin_place_lem_22 Finset.univ T ![fun w => w ∈ T', fun w => w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂),
      fun w => w (σ.core_arithmetic_eq_lem_4396 K n A) ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ ^ M]
    ![mass_2 T', mass_2 (T₀ ∪ (T₁ ∪ C.biUnion T₂)), logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n A) / M] (fun w hw => by
      by_cases hb : w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂)
      · exact ⟨1, Finset.mem_univ _, hb⟩
      simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hb
      obtain ⟨_, ha, hlt⟩ := hT' w hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      have hint : w (σ.core_arithmetic_eq_lem_4396 K n t) ≤ 1 := by
        have := w.add_le (σ.core_arithmetic_eq_lem_4396 K n t - ideal_prime_eq_zero_lem K c) (ideal_prime_eq_zero_lem K c)
        rw [sub_add_cancel] at this
        exact this.trans (max_le hlt.le (hT₂ c w (hb.2.2 c hc)))
      obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := e2 w hb.2.1 hint ⟨c, hc⟩
      have linear_recurrence_eq_lem_320 : σ.core_arithmetic_eq_lem_4396 K n (t - algebraMap ArtinGaloisStruct462 Φ c) = σ.core_arithmetic_eq_lem_4396 K n t - σ.core_arithmetic_eq_lem_4396 K n (algebraMap ArtinGaloisStruct462 Φ c) := by simpa using linear_recurrence_eq_lem_500
      obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_7080⟩ := linear_recurrence_eq_lem_486 (by rwa [linear_recurrence_eq_lem_320, matrix_linear_eq_lem_9940 ⟨c, hc⟩])
      obtain ⟨hv1, matrix_linear_eq_lem_4296⟩ := Finset.mem_filter.1 core_arithmetic_eq_lem_15176
      rcases Finset.mem_union.1 hv1 with h | h
      · exact ⟨0, Finset.mem_univ _, (hmem w).2 ⟨hw, hb.1, v, h, fun g hg => h_step_hyp_7080 g (Finset.mem_insert_of_mem hg)⟩⟩
      · exact ⟨2, Finset.mem_univ _, h_step_hyp_7080 A (Finset.mem_insert_self _ _) M (h_mem_hyp_2498 v (Finset.mem_filter.2 ⟨h, matrix_linear_eq_lem_4296⟩))⟩)
    fun i _ T'' _ hp => by
      fin_cases i
      exacts [fin_place_log_sum_exists_lem_2 hp, fin_place_log_sum_exists_lem_2 hp, (le_div_iff₀' prop_fld_1538).2 (log_height_le_of_fin_place_lem e1.1 M T'' hp)]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at k
  have hh := zero_le_logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n t)
  have linear_recurrence_eq_lem_844 : ((S₀.filter fun v => v.ArtinGaloisNs3068 t 0).card : ℝ) / deg_ne_lem ArtinGaloisStruct462 t ≤ S₀.card / deg_ne_lem ArtinGaloisStruct462 t :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
  have linear_recurrence_eq_lem_372 : logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n A) / M ≤ (S₀.card / deg_ne_lem ArtinGaloisStruct462 t + ε / 3) * logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n t) + c₁ / M := by
    rw [div_le_iff₀' prop_fld_1538, mul_add, mul_div_cancel₀ _ prop_fld_1538.ne', ← mul_assoc, mul_add]
    exact e1.2.trans (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_844 prop_fld_1538.le) hM1) hh) le_rfl)
  rw [div_le_iff₀ (by positivity)] at matrix_linear_eq_lem_8308
  linarith

theorem ArtinGaloisNs56.fin_place_log_height_disjoint_finite_lem (hL : FinPlaceLogHeightCardStruct) (σ : ArtinGaloisNs56 U Φ) {t : Φ} (ht : Transcendental ArtinGaloisStruct462 t)
    (S : Finset (Place ArtinGaloisStruct462 Φ)) (hS : ∀ v ∈ S, v.ArtinGaloisNs3068 t 0)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : Place ArtinGaloisStruct462 Φ, v.ArtinGaloisNs3068 t 0 → v.ArtinGaloisNs3068 g 0) :
    ∃ G' : Finset Φ, ∀ (K : Subfield ArtinGaloisStruct462) [NumberField K], (∀ g ∈ G', g ∈ σ.polynomialRingsDef_34 K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((S.card : ℝ) / deg_ne_lem ArtinGaloisStruct462 t - 3) * logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n t) ≤ mass_2 T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.ArtinGaloisNs3068 g M → w (σ.core_arithmetic_eq_lem_4396 K n g) ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ ^ M := by
  classical
  choose! r hr using fun v (core_arithmetic_eq_lem_15176 : v ∈ S) => v.abelian_heights_prop_of_mvpoly_poly_lem_34 (hS v core_arithmetic_eq_lem_15176)
  have coeff_ne_zero_of_val_lem : ∀ c, t - algebraMap ArtinGaloisStruct462 Φ c ≠ 0 := fun c => sub_ne_zero.2 (matrix_linear_ne_lem_2.1 ht c)
  have IsConvexMeasureExistsPred82 : ∀ c, ∃ Z : Finset (Place ArtinGaloisStruct462 Φ), Z.card ≤ deg_ne_lem ArtinGaloisStruct462 t ∧ ∀ v, v.ArtinGaloisNs3068 (t - algebraMap ArtinGaloisStruct462 Φ c) 1 → v ∈ Z :=
    fun c => by
    have hfin : {v : Place ArtinGaloisStruct462 Φ | 1 ≤ v.nat_deg_exists_lem (t - algebraMap ArtinGaloisStruct462 Φ c)}.Finite :=
      (abs_ne_zero_lem_46 (k := ArtinGaloisStruct462) _).subset fun v (core_arithmetic_eq_lem_15176 : 1 ≤ _) => ne_of_gt (zero_lt_one.trans_le core_arithmetic_eq_lem_15176)
    refine ⟨hfin.toFinset, ?_, fun v core_arithmetic_eq_lem_15176 => hfin.mem_toFinset.2 ((v.artin_galois_iff_lem_16 (coeff_ne_zero_of_val_lem c)).1 core_arithmetic_eq_lem_15176)⟩
    have h1 := artin_galois_eq_of_sum_lem_4 (k := ArtinGaloisStruct462) (t - algebraMap ArtinGaloisStruct462 Φ c)
    have h2 : IntermediateField.adjoin ArtinGaloisStruct462 {t - algebraMap ArtinGaloisStruct462 Φ c} = IntermediateField.adjoin ArtinGaloisStruct462 {t} :=
      le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
        (IntermediateField.adjoin_simple_le_iff.2 (by
          simpa using add_mem (IntermediateField.mem_adjoin_simple_self ArtinGaloisStruct462 (t - algebraMap ArtinGaloisStruct462 Φ c))
            (IntermediateField.algebraMap_mem _ c)))
    have h3 : deg_ne_lem ArtinGaloisStruct462 (t - algebraMap ArtinGaloisStruct462 Φ c) = deg_ne_lem ArtinGaloisStruct462 t :=
      congrArg (fun E : IntermediateField ArtinGaloisStruct462 Φ => Module.finrank E Φ) h2
    rw [h3, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun v core_arithmetic_eq_lem_15176 => hfin.mem_toFinset.2 (by
      have : max (v.nat_deg_exists_lem (t - algebraMap ArtinGaloisStruct462 Φ c)) 0 ≠ 0 := core_arithmetic_eq_lem_15176
      change 1 ≤ v.nat_deg_exists_lem (t - algebraMap ArtinGaloisStruct462 Φ c)
      omega)] at h1
    have h4 := Finset.card_nsmul_le_sum hfin.toFinset (fun v => max (v.nat_deg_exists_lem (t - algebraMap ArtinGaloisStruct462 Φ c)) 0) 1
      fun v core_arithmetic_eq_lem_15176 => le_max_of_le_left (hfin.mem_toFinset.1 core_arithmetic_eq_lem_15176)
    rw [h1, nsmul_one] at h4
    exact_mod_cast h4
  choose Z val_fld_588 hZ2 using IsConvexMeasureExistsPred82
  have hsub : S ⊆ (S.image r).biUnion Z := fun v core_arithmetic_eq_lem_15176 =>
    Finset.mem_biUnion.2 ⟨r v, Finset.mem_image_of_mem _ core_arithmetic_eq_lem_15176, hZ2 _ v (hr v core_arithmetic_eq_lem_15176)⟩
  have hcard := (Finset.card_sdiff_add_card_eq_card hsub).trans_le
    (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => val_fld_588 c)
  obtain ⟨G', h⟩ := σ.transfer hL ht (S.image r) S ((S.image r).biUnion Z \ S) (fun v c hc core_arithmetic_eq_lem_15176 =>
    (em (v ∈ S)).imp_right fun h => Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨c, hc, hZ2 c v core_arithmetic_eq_lem_15176⟩, h⟩) G hG one_pos
  refine ⟨G', fun K _ hK T₀ => (h K hK T₀).mono fun n => Exists.imp fun T hT => ⟨hT.1,
    le_trans (mul_le_mul_of_nonneg_right ?_ (zero_le_logHeight₁ _)) hT.2.1, hT.2.2⟩⟩
  have hδ : (0 : ℝ) < deg_ne_lem ArtinGaloisStruct462 t := by exact_mod_cast matrix_linear_lt_lem_2 ht
  have : ((((S.image r).biUnion Z \ S).card : ℝ) + S.card) / deg_ne_lem ArtinGaloisStruct462 t ≤ (S.image r).card :=
    (div_le_iff₀ hδ).2 (by exact_mod_cast hcard)
  rw [add_div] at this
  linarith

theorem ArtinGaloisNs56.artin_galois_le_lem_3112 (hL : FinPlaceLogHeightCardStruct) (σ : ArtinGaloisNs56 U Φ) : 0 ≤ polynomial_rings_prop_of_mvpoly_poly_lem_412 ArtinGaloisStruct462 Φ := by
  classical
  obtain ⟨t, C, S, ht, hS, h_norm_hyp_100⟩ := card_exists_lem_98 (k := ArtinGaloisStruct462) (Φ := Φ)
  have hδ : (0 : ℝ) < deg_ne_lem ArtinGaloisStruct462 t := by exact_mod_cast matrix_linear_lt_lem_2 ht
  obtain ⟨G', h⟩ := σ.transfer hL ht C ∅ S (fun v c hc core_arithmetic_eq_lem_15176 => .inr (hS v c hc core_arithmetic_eq_lem_15176)) ∅ (by simp)
    (ε := 1 / 2 / deg_ne_lem ArtinGaloisStruct462 t) (by positivity)
  obtain ⟨K, _, hK⟩ := σ.field (insert t G')
  obtain ⟨n, ⟨T, -, h1, h2⟩, h3⟩ := ((h K (fun g hg => hK g (Finset.mem_insert_of_mem hg)) ∅).and
    ((σ.log_height_tendsto_eq_lem ht K (hK t (Finset.mem_insert_self _ _))).eventually_gt_atTop 0)).exists
  have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by simpa using h2 w hw
  rw [hT, mass_2, Finset.sum_empty] at h1
  have h4 : (C.card : ℝ) - 2 ≤ (S.card + 1 / 2) / deg_ne_lem ArtinGaloisStruct462 t := by
    rw [add_div]
    linarith [nonpos_of_mul_nonpos_left h1 h3]
  rw [le_div_iff₀ hδ] at h4
  have h5 : ((-1 : ℤ) : ℝ) < ((S.card - ((C.card : ℤ) - 2) * deg_ne_lem ArtinGaloisStruct462 t : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [h_norm_hyp_100]
  exact Int.add_one_le_of_lt (Int.cast_lt.1 h5)

end PolynomialRingsNs

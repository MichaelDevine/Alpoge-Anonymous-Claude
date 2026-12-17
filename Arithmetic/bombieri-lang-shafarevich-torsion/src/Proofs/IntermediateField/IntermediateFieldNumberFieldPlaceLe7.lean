import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero5
import Proofs.NumberField.NumberFieldPlaceMvpoly20

namespace AuxNs
open MvPolynomial NumberField Height Filter
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra aux_sym_7787 Φ] [AuxNs699 aux_sym_7787 Φ]

theorem AuxNs274.transfer (hL : numberFieldPlaceFinsetDef_8) (σ : AuxNs274 U Φ) {t : Φ} (ht : Transcendental aux_sym_7787 t) (C : Finset aux_sym_7787)
    (S S₀ : Finset (aux_sym_9762 aux_sym_7787 Φ)) (hS : ∀ v : aux_sym_9762 aux_sym_7787 Φ, ∀ c ∈ C, v.aux_sym_10637 (t - algebraMap aux_sym_7787 Φ c) 1 → v ∈ S ∨ v ∈ S₀)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : aux_sym_9762 aux_sym_7787 Φ, v.aux_sym_10637 t 0 → v.aux_sym_10637 g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Finset Φ, ∀ (K : Subfield aux_sym_7787) [NumberField K], (∀ g ∈ G', g ∈ σ.aux_sym_289 K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((C.card : ℝ) - 2 - S₀.card / aux_sym_377 aux_sym_7787 t - ε) * logHeight₁ (σ.aux_sym_2072 K n t) ≤ aux_sym_127 T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.aux_sym_10637 g M → w (σ.aux_sym_2072 K n g) ≤ (aux_sym_2804 w)⁻¹ ^ M := by
  classical
  have aux_sym_8036 : ∀ c, t - algebraMap aux_sym_7787 Φ c ≠ 0 := fun c => sub_ne_zero.2 (aux_iff_lem_63.1 ht c)
  have hfin : ∀ (v : aux_sym_9762 aux_sym_7787 Φ) c, v.aux_sym_10637 (t - algebraMap aux_sym_7787 Φ c) 1 → v.aux_sym_10637 t 0 := fun v c h => by
    simpa using (h.mono zero_le_one).add (v.aux_sym_1816 c)
  obtain ⟨c₀, haux⟩ := aux_sym_1065.aux_lem_1238 (σ := σ) ht
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (c₀ / (ε / 3)))
  have aux_sym_7333 : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM1 : c₀ ≤ M * (ε / 3) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hM.le)
  obtain ⟨A, G₁, h_step_37854, h_step_32240, hA⟩ := haux (S₀.filter fun v => v.aux_sym_10637 t 0) M fun v aux_sym_6589 => (Finset.mem_filter.1 aux_sym_6589).2
  obtain ⟨G₂, hG₂⟩ := aux_sym_1065.aux_lem_31266 fun c : C => (aux_sym_1065.le_of_finset_lem_12 (σ := σ) ht (aux_sym_8036 c) ((S ∪ S₀).filter fun v => v.aux_sym_10637 t 0)
    (fun v aux_sym_6589 => Finset.mem_filter.2 ⟨Finset.mem_union.2 (hS v c c.2 aux_sym_6589), hfin v c aux_sym_6589⟩)
    (fun v aux_sym_6589 => (Finset.mem_filter.1 aux_sym_6589).2) (insert A G) (Finset.forall_mem_insert _ _ _ |>.2 ⟨h_step_37854, hG⟩)).aux_decl_400
    (aux_sym_1065.aeval_lem_39 ![t, algebraMap aux_sym_7787 Φ c, t - algebraMap aux_sym_7787 Φ c] (X 2) (X 0 - X 1) (by simp))
  refine ⟨insert t (C.image (algebraMap aux_sym_7787 Φ)) ∪ (G₁ ∪ G₂), fun K _ hK T₀ => ?_⟩
  have h_step_12115 := hK t (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hKC : ∀ c ∈ C, c ∈ K := fun c hc => σ.alg_hom_iff_of_subfield_lem.1
    (hK _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))))
  obtain ⟨c₁, h1⟩ := hA K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_left _ hg))
  obtain ⟨T₁, h2⟩ := hG₂ K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_right _ hg))
  obtain ⟨c₂, h3⟩ := hL K (C.image (aux_decl_44 K)) (ε / 3) (by positivity)
  choose T₂ hT₂ using fun c : aux_sym_7787 => aux_sym_1065.place_finset_le_of_number_field_lem (aux_decl_44 K c)
  rw [Finset.card_image_of_injOn fun c hc c' hc' e => by rw [← eq_of_subfield_lem_4 (hKC c hc), ← eq_of_subfield_lem_4 (hKC c' hc'), e]] at h3
  have h_step_5714 := σ.tendsto_filter_of_number_field_lem ht K h_step_12115
  filter_upwards [h1, h2, eventually_all.2 fun c : C => aux_sym_1065.aux_lem_24585 σ K c,
    eventually_all.2 fun c : C => h_step_5714.eventually_gt_atTop (logHeight₁ (aux_decl_44 K c)),
    h_step_5714.eventually_ge_atTop ((c₂ + aux_sym_127 (T₀ ∪ (T₁ ∪ C.biUnion T₂)) + c₁ / M) / (ε / 3))] with n e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595
  obtain ⟨T, hT, hT'⟩ := h3 (σ.aux_sym_2072 K n t) fun h => by
    obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
    exact (aux_sym_755 ⟨c, hc⟩).ne (congrArg _ e)
  obtain ⟨T', hmem⟩ : ∃ T' : Finset (FinitePlace K), ∀ w, w ∈ T' ↔ w ∈ T ∧ w ∉ T₀ ∧
      ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.aux_sym_10637 g M → w (σ.aux_sym_2072 K n g) ≤ (aux_sym_2804 w)⁻¹ ^ M := ⟨T.filter _, fun w => Finset.mem_filter⟩
  refine ⟨T', Finset.disjoint_left.2 fun w hw => ((hmem w).1 hw).2.1, ?_, fun w hw => ((hmem w).1 hw).2.2⟩
  have k := sum_le_of_place_finset_lem_11 Finset.univ T ![fun w => w ∈ T', fun w => w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂),
      fun w => w (σ.aux_sym_2072 K n A) ≤ (aux_sym_2804 w)⁻¹ ^ M]
    ![aux_sym_127 T', aux_sym_127 (T₀ ∪ (T₁ ∪ C.biUnion T₂)), logHeight₁ (σ.aux_sym_2072 K n A) / M] (fun w hw => by
      by_cases hb : w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂)
      · exact ⟨1, Finset.mem_univ _, hb⟩
      simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hb
      obtain ⟨_, ha, hlt⟩ := hT' w hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      have hint : w (σ.aux_sym_2072 K n t) ≤ 1 := by
        have := w.add_le (σ.aux_sym_2072 K n t - aux_decl_44 K c) (aux_decl_44 K c)
        rw [sub_add_cancel] at this
        exact this.trans (max_le hlt.le (hT₂ c w (hb.2.2 c hc)))
      obtain ⟨aux_sym_5336, aux_sym_5555⟩ := e2 w hb.2.1 hint ⟨c, hc⟩
      have aux_sym_3657 : σ.aux_sym_2072 K n (t - algebraMap aux_sym_7787 Φ c) = σ.aux_sym_2072 K n t - σ.aux_sym_2072 K n (algebraMap aux_sym_7787 Φ c) := by simpa using aux_sym_5555
      obtain ⟨v, aux_sym_6589, h_step_6200⟩ := aux_sym_5336 (by rwa [aux_sym_3657, aux_sym_7858 ⟨c, hc⟩])
      obtain ⟨hv1, aux_sym_3543⟩ := Finset.mem_filter.1 aux_sym_6589
      rcases Finset.mem_union.1 hv1 with h | h
      · exact ⟨0, Finset.mem_univ _, (hmem w).2 ⟨hw, hb.1, v, h, fun g hg => h_step_6200 g (Finset.mem_insert_of_mem hg)⟩⟩
      · exact ⟨2, Finset.mem_univ _, h_step_6200 A (Finset.mem_insert_self _ _) M (h_step_32240 v (Finset.mem_filter.2 ⟨h, aux_sym_3543⟩))⟩)
    fun i _ T'' _ hp => by
      fin_cases i
      exacts [aux_sym_6856 hp, aux_sym_6856 hp, (le_div_iff₀' aux_sym_7333).2 (le_of_place_finset_lem e1.1 M T'' hp)]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at k
  have hh := zero_le_logHeight₁ (σ.aux_sym_2072 K n t)
  have aux_sym_9236 : ((S₀.filter fun v => v.aux_sym_10637 t 0).card : ℝ) / aux_sym_377 aux_sym_7787 t ≤ S₀.card / aux_sym_377 aux_sym_7787 t :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
  have aux_sym_4183 : logHeight₁ (σ.aux_sym_2072 K n A) / M ≤ (S₀.card / aux_sym_377 aux_sym_7787 t + ε / 3) * logHeight₁ (σ.aux_sym_2072 K n t) + c₁ / M := by
    rw [div_le_iff₀' aux_sym_7333, mul_add, mul_div_cancel₀ _ aux_sym_7333.ne', ← mul_assoc, mul_add]
    exact e1.2.trans (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left aux_sym_9236 aux_sym_7333.le) hM1) hh) le_rfl)
  rw [div_le_iff₀ (by positivity)] at aux_sym_6595
  linarith

theorem AuxNs274.aux_sym_870 (hL : numberFieldPlaceFinsetDef_8) (σ : AuxNs274 U Φ) {t : Φ} (ht : Transcendental aux_sym_7787 t)
    (S : Finset (aux_sym_9762 aux_sym_7787 Φ)) (hS : ∀ v ∈ S, v.aux_sym_10637 t 0)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : aux_sym_9762 aux_sym_7787 Φ, v.aux_sym_10637 t 0 → v.aux_sym_10637 g 0) :
    ∃ G' : Finset Φ, ∀ (K : Subfield aux_sym_7787) [NumberField K], (∀ g ∈ G', g ∈ σ.aux_sym_289 K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((S.card : ℝ) / aux_sym_377 aux_sym_7787 t - 3) * logHeight₁ (σ.aux_sym_2072 K n t) ≤ aux_sym_127 T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.aux_sym_10637 g M → w (σ.aux_sym_2072 K n g) ≤ (aux_sym_2804 w)⁻¹ ^ M := by
  classical
  choose! r hr using fun v (aux_sym_6589 : v ∈ S) => v.aux_lem_9818 (hS v aux_sym_6589)
  have aux_sym_8036 : ∀ c, t - algebraMap aux_sym_7787 Φ c ≠ 0 := fun c => sub_ne_zero.2 (aux_iff_lem_63.1 ht c)
  have aux_sym_5944 : ∀ c, ∃ Z : Finset (aux_sym_9762 aux_sym_7787 Φ), Z.card ≤ aux_sym_377 aux_sym_7787 t ∧ ∀ v, v.aux_sym_10637 (t - algebraMap aux_sym_7787 Φ c) 1 → v ∈ Z :=
    fun c => by
    have hfin : {v : aux_sym_9762 aux_sym_7787 Φ | 1 ≤ v.aux_sym_61 (t - algebraMap aux_sym_7787 Φ c)}.Finite :=
      (aux_ne_zero_lem_172 (k := aux_sym_7787) _).subset fun v (aux_sym_6589 : 1 ≤ _) => ne_of_gt (zero_lt_one.trans_le aux_sym_6589)
    refine ⟨hfin.toFinset, ?_, fun v aux_sym_6589 => hfin.mem_toFinset.2 ((v.aux_iff_lem_29 (aux_sym_8036 c)).1 aux_sym_6589)⟩
    have h1 := sum_eq_lem_78 (k := aux_sym_7787) (t - algebraMap aux_sym_7787 Φ c)
    have h2 : IntermediateField.adjoin aux_sym_7787 {t - algebraMap aux_sym_7787 Φ c} = IntermediateField.adjoin aux_sym_7787 {t} :=
      le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
        (IntermediateField.adjoin_simple_le_iff.2 (by
          simpa using add_mem (IntermediateField.mem_adjoin_simple_self aux_sym_7787 (t - algebraMap aux_sym_7787 Φ c))
            (IntermediateField.algebraMap_mem _ c)))
    have h3 : aux_sym_377 aux_sym_7787 (t - algebraMap aux_sym_7787 Φ c) = aux_sym_377 aux_sym_7787 t :=
      congrArg (fun E : IntermediateField aux_sym_7787 Φ => Module.finrank E Φ) h2
    rw [h3, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun v aux_sym_6589 => hfin.mem_toFinset.2 (by
      have : max (v.aux_sym_61 (t - algebraMap aux_sym_7787 Φ c)) 0 ≠ 0 := aux_sym_6589
      change 1 ≤ v.aux_sym_61 (t - algebraMap aux_sym_7787 Φ c)
      omega)] at h1
    have h4 := Finset.card_nsmul_le_sum hfin.toFinset (fun v => max (v.aux_sym_61 (t - algebraMap aux_sym_7787 Φ c)) 0) 1
      fun v aux_sym_6589 => le_max_of_le_left (hfin.mem_toFinset.1 aux_sym_6589)
    rw [h1, nsmul_one] at h4
    exact_mod_cast h4
  choose Z aux_sym_1266 hZ2 using aux_sym_5944
  have hsub : S ⊆ (S.image r).biUnion Z := fun v aux_sym_6589 =>
    Finset.mem_biUnion.2 ⟨r v, Finset.mem_image_of_mem _ aux_sym_6589, hZ2 _ v (hr v aux_sym_6589)⟩
  have hcard := (Finset.card_sdiff_add_card_eq_card hsub).trans_le
    (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => aux_sym_1266 c)
  obtain ⟨G', h⟩ := σ.transfer hL ht (S.image r) S ((S.image r).biUnion Z \ S) (fun v c hc aux_sym_6589 =>
    (em (v ∈ S)).imp_right fun h => Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨c, hc, hZ2 c v aux_sym_6589⟩, h⟩) G hG one_pos
  refine ⟨G', fun K _ hK T₀ => (h K hK T₀).mono fun n => Exists.imp fun T hT => ⟨hT.1,
    le_trans (mul_le_mul_of_nonneg_right ?_ (zero_le_logHeight₁ _)) hT.2.1, hT.2.2⟩⟩
  have hδ : (0 : ℝ) < aux_sym_377 aux_sym_7787 t := by exact_mod_cast aux_lem_386 ht
  have : ((((S.image r).biUnion Z \ S).card : ℝ) + S.card) / aux_sym_377 aux_sym_7787 t ≤ (S.image r).card :=
    (div_le_iff₀ hδ).2 (by exact_mod_cast hcard)
  rw [add_div] at this
  linarith

theorem AuxNs274.aux_le_lem_8849 (hL : numberFieldPlaceFinsetDef_8) (σ : AuxNs274 U Φ) : 0 ≤ aux_sym_4076 aux_sym_7787 Φ := by
  classical
  obtain ⟨t, C, S, ht, hS, h_step_34581⟩ := alg_hom_finset_eq_lem_4 (k := aux_sym_7787) (Φ := Φ)
  have hδ : (0 : ℝ) < aux_sym_377 aux_sym_7787 t := by exact_mod_cast aux_lem_386 ht
  obtain ⟨G', h⟩ := σ.transfer hL ht C ∅ S (fun v c hc aux_sym_6589 => .inr (hS v c hc aux_sym_6589)) ∅ (by simp)
    (ε := 1 / 2 / aux_sym_377 aux_sym_7787 t) (by positivity)
  obtain ⟨K, _, hK⟩ := σ.field (insert t G')
  obtain ⟨n, ⟨T, -, h1, h2⟩, h3⟩ := ((h K (fun g hg => hK g (Finset.mem_insert_of_mem hg)) ∅).and
    ((σ.tendsto_filter_of_number_field_lem ht K (hK t (Finset.mem_insert_self _ _))).eventually_gt_atTop 0)).exists
  have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by simpa using h2 w hw
  rw [hT, aux_sym_127, Finset.sum_empty] at h1
  have h4 : (C.card : ℝ) - 2 ≤ (S.card + 1 / 2) / aux_sym_377 aux_sym_7787 t := by
    rw [add_div]
    linarith [nonpos_of_mul_nonpos_left h1 h3]
  rw [le_div_iff₀ hδ] at h4
  have h5 : ((-1 : ℤ) : ℝ) < ((S.card - ((C.card : ℤ) - 2) * aux_sym_377 aux_sym_7787 t : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [h_step_34581]
  exact Int.add_one_le_of_lt (Int.cast_lt.1 h5)

end AuxNs

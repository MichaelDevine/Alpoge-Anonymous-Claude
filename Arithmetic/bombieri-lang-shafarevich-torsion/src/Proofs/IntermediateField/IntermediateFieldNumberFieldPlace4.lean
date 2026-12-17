import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.NumberField.NumberFieldPlaceIdealNe
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem3
import Proofs.Submodule.SubmoduleIdealAlgHomEq2
import Proofs.NumberField.NumberFieldPlaceFinrankEq6
import Proofs.NumberField.NumberFieldPlaceValuation6

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module aux_sym_5167.AuxNs5216.AuxNs5170

namespace aux_sym_5167.AuxNs5216.AuxNs1885

def finsetDef_82 {k K : Type} {p M c s : ℕ} : AuxNs306 k K p M c s → Finset k
  | .const a => {a}
  | _ => ∅

theorem aux_le_lem_5280 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : a ∈ O) : a ∈ z.A ∧ w (z.val a) ≤ 1 := by
  rcases hd with h | ⟨h, h0⟩
  · exact ⟨h, (hO a h).1.1 ha⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · have h_step_51736 : z.val 0 = 0 := by rw [aux_sym_6400 z (zero_mem _)]; exact map_zero z.φ
    exact ⟨zero_mem _, by rw [h_step_51736, map_zero]; exact zero_le_one⟩
  exfalso
  have h1 : O.valuation a⁻¹ < 1 := (hO _ h).2.2 (by rw [h0, map_zero]; exact one_pos)
  have h2 : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have h3 : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have h4 : O.valuation a * O.valuation a⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le h2) h1
  exact absurd h3 h4.ne

theorem aux_lt_lem_828 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : O.valuation a < 1) : a ∈ z.A ∧ w (z.val a) < 1 := by
  have h := (aux_le_lem_5280 z O w hO hd ((O.valuation_le_one_iff a).1 ha.le)).1
  exact ⟨h, (hO a h).2.1 ha⟩

theorem prod_le_of_finset_lem_6 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (S : Finset ι) (g : ι → F) :
    1 ≤ ∏ a ∈ S, max 1 (w (g a)) :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun _ _ => le_max_left _ _

theorem prod_le_of_finset_lem_24 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) {S₁ S₂ : Finset ι} (g : ι → F)
    (h : S₁ ⊆ S₂) : ∏ a ∈ S₁, max 1 (w (g a)) ≤ ∏ a ∈ S₂, max 1 (w (g a)) := by
  classical
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (zero_le_one.trans (prod_le_of_finset_lem_6 w S₁ g)) (prod_le_of_finset_lem_6 w _ g)

end aux_sym_5167.AuxNs5216.AuxNs1885

namespace aux_sym_5167.AuxNs5216

open AuxNs1885

theorem aux_lem_27362 : auxDef_7117 := by
  intro compactness aux_sym_6571 aux_sym_1651 k K _ _ _ _ Y Δ p m τ f h_step_23817
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, halg, D, hD, h_step_30675⟩ := aux_sym_1651 k K Y Δ p m τ f h_step_23817
  set E : IntermediateField k K := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  have h_step_35614 := aux_lem_21353 Δ D (E : Set K) m f h_step_30675
  obtain ⟨s, hs⟩ := compactness K (AuxNs5881 Δ (p := p)) (finsetDef_232 Δ D E m f) (auxDef_9224 Δ D E) fun O =>
    let ⟨c, _, hA, hB⟩ := h_step_35614 O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, h_step_28910, h_step_22970, -⟩ := h_step_30675 ⊤ fun _ => trivial
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ auxDef_9224 Δ D E c, O.valuation b < 1) → AuxNs91 Δ D E c := by
    intro O c hB
    by_contra aux_sym_6589
    have := hB 1 (by simp [auxDef_9224, aux_sym_6589])
    simp at this
  set U : Finset (Fin p → K) :=
    insert u₀ ((s.filter (AuxNs91 Δ D E)).biUnion fun c => (aux_sym_288 Δ c).toFinset) with h_step_6651
  have hU : ∀ u ∈ U, aux_sym_343 D u ≠ 0 ∧ ∀ i, u i ∈ E := by
    intro u hu
    rw [h_step_6651, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact ⟨h_step_22970, h_step_28910⟩
    · exact aux_ne_zero_lem_325 Δ D E (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have h_step_43743 : ∀ c ∈ s, ∀ u, AuxNs91 Δ D E c → aux_sym_288 Δ c = some u → u ∈ U := fun c hc u aux_sym_6589 hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, aux_sym_6589⟩, Option.mem_toFinset.2 hu⟩)
  set e := U.equivFin
  set aux_sym_10153 : Fin U.card → Fin p → K := fun β => (e.symm β).1 with h_step_30820
  have h_step_22072 : ∀ β, aux_sym_343 D (aux_sym_10153 β) ≠ 0 := fun β => (hU _ (e.symm β).2).1
  have h_step_46114 : ∀ β i, aux_sym_10153 β i ∈ E := fun β => (hU _ (e.symm β).2).2
  have h_step_20027 : ∀ β i, aux_sym_10153 β i ≠ 0 := by
    intro β i h0
    apply h_step_22072 β
    refine Matrix.det_eq_zero_of_column_eq_zero i fun a => ?_
    simp [h0]
  have h_step_52469 : ∀ β, aux_sym_343 D (aux_sym_10153 β) ∈ E := fun β => intermediate_field_mem_of_derivation_lem_2 τ f D hD halg (aux_sym_10153 β) (h_step_46114 β)
  have hdom : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      ∃ β, f i / aux_sym_343 D (aux_sym_10153 β) ^ m ∈ O := by
    intro i O hk
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have aux_sym_6589 := hvalid O c hB
    have hsome := of_alg_hom_lem_12 Δ D (E : Set K) hk aux_sym_6589 hB
    have hu : aux_sym_288 Δ c = some ((aux_sym_288 Δ c).get hsome) := (Option.some_get hsome).symm
    refine ⟨e ⟨_, h_step_43743 c hc _ aux_sym_6589 hu⟩, ?_⟩
    simp only [h_step_30820, Equiv.symm_apply_apply]
    exact aux_mem_lem_2310 Δ D (E : Set K) m f aux_sym_6589 hu hA hB i
  choose Sc aux_sym_2850 aux_sym_4538 h_step_22929 h_step_34784 using fun i => alg_hom_finset_le_lem_13 (k := k) (fun β => aux_sym_343 D (aux_sym_10153 β) ^ m) (f i)
    (fun β => pow_ne_zero _ (h_step_22072 β)) (hdom i)
  set aux_sym_3465 : Finset k := (s.filter (AuxNs91 Δ D E)).biUnion finsetDef_82
  have hconst : ∀ a ∈ aux_sym_3465, ∃ c ∈ s, AuxNs91 Δ D E c ∧ c = .const a := by
    intro a ha
    obtain ⟨c, hc, ha⟩ := Finset.mem_biUnion.1 ha
    cases c with
    | const b =>
      simp only [finsetDef_82, Finset.mem_singleton] at ha
      subst ha
      exact ⟨_, (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2, rfl⟩
    | _ => simp [finsetDef_82] at ha
  have h_step_631 : ∀ a ∈ aux_sym_3465, a ≠ 0 := by
    intro a ha
    obtain ⟨c, -, aux_sym_6589, rfl⟩ := hconst a ha
    exact aux_sym_6589
  set S : Finset k := aux_sym_3465 ∪ aux_sym_3465.image (·⁻¹) ∪ Finset.univ.biUnion Sc
  have h_step_17078 : ∀ i, Sc i ⊆ S := fun i a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)
  have h_step_13127 : ∀ a ∈ aux_sym_3465, a ∈ S := fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have h_step_18985 : ∀ a ∈ aux_sym_3465, a⁻¹ ∈ S := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  set G₀ : Finset K := Finset.univ.image f ∪ Finset.univ.image (fun i => (f i)⁻¹) ∪
    Finset.univ.biUnion (fun β => {aux_sym_343 D (aux_sym_10153 β), (aux_sym_343 D (aux_sym_10153 β))⁻¹} ∪ Finset.univ.image (aux_sym_10153 β) ∪
      Finset.univ.image (fun i => (aux_sym_10153 β i)⁻¹)) ∪ S.image (algebraMap k K) with h_step_8344
  set G : Finset K := s.biUnion fun c => finsetDef_232 Δ D E m f c ∪ auxDef_9224 Δ D E c
  set aux_sym_5046 : ℕ := ∏ i, aux_sym_2850 i
  have h_step_46420 : (1 : ℝ) ≤ aux_sym_5046 := by
    have : 1 ≤ aux_sym_5046 := Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i _ => h_step_22929 i
    exact_mod_cast this
  have h_step_10288 : ∀ i, (aux_sym_2850 i : ℝ) ≤ aux_sym_5046 := by
    intro i
    have : aux_sym_2850 i ∣ aux_sym_5046 := Finset.dvd_prod_of_mem aux_sym_2850 (Finset.mem_univ i)
    exact_mod_cast Nat.le_of_dvd (by have := h_step_46420; exact_mod_cast (zero_lt_one.trans_le this)) this
  set aux_sym_9612 : ℕ := ∑ i, aux_sym_4538 i
  have h_step_21420 : ∀ i, aux_sym_4538 i ≤ aux_sym_9612 := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h_step_14704 : 0 ≤ Real.log aux_sym_5046 := Real.log_nonneg h_step_46420
  refine ⟨D, U.card, aux_sym_10153, G, G₀, S, Real.log aux_sym_5046 + aux_sym_9612 + m, hD, fun β => ⟨h_step_22072 β, fun i => ?_⟩, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩))
  · intro a ha
    simp only [h_step_8344, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩⟩) | ⟨a, -, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    · exact inv_mem (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
    · exact h_step_52469 β
    · exact inv_mem (h_step_52469 β)
    · exact h_step_46114 β i
    · exact inv_mem (h_step_46114 β i)
    · exact IntermediateField.algebraMap_mem _ a
  intro F _ _ z T h_step_31253 hG₀ h_step_52168
  have aux_sym_2417 : ∀ i, f i ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (f i)⁻¹) (Finset.mem_univ i)))))
  have aux_sym_1920 : ∀ β, ∀ a ∈ ({aux_sym_343 D (aux_sym_10153 β), (aux_sym_343 D (aux_sym_10153 β))⁻¹} ∪ Finset.univ.image (aux_sym_10153 β) ∪
      Finset.univ.image (fun i => (aux_sym_10153 β i)⁻¹) : Finset K), a ∈ z.A := fun β a ha =>
    hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩)))
  have h_step_20234 : ∀ β, aux_sym_343 D (aux_sym_10153 β) ∈ z.A := fun β => aux_sym_1920 β _ (by simp)
  have h_step_42823 : ∀ β, (aux_sym_343 D (aux_sym_10153 β))⁻¹ ∈ z.A := fun β => aux_sym_1920 β _ (by simp)
  have mu : ∀ β i, aux_sym_10153 β i ∈ z.A := fun β i => aux_sym_1920 β _ (by simp)
  have mu' : ∀ β i, (aux_sym_10153 β i)⁻¹ ∈ z.A := fun β i => aux_sym_1920 β _ (by simp)
  have aux_sym_6263 : ∀ a ∈ S, algebraMap k K a ∈ z.A := fun a ha =>
    hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have mG : ∀ c ∈ s, ∀ a ∈ finsetDef_232 Δ D E m f c ∪ auxDef_9224 Δ D E c, a ∈ G := fun c hc a ha =>
    Finset.mem_biUnion.2 ⟨c, hc, ha⟩
  have aux_sym_706 : f 0 ≠ 0 := by
    intro h0
    apply h_step_23817.2.1.1
    simp [aux_decl_196, h0]
  set J : Fin U.card → F := fun β => z.val (aux_sym_343 D (aux_sym_10153 β)) with h_step_5234
  set aux_sym_5124 : Fin U.card → Fin p → F := fun β i => z.val (aux_sym_10153 β i) with h_step_38628
  have h_step_9750 : ∀ β, J β ≠ 0 := fun β => aux_lem_253 z (h_step_20234 β) (h_step_42823 β) (h_step_22072 β)
  have hUne : ∀ β i, aux_sym_5124 β i ≠ 0 := fun β i => aux_lem_253 z (mu β i) (mu' β i) (h_step_20027 β i)
  have h_step_6982 : z.val (f 0) ≠ 0 := aux_lem_253 z (aux_sym_2417 0) (mf' 0) aux_sym_706
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose h_step_25037 hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose aux_sym_3723 h_step_25709 using fun w : FinitePlace F => aux_sym_6571 K F z w.1 (hna w)
  choose aux_sym_4323 h_step_41142 h_step_39444 h_step_22268 using fun w => hs (aux_sym_3723 w)
  have h_step_10877 : ∀ w, AuxNs91 Δ D E (aux_sym_4323 w) := fun w => hvalid _ _ (h_step_22268 w)
  set good : FinitePlace F → Prop :=
    fun w => (∀ c ∈ T, w c ≤ 1) ∧ ∀ a ∈ aux_sym_3465, w (z.val (algebraMap k K a)) = 1
  have hsome : ∀ w, good w → (aux_sym_288 Δ (aux_sym_4323 w)).isSome := by
    intro w hw
    by_contra hn
    obtain ⟨a, ha⟩ := aux_eq_lem_13592 Δ (Option.not_isSome_iff_eq_none.1 hn)
    have aux_sym_6589 := h_step_10877 w
    have hmem : a ∈ aux_sym_3465 := Finset.mem_biUnion.2 ⟨aux_sym_4323 w, Finset.mem_filter.2 ⟨h_step_41142 w, aux_sym_6589⟩, by
      rw [ha]; simp [finsetDef_82]⟩
    rw [ha] at aux_sym_6589
    have hB : algebraMap k K a ∈ auxDef_9224 Δ D E (aux_sym_4323 w) := by
      rw [ha]; simp [auxDef_9224, aux_sym_6589, finsetDef_55]
    have h1 := (h_step_25709 w _ (aux_sym_6263 a (h_step_13127 a hmem))).2.1 (h_step_22268 w _ hB)
    exact absurd (hw.2 a hmem) h1.ne
  set aux_sym_5289 : FinitePlace F → Fin U.card := fun w => if hg : good w then
    e ⟨(aux_sym_288 Δ (aux_sym_4323 w)).get (hsome w hg), h_step_43743 _ (h_step_41142 w) _ (h_step_10877 w) (Option.some_get _).symm⟩ else h_step_25037 w
    with h_step_45751
  set aux_sym_3548 : FinitePlace F → ℝ := fun w => Real.log (w (J (aux_sym_5289 w))) -
    if ∃ i, w (aux_sym_5124 (aux_sym_5289 w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_step_21745
  have h_step_16102 : aux_sym_3548.support.Finite := by
    convert place_ideal_ne_of_number_field_lem J aux_sym_5124 h_step_9750 hUne aux_sym_5289
  have h_step_52438 : ∀ w : FinitePlace F, ¬ good w → Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + ∑ c ∈ T, Real.posLog (w c) := by
    intro w hw
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have aux_sym_4786 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    by_cases hT : ∀ c ∈ T, w c ≤ 1
    · have : ∃ a ∈ aux_sym_3465, w (z.val (algebraMap k K a)) ≠ 1 := by
        by_contra h
        push Not at h
        exact hw ⟨hT, h⟩
      obtain ⟨a, ha, aux_sym_8036⟩ := this
      rcases aux_sym_8036.lt_or_gt with hlt | hgt
      · have hA := aux_sym_6263 a (h_step_13127 a ha)
        have hA' : (algebraMap k K a)⁻¹ ∈ z.A := by rw [← map_inv₀]; exact aux_sym_6263 _ (h_step_18985 a ha)
        have h_step_10306 : z.val (algebraMap k K a) ≠ 0 :=
          aux_lem_253 z hA hA' ((map_ne_zero (algebraMap k K)).2 (h_step_631 a ha))
        have h_step_33970 : 1 < w (z.val (algebraMap k K a⁻¹)) := by
          rw [map_inv₀, aux_sym_63 z hA hA', map_inv₀]
          exact one_lt_inv₀ (FinitePlace.pos_iff.2 h_step_10306) |>.2 hlt
        have h1 := ideal_log_le_lem_8 w h_step_33970
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (h_step_18985 a ha)
        linarith
      · have h1 := ideal_log_le_lem_8 w hgt
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (h_step_13127 a ha)
        linarith
    · push Not at hT
      obtain ⟨c, hc, hgt⟩ := hT
      have h1 := ideal_log_le_lem_8 w hgt
      have h2 := Finset.single_le_sum (f := fun c => Real.posLog (w c)) (fun _ _ => Real.posLog_nonneg) hc
      linarith
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * aux_sym_3548 w +
      (aux_sym_9612 + m) * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * ∑ c ∈ T, Real.posLog (w c) := by
    intro w
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have aux_sym_4786 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have h_step_7437 : (0 : ℝ) ≤ aux_sym_9612 + m := by positivity
    by_cases hg : good w
    · set u := (aux_sym_288 Δ (aux_sym_4323 w)).get (hsome w hg) with h_step_37092
      have hu : aux_sym_288 Δ (aux_sym_4323 w) = some u := (Option.some_get _).symm
      have h_step_32617 : aux_sym_10153 (aux_sym_5289 w) = u := by simp [h_step_45751, hg, h_step_30820, h_step_37092]
      have hA : ∀ a ∈ finsetDef_232 Δ D E m f (aux_sym_4323 w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        aux_le_lem_5280 z (aux_sym_3723 w) w.1 (h_step_25709 w) (h_step_31253 a (mG _ (h_step_41142 w) a (Finset.mem_union_left _ ha))) (h_step_39444 w a ha)
      have hB : ∀ b ∈ auxDef_9224 Δ D E (aux_sym_4323 w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        aux_lt_lem_828 z (aux_sym_3723 w) w.1 (h_step_25709 w) (h_step_31253 b (mG _ (h_step_41142 w) b (Finset.mem_union_right _ hb))) (h_step_22268 w b hb)
      have key := aux_lem_5742 Δ D (E : Set K) m f z w (aux_sym_4323 w) u (h_step_10877 w) hu hA hB aux_sym_2417 h_step_6982 (h_step_32617 ▸ h_step_20234 (aux_sym_5289 w))
        (h_step_32617 ▸ h_step_42823 (aux_sym_5289 w)) (fun i => h_step_32617 ▸ ⟨mu (aux_sym_5289 w) i, mu' (aux_sym_5289 w) i⟩) (h_step_52168 w hg.1)
      have hT : aux_sym_3548 w = Real.log (w (z.val (aux_sym_343 D u))) -
          if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [h_step_21745, h_step_5234, h_step_38628, h_step_32617]
      rw [hT]
      nlinarith
    · have h_step_32617 : aux_sym_5289 w = h_step_25037 w := by simp [h_step_45751, hg]
      set P := ∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))
      have hP1 : 1 ≤ P := prod_le_of_finset_lem_6 w.1 S _
      have h_step_35628 : 0 < w (J (h_step_25037 w)) := FinitePlace.pos_iff.2 (h_step_9750 _)
      have hb : ∀ i, 1 * w (z.val (f i)) ≤ P ^ aux_sym_9612 * w (J (h_step_25037 w)) ^ m := by
        intro i
        have h := (h_step_34784 i F z (aux_sym_2417 i) (mf' i) (fun β => pow_mem (h_step_20234 β) m) (fun a ha => aux_sym_6263 a (h_step_17078 i ha)) w.1).2
          (hna w)
        have hsup : (⨆ β, w.1 (z.val (aux_sym_343 D (aux_sym_10153 β) ^ m))) ≤ w (J (h_step_25037 w)) ^ m := by
          refine ciSup_le fun β => ?_
          rw [aux_lem_531 z (h_step_20234 β), map_pow]
          exact pow_le_pow_left₀ (apply_nonneg _ _) (hbmax w β) m
        have hPi : (∏ a ∈ Sc i, max 1 (w.1 (z.val (algebraMap k K a)))) ^ aux_sym_4538 i ≤ P ^ aux_sym_9612 :=
          (pow_le_pow_left₀ (zero_le_one.trans (prod_le_of_finset_lem_6 w.1 _ _)) (prod_le_of_finset_lem_24 w.1 _ (h_step_17078 i))
            _).trans (pow_le_pow_right₀ hP1 (h_step_21420 i))
        rw [one_mul]
        refine h.trans (mul_le_mul hPi hsup (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
      have key := log_i_sup_le_lem w.1 (fun i => z.val (f i)) h_step_6982 one_pos (by positivity) h_step_35628 m hb
      have h_step_660 : Real.log P = ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
        log_sum_eq_of_finset_lem_5 w.1 S fun a => z.val (algebraMap k K a)
      rw [Real.log_one, sub_zero, Real.log_pow, h_step_660] at key
      have hT : Real.log (w (J (h_step_25037 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ aux_sym_3548 w := by
        have h0 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
          (Real.log_pos (ideal_lt_lem w)).le
        simp only [h_step_21745, h_step_32617]
        split_ifs <;> linarith
      have hN := h_step_52438 w hg
      have e1 := mul_le_mul_of_nonneg_left hT hm0
      have e2 := mul_le_mul_of_nonneg_left hN hm0
      have aux_sym_4918 : Real.log (⨆ i, w (z.val (f i))) ≤
          aux_sym_9612 * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * Real.log (w (J (h_step_25037 w))) := key
      rw [mul_sub] at e1
      rw [mul_add] at e2
      have aux_sym_7858 := mul_nonneg hm0 hS0
      rw [add_mul]
      linarith
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ Real.log aux_sym_5046 +
      aux_sym_9612 * ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) + m * Real.log (v (J (aI v))) := by
    intro v
    set P := ∏ a ∈ S, max 1 (v.1 (z.val (algebraMap k K a)))
    have hP1 : 1 ≤ P := prod_le_of_finset_lem_6 v.1 S _
    have h_step_35628 : 0 < v (J (aI v)) := v.pos_iff.2 (h_step_9750 _)
    have hb : ∀ i, 1 * v.1 (z.val (f i)) ≤ (aux_sym_5046 * P ^ aux_sym_9612) * v (J (aI v)) ^ m := by
      intro i
      have h := (h_step_34784 i F z (aux_sym_2417 i) (mf' i) (fun β => pow_mem (h_step_20234 β) m) (fun a ha => aux_sym_6263 a (h_step_17078 i ha)) v.1).1
      have hsup : (⨆ β, v.1 (z.val (aux_sym_343 D (aux_sym_10153 β) ^ m))) ≤ v (J (aI v)) ^ m := by
        refine ciSup_le fun β => ?_
        rw [aux_lem_531 z (h_step_20234 β), map_pow]
        exact pow_le_pow_left₀ (apply_nonneg _ _) (haI v β) m
      have hPi : (∏ a ∈ Sc i, max 1 (v.1 (z.val (algebraMap k K a)))) ^ aux_sym_4538 i ≤ P ^ aux_sym_9612 :=
        (pow_le_pow_left₀ (zero_le_one.trans (prod_le_of_finset_lem_6 v.1 _ _)) (prod_le_of_finset_lem_24 v.1 _ (h_step_17078 i))
          _).trans (pow_le_pow_right₀ hP1 (h_step_21420 i))
      rw [one_mul]
      refine h.trans (mul_le_mul (mul_le_mul (h_step_10288 i) hPi (by positivity) (by positivity)) hsup
        (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
    have key := log_i_sup_le_lem v.1 (fun i => z.val (f i)) h_step_6982 one_pos (by positivity) h_step_35628 m hb
    have h_step_660 : Real.log P = ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) :=
      log_sum_eq_of_finset_lem_5 v.1 S fun a => z.val (algebraMap k K a)
    rw [Real.log_one, sub_zero, Real.log_mul (by positivity) (by positivity), Real.log_pow, h_step_660] at key
    exact key
  have h_step_26588 := place_finrank_le_of_number_field_lem_11 (fun i => z.val (f i)) h_step_6982 (fun v => Real.log (v (J (aI v)))) aux_sym_3548 h_step_16102 S
    (fun a => z.val (algebraMap k K a)) T (Real.log aux_sym_5046) aux_sym_9612 m h_step_14704 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hinf hfin
  refine ⟨aI, aux_sym_5289, h_step_26588.trans_eq ?_⟩
  simp only [aux_sym_5267, h_step_21745, h_step_5234, h_step_38628]

end aux_sym_5167.AuxNs5216

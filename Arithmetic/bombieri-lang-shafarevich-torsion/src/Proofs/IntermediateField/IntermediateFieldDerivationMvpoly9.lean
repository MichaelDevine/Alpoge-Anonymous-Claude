import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly38
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly53
import Proofs.Polynomial.PolyMatrixDet13

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.Z.IntermediateFieldDerivationNs15

open aux_sym_1422 (complexDef_349 complexDef_637 aux_sym_4014)

noncomputable section

abbrev aux_sym_971 (K0 : IntermediateField ℚ ℂ) : Algebra K0 (aux_sym_348 ℂ) :=
  (ringHomComplexFilterDef.comp (algebraMap K0 ℂ)).toAlgebra

theorem complex_eq_of_intermediate_field_lem_5 (K0 : IntermediateField ℚ ℂ) (s : Set (aux_sym_348 ℂ)) :
    intermediateFieldAlgHomComplexDef_4 K0 s = @aux_sym_2662.aux_sym_332 K0 (aux_sym_348 ℂ) _ _ (aux_sym_971 K0) s := rfl

theorem mvpoly_complex_of_intermediate_field_lem {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    @MvPolynomial.aeval K0 (aux_sym_348 ℂ) (Fin n) _ _ (aux_sym_971 K0) (complexFilterDef_2 x) F =
      ((fun m => MvPolynomial.aeval (x m) F : ℕ → ℂ) : aux_sym_348 ℂ) := by
  letI : Algebra K0 (aux_sym_348 ℂ) := aux_sym_971 K0
  induction F using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

theorem eventually_iff_lem_4 (f : ℕ → ℂ) : ((f : aux_sym_348 ℂ) = 0) ↔ ∀ᶠ m in hyp, f m = 0 :=
  Filter.Germ.coe_eq

theorem eq_of_intermediate_field_complex_lem (h_step_33262 : aux_sym_2662.S.mvpolyAevalDef_45) {n : ℕ} (K0 : IntermediateField ℚ ℂ)
    (x y : ℕ → Fin n → ℂ) (h : intermediateFieldMvpolyComplexDef_6 K0 x = intermediateFieldMvpolyComplexDef_6 K0 y) :
    intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x)) = intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 y)) := by
  rw [complex_eq_of_intermediate_field_lem_5, complex_eq_of_intermediate_field_lem_5]
  letI : Algebra K0 (aux_sym_348 ℂ) := aux_sym_971 K0
  have hxy : ∀ p : MvPolynomial (Fin n) K0,
      MvPolynomial.aeval (complexFilterDef_2 x) p = 0 ↔ MvPolynomial.aeval (complexFilterDef_2 y) p = 0 := by
    intro p
    rw [mvpoly_complex_of_intermediate_field_lem, mvpoly_complex_of_intermediate_field_lem, eventually_iff_lem_4, eventually_iff_lem_4]
    exact Set.ext_iff.1 h p
  have := h_step_33262 K0 (aux_sym_348 ℂ) (aux_sym_348 ℂ) (Fin n) (complexFilterDef_2 x) (complexFilterDef_2 y) hxy Set.univ
  rwa [Set.image_univ, Set.image_univ] at this

theorem aux_sym_904 {β : Type} [Finite β] (f : ℕ → β) : ∃ b, ∀ᶠ m in hyp, f m = b := by
  by_contra h
  have h' : ∀ b, ∀ᶠ m in hyp, f m ≠ b := fun b =>
    (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (fun hb => h ⟨b, hb⟩)
  obtain ⟨m, hm⟩ := (Filter.eventually_all.2 h').exists
  exact hm (f m) rfl

theorem of_complex_lem_677 {F : Type} [Field F] [Algebra F ℂ] [Countable F] (S : Set ℂ)
    (hS : S.Countable) : Countable (IntermediateField.adjoin F S) := by
  have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap F ℂ) ∪ S)
  have h2 : Cardinal.mk ↥(Set.range (algebraMap F ℂ) ∪ S) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 ((Set.countable_range _).union hS).to_subtype
  have h3 := Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  exact h3

theorem le_of_alg_hom_lem_62 {C C' F : Type} [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F]
    [Algebra C F] [IsScalarTower C C' F] (A B : Set F)
    (hB : AlgebraicIndependent C ((↑) : B → F)) (hBA : B ⊆ A)
    (h_step_46061 : B ⊆ Set.range (algebraMap C' F)) :
    aux_sym_2662.aux_sym_332 C' A + B.encard ≤ aux_sym_2662.aux_sym_332 C A := by
  obtain ⟨J, aux_sym_5952⟩ := (AlgebraicIndependent.matroid C' F).exists_isBasis' A
  have hJi : AlgebraicIndependent C' ((↑) : J → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp aux_sym_5952.indep
  have hU := hB.sumElim_of_tower (by rw [Subtype.range_coe]; exact h_step_46061) hJi
  have hrange : Set.range (Sum.elim ((↑) : J → F) ((↑) : B → F)) = J ∪ B := by
    rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  have hdisj : Disjoint J B := by
    rw [Set.disjoint_left]
    intro z hzJ h_step_31160
    exact Sum.inl_ne_inr (hU.injective (show Sum.elim ((↑) : J → F) ((↑) : B → F)
      (Sum.inl ⟨z, hzJ⟩) = Sum.elim ((↑) : J → F) ((↑) : B → F) (Sum.inr ⟨z, h_step_31160⟩) from rfl))
  have hind : (AlgebraicIndependent.matroid C F).Indep (J ∪ B) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hU.to_subtype_range' hrange
  have h1 := hind.encard_le_eRk_of_subset (Set.union_subset aux_sym_5952.subset hBA)
  rw [Set.encard_union_eq hdisj, aux_sym_5952.encard_eq_eRk] at h1
  exact h1

theorem aux_lem_11446 {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F)
    (h : aux_sym_2662.aux_sym_332 C A = 0) (a : F) (ha : a ∈ A) : IsAlgebraic C a := by
  by_contra hna
  have hind : (AlgebraicIndependent.matroid C F).Indep {a} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact algebraicIndependent_unique_type_iff.mpr hna
  have h1 := hind.encard_le_eRk_of_subset (Set.singleton_subset_iff.2 ha)
  rw [Set.encard_singleton] at h1
  have h2 : (1 : ℕ∞) ≤ 0 := h1.trans h.le
  exact absurd h2 (by norm_num)

theorem le_of_intermediate_field_alg_hom_lem_3 (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    aux_sym_2662.aux_sym_332 K0 (σ '' s) ≤ aux_sym_2662.aux_sym_332 K0 s := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  obtain ⟨J, aux_sym_5952⟩ := (AlgebraicIndependent.matroid K0 ℂ).exists_isBasis' (σ '' s)
  have h_step_55648 : σ '' (s ∩ σ ⁻¹' J) = J := by
    ext z
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, hy, rfl⟩ := aux_sym_5952.subset hz
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
  have hJi : AlgebraicIndependent K0 ((↑) : J → ℂ) :=
    AlgebraicIndependent.matroid_indep_iff.mp aux_sym_5952.indep
  rw [← h_step_55648] at hJi
  have h1 : AlgebraicIndependent K0 (fun y : ↥(s ∩ σ ⁻¹' J) => σ (y : ℂ)) :=
    (algebraicIndependent_image hinj.injOn).2 hJi
  have h2 : AlgebraicIndependent K0 ((↑) : ↥(s ∩ σ ⁻¹' J) → ℂ) :=
    AlgebraicIndependent.of_comp σ h1
  have h3 : (AlgebraicIndependent.matroid K0 ℂ).Indep (s ∩ σ ⁻¹' J) :=
    AlgebraicIndependent.matroid_indep_iff.mpr h2
  show (AlgebraicIndependent.matroid K0 ℂ).eRk (σ '' s) ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk s
  rw [← aux_sym_5952.encard_eq_eRk, ← h_step_55648, hinj.encard_image]
  exact h3.encard_le_eRk_of_subset Set.inter_subset_left

theorem of_intermediate_field_complex_lem_13 {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    AlgebraicIndependent K0 (fun i : I => y i) := by
  have h := hb.indep
  rw [Matroid.comap_indep_iff] at h
  exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)

theorem eq_of_intermediate_field_complex_lem_2 {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    aux_sym_2662.aux_sym_332 K0 (Set.range y) = I.encard := by
  rw [hb.encard_eq_eRk, Matroid.eRk_comap, Set.image_univ]
  rfl

theorem aux_lem_16621 (aux_sym_5705 : auxDef_8974) (h_step_34891 : auxDef_8928) (K0 : IntermediateField ℚ ℂ) [Countable K0]
    {n : ℕ} (y : Fin n → ℂ) (I : Set (Fin n)) (hI : AlgebraicIndependent K0 (fun i : I => y i))
    (t : I → ℂ) (ht : AlgebraicIndependent K0 t) :
    ∃ σ : ℂ →ₐ[K0] ℂ, ∀ i : I, σ (y i) = t i := by
  let L : IntermediateField K0 ℂ := IntermediateField.adjoin K0 (y '' I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let b : Fin (Nat.card I) → L := fun j =>
    ⟨y (e.symm j), IntermediateField.subset_adjoin K0 _ ⟨_, (e.symm j).2, rfl⟩⟩
  have hb : AlgebraicIndependent K0 b :=
    AlgebraicIndependent.of_comp L.val (hI.comp e.symm e.symm.injective)
  have hrange : L.val '' Set.range b = y '' I := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨e.symm j, (e.symm j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨b (e ⟨i, hi⟩), ⟨_, rfl⟩, ?_⟩
      show y ((e.symm (e ⟨i, hi⟩)) : Fin n) = y i
      rw [Equiv.symm_apply_apply]
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K0 (Set.range b)) L := by
    constructor
    intro a
    have ha : (a : ℂ) ∈ (IntermediateField.adjoin K0 (Set.range b)).map L.val := by
      rw [IntermediateField.adjoin_map, hrange]
      exact a.2
    obtain ⟨c, hc, hca⟩ := ha
    have h_step_26302 : c = a := Subtype.ext hca
    rw [← h_step_26302]
    exact isAlgebraic_algebraMap (⟨c, hc⟩ : IntermediateField.adjoin K0 (Set.range b))
  have hL : Countable L := by
    have h := of_complex_lem_677 (F := K0) (y '' I) ((Set.toFinite _).image y).countable
    exact h
  obtain ⟨ι, hι⟩ := aux_sym_5705 K0 L (Nat.card I) b hb halg (t ∘ e.symm) (ht.comp e.symm e.symm.injective)
  obtain ⟨σ, -, hσ, -⟩ := h_step_34891 K0 L hL ι
  let σ' : ℂ →ₐ[K0] ℂ :=
    { σ with
      commutes' := fun c => by
        have h1 := hσ (algebraMap K0 L c)
        rw [ι.commutes] at h1
        exact h1 }
  refine ⟨σ', fun i => ?_⟩
  have h2 := hσ (b (e i))
  rw [hι (e i)] at h2
  have h3 : ((b (e i) : L) : ℂ) = y i := by
    show y ((e.symm (e i)) : Fin n) = y i
    rw [Equiv.symm_apply_apply]
  rw [h3] at h2
  show σ (y i) = t i
  rw [h2]
  show t (e.symm (e i)) = t i
  rw [Equiv.symm_apply_apply]

theorem aux_decl_687 (h_step_33262 : aux_sym_2662.S.mvpolyAevalDef_45) (aux_sym_9822 : auxDef_8364) (aux_sym_5705 : auxDef_8974) (h_step_34891 : auxDef_8928) (h_step_45260 : intermediateFieldAlgHomComplexDef_3) : AuxNs249 := by
  intro n hAlg K0 hFG x r w hC
  obtain ⟨S, hS⟩ := hFG
  have h_step_3154 : Countable K0 := by
    rw [← hS]
    exact of_complex_lem_677 _ S.countable_toSet
  have aux_sym_2060 : ∀ m, ∃ I : Set (Fin n),
      ((AlgebraicIndependent.matroid K0 ℂ).comap (x m)).IsBasis' I Set.univ :=
    fun m => Matroid.exists_isBasis' _ _
  choose bas aux_sym_2060 using aux_sym_2060
  obtain ⟨I, hI⟩ := aux_sym_904 bas
  obtain ⟨tt, h_step_36891⟩ := aux_sym_9822 K0 h_step_3154 (Nat.card I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let t : I → ℂ := tt ∘ e
  have ht : AlgebraicIndependent K0 t := h_step_36891.comp e e.injective
  have aux_sym_4717 : ∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, bas m = I → ∀ i : I, σ (x m i) = t i := by
    intro m
    by_cases hm : bas m = I
    · have hb := aux_sym_2060 m
      rw [hm] at hb
      obtain ⟨σ, hσ⟩ := aux_lem_16621 aux_sym_5705 h_step_34891 K0 (x m) I (of_intermediate_field_complex_lem_13 hb) t ht
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨AlgHom.id K0 ℂ, fun h => absurd h hm⟩
  choose σ hσ using aux_sym_4717
  obtain ⟨hC', aux_sym_8526⟩ := h_step_45260 n K0 x r w σ
  have hC'' := hC' hC
  let x' : ℕ → Fin n → ℂ := fun m i => σ m (x m i)
  let h_step_3183 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((S : Set ℂ) ∪ Set.range t)
  have hle : K0 ≤ h_step_3183 := by
    rw [← hS]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have h_step_14507 : h_step_3183.FG := by
    refine ⟨S ∪ (Set.finite_range t).toFinset, ?_⟩
    simp only [h_step_3183, Finset.coe_union, Set.Finite.coe_toFinset]
  letI : Algebra K0 h_step_3183 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower K0 h_step_3183 ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_step_19813 : ∀ i : I, t i ∈ h_step_3183 := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have aux_sym_9582 : Set.range t ⊆ Set.range (algebraMap h_step_3183 ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, h_step_19813 i⟩, rfl⟩
  have hBt : AlgebraicIndependent K0 ((↑) : Set.range t → ℂ) := ht.to_subtype_range
  have aux_sym_6302 : Function.Injective t := ht.injective
  have h_step_4703 : (Set.range t).encard = I.encard := by
    rw [← Set.image_univ, aux_sym_6302.encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
  have halg : ∀ᶠ m in hyp, ∀ i, IsAlgebraic h_step_3183 (x' m i) := by
    filter_upwards [hI] with m hm
    intro i
    apply aux_lem_11446 (Set.range (x' m)) _ _ ⟨i, rfl⟩
    have hsub : Set.range t ⊆ Set.range (x' m) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j, hσ m hm j⟩
    have h1 := le_of_alg_hom_lem_62 (C := K0) (C' := h_step_3183) (Set.range (x' m)) (Set.range t) hBt hsub aux_sym_9582
    have hb := aux_sym_2060 m
    rw [hm] at hb
    have h2 : aux_sym_2662.aux_sym_332 K0 (Set.range (x' m)) ≤ I.encard := by
      have hr : Set.range (x' m) = σ m '' Set.range (x m) := (Set.range_comp _ _)
      rw [hr, ← eq_of_intermediate_field_complex_lem_2 hb]
      exact le_of_intermediate_field_alg_hom_lem_3 K0 (σ m) _
    rw [h_step_4703] at h1
    have h3 := h1.trans h2
    generalize aux_sym_2662.aux_sym_332 h_step_3183 (Set.range (x' m)) = a at h3 ⊢
    generalize I.encard = k at h3 hIfin
    induction a using ENat.recTopCoe with
    | top => rw [top_add] at h3; exact (hIfin (top_le_iff.1 h3)).elim
    | coe a =>
      induction k using ENat.recTopCoe with
      | top => exact absurd rfl hIfin
      | coe k =>
        norm_cast at h3 ⊢
        omega
  have h_step_13358 : intermediateFieldComplexEventuallyDef_2 h_step_3183 x' r 0 :=
    ⟨by filter_upwards [hC''.1] with m hm; exact ⟨hm.1, by simp⟩, hC''.2⟩
  have h_step_7688 := hAlg h_step_3183 h_step_14507 x' r h_step_13358 halg
  have hrk := eq_of_intermediate_field_complex_lem h_step_33262 K0 x' x aux_sym_8526
  rw [← hrk]
  rw [complex_eq_of_intermediate_field_lem_5] at h_step_7688 ⊢
  letI iK : Algebra K0 (aux_sym_348 ℂ) := aux_sym_971 K0
  letI iK' : Algebra h_step_3183 (aux_sym_348 ℂ) := aux_sym_971 h_step_3183
  have h_step_33833 := @IsScalarTower.of_algebraMap_eq K0 h_step_3183 (aux_sym_348 ℂ) _ _ _ _ (aux_sym_971 h_step_3183) (aux_sym_971 K0)
    (fun _ => rfl)
  let aux_sym_1123 : ℂ →ₐ[K0] aux_sym_348 ℂ := { ringHomComplexFilterDef with commutes' := fun _ => rfl }
  have h_step_52234 : Function.Injective aux_sym_1123 := aux_sym_1123.toRingHom.injective
  have hBs : AlgebraicIndependent K0 ((↑) : Set.range (aux_sym_1123 ∘ t) → aux_sym_348 ℂ) :=
    (ht.map' h_step_52234).to_subtype_range
  have hBA : Set.range (aux_sym_1123 ∘ t) ⊆ Set.range (complexFilterDef_2 x') := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    show (Filter.Germ.ofFun (fun m => x' m i) : aux_sym_348 ℂ) = (((fun _ => t i) : ℕ → ℂ) : aux_sym_348 ℂ)
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hI] with m hm
    exact hσ m hm i
  have h_step_46061 : Set.range (aux_sym_1123 ∘ t) ⊆ Set.range (algebraMap h_step_3183 (aux_sym_348 ℂ)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, h_step_19813 i⟩, rfl⟩
  have h_step_14244 := @le_of_alg_hom_lem_62 K0 h_step_3183 (aux_sym_348 ℂ) _ _ _ _ (aux_sym_971 h_step_3183) (aux_sym_971 K0) h_step_33833
    (Set.range (complexFilterDef_2 x')) _ hBs hBA h_step_46061
  have h_step_10958 : (Set.range (aux_sym_1123 ∘ t)).encard = I.encard := by
    rw [← Set.image_univ, (h_step_52234.comp aux_sym_6302).encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  rw [h_step_10958] at h_step_14244
  have hw : (w : ℕ∞) ≤ I.encard := by
    obtain ⟨m, hm1, aux_sym_3668⟩ := (hI.and hC.1).exists
    have hb := aux_sym_2060 m
    rw [hm1] at hb
    rw [← eq_of_intermediate_field_complex_lem_2 hb]
    exact aux_sym_3668.2
  calc ((n : ℕ) : ℕ∞) + w ≤ (r + aux_sym_2662.aux_sym_332 h_step_3183 (Set.range (complexFilterDef_2 x'))) + I.encard :=
        add_le_add h_step_7688 hw
    _ = r + (aux_sym_2662.aux_sym_332 h_step_3183 (Set.range (complexFilterDef_2 x')) + I.encard) := add_assoc _ _ _
    _ ≤ r + aux_sym_2662.aux_sym_332 K0 (Set.range (complexFilterDef_2 x')) := add_le_add le_rfl h_step_14244

open Filter Topology

def aux_sym_3101 (s : auxDef_1609) : aux_sym_10665 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : auxDef_1609 => ℂ) s).comp aux_sym_10665.val

theorem complex_eq_lem_439 (s : auxDef_1609) (f : aux_sym_10665) : aux_sym_3101 s f = (f : auxDef_1609 → ℂ) s := rfl

theorem complex_iff_lem_55 (f : aux_sym_10665) : f = 0 ↔ ∀ s, (f : auxDef_1609 → ℂ) s = 0 := by
  constructor
  · rintro rfl s
    rfl
  · intro h
    exact Subtype.ext (funext h)

theorem mvpoly_complex_eq_lem_33 {σ : Type} (f : σ → aux_sym_10665) (H : MvPolynomial σ ℂ) (s : auxDef_1609) :
    (MvPolynomial.aeval f H : auxDef_1609 → ℂ) s = MvPolynomial.eval (fun j => (f j : auxDef_1609 → ℂ) s) H := by
  have h := MvPolynomial.comp_aeval_apply f (aux_sym_3101 s) H
  rw [complex_eq_lem_439] at h
  rw [h]
  rfl

theorem mvpoly_localization_of_complex_lem [IsDomain aux_sym_10665] {σ : Type} (f : σ → aux_sym_10665) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (f j)) H =
      algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (MvPolynomial.aeval f H) :=
  (MvPolynomial.comp_aeval_apply f (IsScalarTower.toAlgHom ℂ aux_sym_10665 (FractionRing aux_sym_10665)) H).symm

theorem mvpoly_localization_iff_lem_2 [IsDomain aux_sym_10665] {σ : Type} (f : σ → aux_sym_10665) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (f j)) H = 0 ↔
      ∀ s : auxDef_1609, MvPolynomial.eval (fun j => (f j : auxDef_1609 → ℂ) s) H = 0 := by
  rw [mvpoly_localization_of_complex_lem, map_eq_zero_iff _ (IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665)), complex_iff_lem_55]
  simp only [mvpoly_complex_eq_lem_33]

theorem aux_eq_lem_682 {β : Type} (u v : β) (f : Fin 2 → β) (aux_sym_706 : f 0 = u) (hf1 : f 1 = v) :
    f = ![u, v] := by
  funext j
  fin_cases j
  · exact aux_sym_706
  · exact hf1

theorem mvpoly_localization_iff_lem_3 [IsDomain aux_sym_10665] (f1 f2 : aux_sym_10665) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![algebraMap aux_sym_10665 (FractionRing aux_sym_10665) f1, algebraMap aux_sym_10665 (FractionRing aux_sym_10665) f2] H = 0 ↔
      ∀ s : auxDef_1609, MvPolynomial.eval ![(f1 : auxDef_1609 → ℂ) s, (f2 : auxDef_1609 → ℂ) s] H = 0 := by
  have h := mvpoly_localization_iff_lem_2 ![f1, f2] H
  have e1 : (fun j => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (![f1, f2] j)) =
      ![algebraMap aux_sym_10665 (FractionRing aux_sym_10665) f1, algebraMap aux_sym_10665 (FractionRing aux_sym_10665) f2] :=
    aux_eq_lem_682 _ _ _ rfl rfl
  rw [e1] at h
  rw [h]
  refine forall_congr' fun s => ?_
  have e2 : (fun j => ((![f1, f2] j : aux_sym_10665) : auxDef_1609 → ℂ) s) = ![(f1 : auxDef_1609 → ℂ) s, (f2 : auxDef_1609 → ℂ) s] :=
    aux_eq_lem_682 _ _ _ rfl rfl
  rw [e2]

theorem mem_of_complex_lem_178 (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioo 0 1)) :
    (fun s : auxDef_1609 => f s) ∈ aux_sym_10665 := by
  show ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : auxDef_1609, (fun s : auxDef_1609 => f s) t = F t
  exact ⟨f, hf, fun _ => rfl⟩

theorem eq_of_complex_lem_976 {w : ℂ} (hw : 0 < w.im) : aux_sym_2662.aux_sym_5590 w = aux_sym_1422.aux_sym_5590 w := by
  unfold aux_sym_2662.aux_sym_5590 aux_sym_1422.aux_sym_5590
  rw [dif_pos hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem eq_of_complex_lem_109 {w : ℂ} (hw : 0 < w.im) : aux_sym_2662.aux_sym_5590 w = aux_sym_1422.aux_sym_8934 ⟨w, hw⟩ := by
  unfold aux_sym_2662.aux_sym_5590
  rw [dif_pos hw]

theorem of_complex_lem_142 {w : ℂ} (hw : 0 < w.im) : complexDef_349 1 (aux_sym_2662.aux_sym_5590 w) (aux_sym_2662.aux_sym_5590 w) := by
  rw [eq_of_complex_lem_109 hw]
  exact aux_sym_1422.aux_lem_22186 _

theorem complex_analytic_lem_38 (hJ1 : aux_sym_1422.P.aux_sym_6704) {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ aux_sym_2662.aux_sym_5590 w := by
  have hopen : IsOpen aux_sym_1422.AuxNs14 := by
    show IsOpen {u : ℂ | 0 < u.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hmem : aux_sym_1422.AuxNs14 ∈ 𝓝 w := hopen.mem_nhds hw
  have h1 : AnalyticAt ℂ aux_sym_1422.aux_sym_5590 w := hJ1.1.1.analyticAt hmem
  refine h1.congr ?_
  filter_upwards [hmem] with u hu
  exact (eq_of_complex_lem_976 hu).symm

theorem analytic_of_complex_lem_11 (hJ1 : aux_sym_1422.P.aux_sym_6704) (f : ℝ → ℂ) (t : ℝ) (hf : AnalyticAt ℝ f t)
    (hw : 0 < (f t).im) : AnalyticAt ℝ (fun s => aux_sym_2662.aux_sym_5590 (f s)) t :=
  ((complex_analytic_lem_38 hJ1 hw).restrictScalars (𝕜 := ℝ)).comp hf

theorem continuous_of_complex_lem_46 (hJ1 : aux_sym_1422.P.aux_sym_6704) (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (aux_sym_6739 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (f t).im) :
    ContinuousOn (fun t => aux_sym_2662.aux_sym_5590 (f t)) (Set.Icc 0 1) :=
  fun t ht => ((complex_analytic_lem_38 hJ1 (aux_sym_6739 t ht)).continuousAt).comp_continuousWithinAt (hf t ht)

theorem eq_of_complex_continuous_lem_4 {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t :=
  Set.EqOn.of_subset_closure h hf hg Set.Ioo_subset_Icc_self
    (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm.subset

theorem complex_continuous_of_poly_lem_2 (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => p.evalEval z.1 z.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => (Polynomial.monomial n a).evalEval z.1 z.2) =
        fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [Polynomial.evalEval, Polynomial.eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem mem_of_complex_continuous_lem_2 (h_step_34922 : aux_sym_1422.J.polyComplexDef_5) (N : ℕ) (f g : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, complexDef_349 N (f t) (g t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, complexDef_349 N (f t) (g t) := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (h (1 / 2) ⟨by norm_num, by norm_num⟩) (aux_sym_1422.of_complex_lem_649 _ _)
    · exact h0
  obtain ⟨Φ, -, hΦ⟩ := h_step_34922 N hN
  have hc : ContinuousOn (fun t => Φ.evalEval (f t) (g t)) (Set.Icc 0 1) :=
    (complex_continuous_of_poly_lem_2 Φ).comp_continuousOn (hf.prodMk hg)
  have h2 := eq_of_complex_continuous_lem_4 hc continuousOn_const (fun t ht => (hΦ _ _).2 (h t ht))
  intro t ht
  exact (hΦ _ _).1 (h2 t ht)

theorem eq_of_complex_continuous_lem_9 {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ s s' : auxDef_1609, f s = f s') : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  have s0 : auxDef_1609 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 := eq_of_complex_continuous_lem_4 hf continuousOn_const (fun t ht => h ⟨t, ht⟩ s0)
  intro t ht
  rw [h2 t ht, h2 0 ⟨le_rfl, zero_le_one⟩]

theorem aux_iff_lem_2051 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (a : F) :
    a ∈ (AlgebraicIndependent.matroid C F).closure S ↔
      IsAlgebraic (IntermediateField.adjoin C S) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem mem_of_intermediate_field_lem {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u : F)
    (hu : u ∈ IntermediateField.adjoin C S) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [aux_iff_lem_2051]
  exact isAlgebraic_algebraMap (⟨u, hu⟩ : IntermediateField.adjoin C S)

theorem mem_of_intermediate_field_lem_7 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u A B : F)
    (hA : A ∈ IntermediateField.adjoin C S) (hB : B ∈ IntermediateField.adjoin C S)
    (hAB : A ≠ 0 ∨ B ≠ 0) (h : A * u = B) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  have h_step_37854 : A ≠ 0 := by
    intro h0
    rcases hAB with h' | h'
    · exact h' h0
    · exact h' (by rw [← h, h0, zero_mul])
  have hu : u = B / A := (eq_div_iff h_step_37854).2 (by rw [mul_comm]; exact h)
  apply mem_of_intermediate_field_lem
  rw [hu]
  exact div_mem hB hA

theorem mem_of_intermediate_field_lem_17 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u c2 c1 c0 : F)
    (h2 : c2 ∈ IntermediateField.adjoin C S) (h1 : c1 ∈ IntermediateField.adjoin C S)
    (h0 : c0 ∈ IntermediateField.adjoin C S) (aux_sym_514 : c2 ≠ 0)
    (h : c2 * u ^ 2 + c1 * u + c0 = 0) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [aux_iff_lem_2051]
  set E := IntermediateField.adjoin C S
  refine ⟨Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) * Polynomial.X +
    Polynomial.C (⟨c0, h0⟩ : E), ?_, ?_⟩
  · intro hp
    have h3 : (Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) *
        Polynomial.X + Polynomial.C (⟨c0, h0⟩ : E)).coeff 2 = (⟨c2, h2⟩ : E) := by
      simp
    rw [hp, Polynomial.coeff_zero] at h3
    exact aux_sym_514 (by simpa using congrArg Subtype.val h3.symm)
  · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply]
    exact h

theorem aux_lem_8595 {C F : Type} [Field C] [Field F] [Algebra C F] {u v : F} (huv : u ≠ v)
    (hI : (AlgebraicIndependent.matroid C F).Indep {u, v}) (H : MvPolynomial (Fin 2) C)
    (hH : H ≠ 0) (h : MvPolynomial.aeval ![u, v] H = 0) : False := by
  have hi : AlgebraicIndependent C ((↑) : ({u, v} : Set F) → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hI
  let f : Fin 2 → ({u, v} : Set F) := ![⟨u, by simp⟩, ⟨v, by simp⟩]
  have hf : Function.Injective f := by
    intro a b hab
    have aux_sym_6589 := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd aux_sym_6589 huv
    · exact absurd aux_sym_6589.symm huv
    · rfl
  have hcomp : ((↑) : ({u, v} : Set F) → F) ∘ f = ![u, v] := aux_eq_lem_682 _ _ _ rfl rfl
  have h2 : MvPolynomial.aeval ((↑) : ({u, v} : Set F) → F) (MvPolynomial.rename f H) = 0 := by
    rw [MvPolynomial.aeval_rename, hcomp]
    exact h
  have h3 := (algebraicIndependent_iff.1 hi) _ h2
  exact hH (MvPolynomial.rename_injective f hf (by rw [h3, map_zero]))

theorem le_of_mvpoly_aeval_lem_7 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0) :
    aux_sym_2662.aux_sym_332 C S ≤ 1 := by
  by_contra hlt
  have h2 : (2 : ℕ∞) ≤ aux_sym_2662.aux_sym_332 C S := by
    have h1 : (1 : ℕ∞) < aux_sym_2662.aux_sym_332 C S := lt_of_not_ge hlt
    have h3 := Order.add_one_le_of_lt h1
    rwa [one_add_one_eq_two] at h3
  obtain ⟨I, hIS, hI, hIc⟩ := Matroid.le_eRk_iff.1 h2
  obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.1 hIc
  obtain ⟨H, hH, h_step_8519⟩ := h u (hIS (by simp)) v (hIS (by simp)) huv
  exact aux_lem_8595 huv hI H hH h_step_8519

theorem mvpoly_aeval_ne_zero_lem_22 {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : aux_sym_2662.aux_sym_332 C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · subst huv
    refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1, ?_, by simp⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → C)) h0
    simp at h1
  · by_contra aux_sym_8036
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro p hp
      by_contra hp0
      exact aux_sym_8036 ⟨p, hp0, hp⟩
    have hr : Set.range ![u, v] = {u, v} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hI : (AlgebraicIndependent.matroid C F).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hind.to_subtype_range' hr
    have h1 := hI.encard_le_eRk_of_subset subset_rfl
    rw [Set.encard_pair huv] at h1
    have h2 : (2 : ℕ∞) ≤ 1 := h1.trans h
    exact absurd h2 (by norm_num)

theorem mvpoly_aeval_ne_zero_of_alg_hom_lem_2 {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (H : MvPolynomial (Fin 2) C) (hH : H ≠ 0)
    (h : MvPolynomial.aeval ![algebraMap C F c * u, algebraMap C F c * v] H = 0) :
    ∃ H' : MvPolynomial (Fin 2) C, H' ≠ 0 ∧ MvPolynomial.aeval ![u, v] H' = 0 := by
  refine ⟨MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) H, ?_, ?_⟩
  · intro h0
    apply hH
    have h1 := congrArg (MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ * MvPolynomial.X j)) h0
    rw [MvPolynomial.bind₁_bind₁, map_zero] at h1
    have aux_sym_8526 : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ *
        MvPolynomial.X j) (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
      funext j
      rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
        ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
    rw [aux_sym_8526, MvPolynomial.bind₁_X_left, AlgHom.id_apply] at h1
    exact h1
  · rw [MvPolynomial.aeval_bind₁]
    have hf : (fun j : Fin 2 => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X j)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      apply aux_eq_lem_682 <;> simp
    rw [hf]
    exact h

theorem aux_lem_9777 (h_step_54270 : aux_sym_9337) (aux_sym_5270 : IntermediateField ℚ ℂ) [Countable aux_sym_5270] {n : ℕ}
    (aux_sym_3950 : Fin n → aux_sym_10665) :
    ∃ s0 : auxDef_1609, ∀ p : MvPolynomial (Fin n) aux_sym_5270,
      MvPolynomial.aeval (fun i => (aux_sym_3950 i : auxDef_1609 → ℂ) s0) p = 0 →
        ∀ s : auxDef_1609, MvPolynomial.aeval (fun i => (aux_sym_3950 i : auxDef_1609 → ℂ) s) p = 0 := by
  let aux_sym_6313 : MvPolynomial (Fin n) aux_sym_5270 → aux_sym_10665 := fun p =>
    MvPolynomial.aeval aux_sym_3950 (MvPolynomial.map (algebraMap aux_sym_5270 ℂ) p)
  have hfp : ∀ p s, (aux_sym_6313 p : auxDef_1609 → ℂ) s = MvPolynomial.aeval (fun i => (aux_sym_3950 i : auxDef_1609 → ℂ) s) p := by
    intro p s
    simp only [aux_sym_6313]
    rw [mvpoly_complex_eq_lem_33, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  haveI : Countable (MvPolynomial (Fin n) aux_sym_5270) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let aux_sym_9380 : Set auxDef_1609 := ⋃ p ∈ {p : MvPolynomial (Fin n) aux_sym_5270 | aux_sym_6313 p ≠ 0},
    {s | (aux_sym_6313 p : auxDef_1609 → ℂ) s = 0}
  have h_step_54407 : aux_sym_9380.Countable :=
    Set.Countable.biUnion (Set.to_countable _) (fun p hp =>
      h_step_54270 (aux_sym_6313 p : auxDef_1609 → ℂ) (aux_sym_6313 p).2 (fun h => hp (Subtype.ext h)))
  have hunc : ¬ (Set.univ : Set auxDef_1609).Countable := by
    intro h
    have h1 := Cardinal.mk_Ioo_real (a := 0) (b := 1) (by norm_num)
    have h2 : Cardinal.mk auxDef_1609 ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 h)
    rw [h1] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨s0, hs0⟩ : ∃ s0 : auxDef_1609, s0 ∉ aux_sym_9380 := by
    by_contra hc
    push_neg at hc
    exact hunc (h_step_54407.mono (fun s _ => hc s))
  refine ⟨s0, fun p hp s => ?_⟩
  by_contra aux_sym_8036
  have hp0 : aux_sym_6313 p ≠ 0 := by
    intro h
    apply aux_sym_8036
    rw [← hfp, h]
    rfl
  exact hs0 (Set.mem_biUnion hp0 (by show (aux_sym_6313 p : auxDef_1609 → ℂ) s0 = 0; rw [hfp]; exact hp))

theorem mvpoly_alg_hom_eq_of_intermediate_field_lem_2 [IsDomain aux_sym_10665] (aux_sym_5270 : IntermediateField ℚ ℂ) {n : ℕ}
    (y : Fin n → FractionRing aux_sym_10665) (p : MvPolynomial (Fin n) aux_sym_5270) :
    MvPolynomial.aeval y p = MvPolynomial.aeval y (MvPolynomial.map (algebraMap aux_sym_5270 ℂ) p) :=
  (MvPolynomial.aeval_map_algebraMap ℂ y p).symm

theorem of_intermediate_field_complex_lem (K0 : IntermediateField ℚ ℂ) (hFG : K0.FG) {n : ℕ} (aux_sym_8863 : Fin n → ℂ)
    (J : Finset (Fin n)) : Countable (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) := by
  obtain ⟨S, hS⟩ := hFG
  have hK0 : (K0 : Set ℂ).Countable := by
    have h := of_complex_lem_677 (F := ℚ) (S : Set ℂ) S.countable_toSet
    rw [hS] at h
    exact Set.countable_coe_iff.1 h
  have hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
    (Algebraic.countable ℚ ℂ).mono (fun x hx => (mem_algebraicClosure_iff).1 hx)
  exact of_complex_lem_677 (F := ℚ) _ ((hQb.union hK0).union ((Set.toFinite _).image aux_sym_8863).countable)

theorem intermediate_field_complex_lem (aux_sym_5270 : IntermediateField ℚ ℂ)
    (hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ aux_sym_5270) (x y : ℂ)
    (h : IsAlgebraic (IntermediateField.adjoin aux_sym_4014 ({x} : Set ℂ)) y) :
    IsAlgebraic (IntermediateField.adjoin aux_sym_5270 ({x} : Set ℂ)) y := by
  have hle : ∀ u ∈ IntermediateField.adjoin aux_sym_4014 ({x} : Set ℂ),
      u ∈ IntermediateField.adjoin aux_sym_5270 ({x} : Set ℂ) := by
    intro u hu
    have e1 := IntermediateField.restrictScalars_adjoin (F := ℚ)
      (algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) ({x} : Set ℂ)
    have e2 := IntermediateField.restrictScalars_adjoin (F := ℚ) aux_sym_5270 ({x} : Set ℂ)
    have h1 : u ∈ IntermediateField.adjoin ℚ
        (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ {x}) := by
      rw [← e1]
      exact hu
    have h2 : u ∈ IntermediateField.adjoin ℚ ((aux_sym_5270 : Set ℂ) ∪ {x}) := by
      refine IntermediateField.adjoin.mono _ _ _ ?_ h1
      intro v aux_sym_6589
      rcases aux_sym_6589 with aux_sym_6589 | aux_sym_6589
      · left
        exact hQb aux_sym_6589
      · right
        exact aux_sym_6589
    rw [← e2] at h2
    exact h2
  let φ : IntermediateField.adjoin aux_sym_4014 ({x} : Set ℂ) →+* IntermediateField.adjoin aux_sym_5270 ({x} : Set ℂ) :=
    { toFun := fun u => ⟨u, hle u u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin aux_sym_4014 ({x} : Set ℂ))
      (IntermediateField.adjoin aux_sym_5270 ({x} : Set ℂ)) := φ.toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin aux_sym_4014 ({x} : Set ℂ))
      (IntermediateField.adjoin aux_sym_5270 ({x} : Set ℂ)) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.tower_top (IntermediateField.adjoin aux_sym_5270 ({x} : Set ℂ))

theorem aux_sym_5234 [IsDomain aux_sym_10665] (D : Derivation ℂ (FractionRing aux_sym_10665) (FractionRing aux_sym_10665))
    (hD : ∀ f : aux_sym_10665, ∃ g : aux_sym_10665, (g : auxDef_1609 → ℂ) = aux_decl_179 f ∧
      D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) f) = algebraMap aux_sym_10665 (FractionRing aux_sym_10665) g)
    (f u w : aux_sym_10665) (h : ∀ s, aux_decl_179 f s = aux_decl_179 u s * (w : auxDef_1609 → ℂ) s) :
    D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) f) =
      D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) u) * algebraMap aux_sym_10665 (FractionRing aux_sym_10665) w := by
  obtain ⟨aux_sym_4045, hgf, hDf⟩ := hD f
  obtain ⟨aux_sym_9835, hgu, h_step_32482⟩ := hD u
  have hg : aux_sym_4045 = aux_sym_9835 * w := by
    apply Subtype.ext
    funext s
    show (aux_sym_4045 : auxDef_1609 → ℂ) s = (aux_sym_9835 : auxDef_1609 → ℂ) s * (w : auxDef_1609 → ℂ) s
    rw [hgf, hgu]
    exact h s
  rw [hDf, h_step_32482, hg, map_mul]

theorem localization_alg_hom_of_complex_lem [IsDomain aux_sym_10665] (Q R X : aux_sym_10665) (hQR : ∀ s, (Q : auxDef_1609 → ℂ) s ^ 3 ≠ (R : auxDef_1609 → ℂ) s ^ 2)
    (hX : ∀ s, 1728 * (Q : auxDef_1609 → ℂ) s ^ 3 / ((Q : auxDef_1609 → ℂ) s ^ 3 - (R : auxDef_1609 → ℂ) s ^ 2) =
      (X : auxDef_1609 → ℂ) s) (s0 : auxDef_1609) :
    1728 * algebraMap aux_sym_10665 (FractionRing aux_sym_10665) Q ^ 3 /
        (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) Q ^ 3 - algebraMap aux_sym_10665 (FractionRing aux_sym_10665) R ^ 2) =
      algebraMap aux_sym_10665 (FractionRing aux_sym_10665) X := by
  have h_step_41981 := IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665)
  have hden : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) Q ^ 3 - algebraMap aux_sym_10665 (FractionRing aux_sym_10665) R ^ 2 ≠ 0 := by
    rw [← map_pow, ← map_pow, ← map_sub]
    intro h0
    have h1 : Q ^ 3 - R ^ 2 = 0 := h_step_41981 (by rw [h0, map_zero])
    have h2 := congrArg (fun f : aux_sym_10665 => (f : auxDef_1609 → ℂ) s0) h1
    simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.sub_apply, Pi.pow_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply] at h2
    exact hQR s0 (sub_eq_zero.1 h2)
  rw [div_eq_iff hden]
  have h3 : (1728 : aux_sym_10665) * Q ^ 3 = X * (Q ^ 3 - R ^ 2) := by
    apply Subtype.ext
    funext s
    have hs := hX s
    have hd : (Q : auxDef_1609 → ℂ) s ^ 3 - (R : auxDef_1609 → ℂ) s ^ 2 ≠ 0 := sub_ne_zero.2 (hQR s)
    rw [div_eq_iff hd] at hs
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.mul_apply,
      Pi.sub_apply, Pi.pow_apply]
    rw [← hs]
    rfl
  have h4 := congrArg (algebraMap aux_sym_10665 (FractionRing aux_sym_10665)) h3
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h4
  exact h4

theorem aux_lem_21106 {n : ℕ} (U : Finset (Fin n)) (aux_sym_3505 : Fin n → Fin n → Prop)
    (hsymm : ∀ i k, aux_sym_3505 i k → aux_sym_3505 k i) (hrefl : ∀ i, aux_sym_3505 i i) :
    ∃ T1 : Finset (Fin n), T1 ⊆ U ∧ (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ¬ aux_sym_3505 i k) ∧
      ∀ i ∈ U, ∃ k ∈ T1, aux_sym_3505 i k := by
  classical
  let P : Finset (Finset (Fin n)) :=
    U.powerset.filter (fun A => ∀ i ∈ A, ∀ k ∈ A, i ≠ k → ¬ aux_sym_3505 i k)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T1, h_step_23520, hmax⟩ := Finset.exists_max_image P Finset.card hP
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at h_step_23520
  refine ⟨T1, h_step_23520.1, h_step_23520.2, fun i hi => ?_⟩
  by_cases h_step_53039 : i ∈ T1
  · exact ⟨i, h_step_53039, hrefl i⟩
  by_contra hno
  push_neg at hno
  have h_step_35346 : insert i T1 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hi h_step_23520.1, fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hno y hy
    · exact fun h => hno x hx (hsymm _ _ h)
    · exact h_step_23520.2 x hx y hy hxy
  have h1 := hmax _ h_step_35346
  rw [Finset.card_insert_of_notMem h_step_53039] at h1
  omega


section gen
variable [IsDomain aux_sym_10665] [FaithfulSMul ℂ (FractionRing aux_sym_10665)]

theorem localization_alg_hom_mem_of_intermediate_field_lem_2 (S : Set (FractionRing aux_sym_10665)) (p q r s w v : aux_sym_10665) (s0 : auxDef_1609)
    (hp : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) s ∈ IntermediateField.adjoin ℂ S)
    (hw : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) w ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = v * (r * w + s))
    (aux_sym_6395 : (p : auxDef_1609 → ℂ) s0 * (s : auxDef_1609 → ℂ) s0 - (q : auxDef_1609 → ℂ) s0 * (r : auxDef_1609 → ℂ) s0 ≠ 0) :
    algebraMap aux_sym_10665 (FractionRing aux_sym_10665) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing aux_sym_10665)).closure S := by
  have h_step_41981 := IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665)
  have hA : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (r * w + s) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hr hw) hs
  have hB : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (p * w + q) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hp hw) hq
  refine mem_of_intermediate_field_lem_7 S _ _ _ hA hB ?_ ?_
  · by_contra hc
    push_neg at hc
    obtain ⟨h_step_37854, hB0⟩ := hc
    have hA1 : (r : auxDef_1609 → ℂ) s0 * (w : auxDef_1609 → ℂ) s0 + (s : auxDef_1609 → ℂ) s0 = 0 :=
      congrArg (fun f : aux_sym_10665 => (f : auxDef_1609 → ℂ) s0) (h_step_41981 (h_step_37854.trans (map_zero _).symm))
    have hB1 : (p : auxDef_1609 → ℂ) s0 * (w : auxDef_1609 → ℂ) s0 + (q : auxDef_1609 → ℂ) s0 = 0 :=
      congrArg (fun f : aux_sym_10665 => (f : auxDef_1609 → ℂ) s0) (h_step_41981 (hB0.trans (map_zero _).symm))
    apply aux_sym_6395
    linear_combination ((p : auxDef_1609 → ℂ) s0) * hA1 - ((r : auxDef_1609 → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap aux_sym_10665 (FractionRing aux_sym_10665)) (by rw [hm]; exact mul_comm _ _)

theorem localization_alg_hom_mem_of_intermediate_field_lem (S : Set (FractionRing aux_sym_10665)) (p q r s v : aux_sym_10665) (s0 : auxDef_1609)
    (hp : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * v + q = v * (r * v + s)) (hr0 : (r : auxDef_1609 → ℂ) s0 ≠ 0) :
    algebraMap aux_sym_10665 (FractionRing aux_sym_10665) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing aux_sym_10665)).closure S := by
  have h_step_41981 := IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665)
  refine mem_of_intermediate_field_lem_17 S _ (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) r)
    (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) s - algebraMap aux_sym_10665 (FractionRing aux_sym_10665) p)
    (- algebraMap aux_sym_10665 (FractionRing aux_sym_10665) q) hr (sub_mem hs hp) (neg_mem hq) ?_ ?_
  · intro h0
    exact hr0 (congrArg (fun f : aux_sym_10665 => (f : auxDef_1609 → ℂ) s0) (h_step_41981 (h0.trans (map_zero _).symm)))
  · have h2 := congrArg (algebraMap aux_sym_10665 (FractionRing aux_sym_10665)) hm
    simp only [map_add, map_mul] at h2
    linear_combination (-1 : FractionRing aux_sym_10665) * h2

theorem localization_alg_hom_mem_of_intermediate_field_lem_3 (S : Set (FractionRing aux_sym_10665)) (p q r s w : aux_sym_10665) (c : ℂ) (s0 : auxDef_1609)
    (hp : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = algebraMap ℂ aux_sym_10665 c * (r * w + s))
    (aux_sym_6395 : (p : auxDef_1609 → ℂ) s0 * (s : auxDef_1609 → ℂ) s0 - (q : auxDef_1609 → ℂ) s0 * (r : auxDef_1609 → ℂ) s0 ≠ 0) :
    algebraMap aux_sym_10665 (FractionRing aux_sym_10665) w ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing aux_sym_10665)).closure S := by
  have h_step_41981 := IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665)
  have hc : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (algebraMap ℂ aux_sym_10665 c) ∈ IntermediateField.adjoin ℂ S := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ _
  have hA : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (p - algebraMap ℂ aux_sym_10665 c * r) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem hp (mul_mem hc hr)
  have hB : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (algebraMap ℂ aux_sym_10665 c * s - q) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem hc hs) hq
  refine mem_of_intermediate_field_lem_7 S _ _ _ hA hB ?_ ?_
  · by_contra hcon
    push_neg at hcon
    obtain ⟨h_step_37854, hB0⟩ := hcon
    have hA1 : (p : auxDef_1609 → ℂ) s0 - c * (r : auxDef_1609 → ℂ) s0 = 0 :=
      congrArg (fun f : aux_sym_10665 => (f : auxDef_1609 → ℂ) s0) (h_step_41981 (h_step_37854.trans (map_zero _).symm))
    have hB1 : c * (s : auxDef_1609 → ℂ) s0 - (q : auxDef_1609 → ℂ) s0 = 0 :=
      congrArg (fun f : aux_sym_10665 => (f : auxDef_1609 → ℂ) s0) (h_step_41981 (hB0.trans (map_zero _).symm))
    apply aux_sym_6395
    linear_combination ((s : auxDef_1609 → ℂ) s0) * hA1 + ((r : auxDef_1609 → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap aux_sym_10665 (FractionRing aux_sym_10665)) (by linear_combination hm)

end gen

theorem localization_alg_hom_le_of_mvpoly_lem [IsDomain aux_sym_10665] [FaithfulSMul ℂ (FractionRing aux_sym_10665)] {n : ℕ} (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n)
    (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℝ → Fin n → ℂ) (aux_sym_8863 : Fin n → ℂ) (h_step_54327 : AuxNs38 T aux_sym_1951 a aux_sym_8863) (h_step_35866 : auxDef_9398 aux_sym_4881 a aux_sym_1951 g z)
    (J : Finset (Fin n)) (aux_sym_5952 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
    (Z : Fin n → aux_sym_10665) (aux_sym_5944 : ∀ i s, (Z i : auxDef_1609 → ℂ) s = z s i) :
    ∃ S : Set (FractionRing aux_sym_10665),
      aux_sym_2662.aux_sym_332 ℂ S ≤ 1 + ((T.card - ((J \ aux_sym_1951).image a).card : ℕ) : ℕ∞) ∧
      ∀ i, algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z i) ∈
        (AlgebraicIndependent.matroid ℂ (FractionRing aux_sym_10665)).closure S := by
  classical
  obtain ⟨hgA, -, -, aux_sym_2202, hH⟩ := h_step_35866
  obtain ⟨-, h_step_51631, -, hoff⟩ := h_step_54327
  have hIoo : ∀ s : auxDef_1609, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : auxDef_1609 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h_step_41981 := IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing aux_sym_10665)
  let aux_sym_1905 : Fin n → Fin 2 → Fin 2 → aux_sym_10665 := fun i r s =>
    ⟨fun u => g u i r s, mem_of_complex_lem_178 _ (hgA i r s).2⟩
  let h_step_29141 : Set (FractionRing aux_sym_10665) :=
    Set.range (fun q : Fin n × Fin 2 × Fin 2 => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_1905 q.1 q.2.1 q.2.2))
  let X := (J \ aux_sym_1951).image a
  let aux_sym_4529 : Set (FractionRing aux_sym_10665) := (fun k => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z k)) '' ↑(T \ X)
  have h_step_1663 : X ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact (hoff j (Finset.mem_sdiff.1 hj).2).1
  have h_step_54096 : ∀ S : Set (FractionRing aux_sym_10665), h_step_29141 ⊆ S → ∀ i r s,
      algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_1905 i r s) ∈ IntermediateField.adjoin ℂ S :=
    fun S hS i r s => IntermediateField.subset_adjoin ℂ S (hS ⟨(i, r, s), rfl⟩)
  have h_step_6322 : ∀ i, aux_sym_1905 i 0 0 * Z (a i) + aux_sym_1905 i 0 1 = Z i * (aux_sym_1905 i 1 0 * Z (a i) + aux_sym_1905 i 1 1) := by
    intro i
    apply Subtype.ext
    funext s
    show g s i 0 0 * (Z (a i) : auxDef_1609 → ℂ) s + g s i 0 1 =
      (Z i : auxDef_1609 → ℂ) s * (g s i 1 0 * (Z (a i) : auxDef_1609 → ℂ) s + g s i 1 1)
    rw [aux_sym_5944, aux_sym_5944]
    exact ((aux_sym_2202 s (hIoo s)).2 i).2.2.1
  have aux_sym_6395 : ∀ i (s : auxDef_1609), g s i 0 0 * g s i 1 1 - g s i 0 1 * g s i 1 0 ≠ 0 := by
    intro i s
    rw [← Matrix.det_fin_two]
    exact ((aux_sym_2202 s (hIoo s)).2 i).2.1
  have hdet' : ∀ i, (aux_sym_1905 i 0 0 : auxDef_1609 → ℂ) s0 * (aux_sym_1905 i 1 1 : auxDef_1609 → ℂ) s0 -
      (aux_sym_1905 i 0 1 : auxDef_1609 → ℂ) s0 * (aux_sym_1905 i 1 0 : auxDef_1609 → ℂ) s0 ≠ 0 := fun i => aux_sym_6395 i s0
  have aux_sym_8385 : ∀ i, ∀ S : Set (FractionRing aux_sym_10665), h_step_29141 ⊆ S →
      algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z (a i)) ∈ S →
        algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z i) ∈ M.closure S := fun i S h_step_39906 hZS =>
    localization_alg_hom_mem_of_intermediate_field_lem_2 S _ _ _ _ _ _ s0 (h_step_54096 S h_step_39906 _ _ _) (h_step_54096 S h_step_39906 _ _ _) (h_step_54096 S h_step_39906 _ _ _)
      (h_step_54096 S h_step_39906 _ _ _) (IntermediateField.subset_adjoin ℂ S hZS) (h_step_6322 i) (hdet' i)
  have aux_sym_7610 : ∀ i ∈ aux_sym_1951, ∀ S : Set (FractionRing aux_sym_10665), h_step_29141 ⊆ S →
      algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z i) ∈ M.closure S := by
    intro i hi S h_step_39906
    have hm := h_step_6322 i
    rw [h_step_51631 i hi] at hm
    exact localization_alg_hom_mem_of_intermediate_field_lem S _ _ _ _ _ s0 (h_step_54096 S h_step_39906 _ _ _) (h_step_54096 S h_step_39906 _ _ _) (h_step_54096 S h_step_39906 _ _ _)
      (h_step_54096 S h_step_39906 _ _ _) hm (((aux_sym_2202 s0 (hIoo s0)).2 i).2.2.2 hi)
  have hjc : ∀ j ∈ J, j ∉ aux_sym_1951 → ∀ S : Set (FractionRing aux_sym_10665), h_step_29141 ⊆ S →
      algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z (a j)) ∈ M.closure S := by
    intro j hj _ S h_step_39906
    have hconst : Z j = algebraMap ℂ aux_sym_10665 (z 0 j) := by
      apply Subtype.ext
      funext s
      show (Z j : auxDef_1609 → ℂ) s = z 0 j
      rw [aux_sym_5944]
      exact (aux_sym_5952 j).1 hj s (hIoo s)
    have hm := h_step_6322 j
    rw [hconst] at hm
    exact localization_alg_hom_mem_of_intermediate_field_lem_3 S _ _ _ _ _ _ s0 (h_step_54096 S h_step_39906 _ _ _) (h_step_54096 S h_step_39906 _ _ _) (h_step_54096 S h_step_39906 _ _ _)
      (h_step_54096 S h_step_39906 _ _ _) hm (hdet' j)
  have h_step_22980 : ∀ i, algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z i) ∈ M.closure (h_step_29141 ∪ aux_sym_4529) := by
    intro i
    by_cases hi : i ∈ aux_sym_1951
    · exact aux_sym_7610 i hi _ Set.subset_union_left
    · obtain ⟨h_step_22780, -, -⟩ := hoff i hi
      have h_step_37252 : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z (a i)) ∈ M.closure (h_step_29141 ∪ aux_sym_4529) := by
        by_cases hX : a i ∈ X
        · obtain ⟨j, hj, h_step_6138⟩ := Finset.mem_image.1 hX
          rw [Finset.mem_sdiff] at hj
          rw [← h_step_6138]
          exact hjc j hj.1 hj.2 _ Set.subset_union_left
        · exact M.subset_closure _ (Set.subset_univ _)
            (Or.inr ⟨a i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨h_step_22780, hX⟩), rfl⟩)
      have h1 := aux_sym_8385 i (h_step_29141 ∪ {algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z (a i))})
        Set.subset_union_left (Or.inr rfl)
      exact M.closure_subset_closure_of_subset_closure
        (Set.union_subset (Set.subset_union_left.trans (M.subset_closure _ (Set.subset_univ _)))
          (Set.singleton_subset_iff.2 h_step_37252)) h1
  have aux_sym_4939 : aux_sym_2662.aux_sym_332 ℂ h_step_29141 ≤ 1 := by
    apply le_of_mvpoly_aeval_lem_7
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
    obtain ⟨H, h_step_8519, h_step_29811⟩ := hH p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
    exact ⟨H, h_step_8519, (mvpoly_localization_iff_lem_3 _ _ H).2 (fun s => h_step_29811 s (hIoo s))⟩
  have h_step_44884 : aux_sym_2662.aux_sym_332 ℂ aux_sym_4529 ≤ ((T.card - X.card : ℕ) : ℕ∞) := by
    refine (M.eRk_le_encard aux_sym_4529).trans ((Set.encard_image_le _ _).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset h_step_1663]
  refine ⟨h_step_29141 ∪ aux_sym_4529, ?_, h_step_22980⟩
  calc aux_sym_2662.aux_sym_332 ℂ (h_step_29141 ∪ aux_sym_4529) ≤ aux_sym_2662.aux_sym_332 ℂ h_step_29141 + aux_sym_2662.aux_sym_332 ℂ aux_sym_4529 := M.eRk_union_le_eRk_add_eRk _ _
    _ ≤ 1 + ((T.card - X.card : ℕ) : ℕ∞) := add_le_add aux_sym_4939 h_step_44884

theorem localization_alg_hom_le_of_mvpoly_lem_2 [IsDomain aux_sym_10665] [FaithfulSMul ℂ (FractionRing aux_sym_10665)] (h_step_38720 : aux_sym_2662.derivationAlgHomCardDef_2) (h_step_34029 : derivationLocalizationAlgHomDef_3)
    (h_step_47396 : aux_sym_9861) (aux_sym_9572 : AuxNs475) (h_step_34922 : aux_sym_1422.J.polyComplexDef_5) (hJ1 : aux_sym_1422.P.aux_sym_6704) {n : ℕ} (T aux_sym_1951 : Finset (Fin n))
    (a : Fin n → Fin n) (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (aux_sym_8863 : Fin n → ℂ)
    (h_step_54327 : AuxNs38 T aux_sym_1951 a aux_sym_8863) (h_step_35866 : auxDef_9398 aux_sym_4881 a aux_sym_1951 g z) (J : Finset (Fin n))
    (aux_sym_5952 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) (T1 : Finset (Fin n))
    (h_step_15187 : Disjoint T1 J) (h_step_9911 : T1.Nonempty)
    (h_step_38512 : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, complexDef_349 N (aux_sym_2662.aux_sym_5590 (z t i)) (aux_sym_2662.aux_sym_5590 (z t k)))
    (Z aux_sym_3950 : Fin n → aux_sym_10665) (aux_sym_5944 : ∀ i s, (Z i : auxDef_1609 → ℂ) s = z s i)
    (h_step_55576 : ∀ i s, (aux_sym_3950 i : auxDef_1609 → ℂ) s = aux_sym_2662.aux_sym_5590 (z s i)) :
    (T1.card : ℕ∞) ≤ ((T.card - ((J \ aux_sym_1951).image a).card : ℕ) : ℕ∞) +
      aux_sym_2662.aux_sym_332 ℂ ((fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 i)) '' ↑T1) := by
  classical
  have h_step_46507 := h_step_35866
  obtain ⟨-, h_step_19002, -, aux_sym_2202, -⟩ := h_step_35866
  have aux_sym_6739 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((aux_sym_2202 t ht).2 i).1
  have hIoo : ∀ s : auxDef_1609, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : auxDef_1609 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h_step_41981 := IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing aux_sym_10665)
  have hz : ∀ i (s : auxDef_1609), 0 < ((Z i : auxDef_1609 → ℂ) s).im := fun i s => by
    rw [aux_sym_5944]
    exact aux_sym_6739 s (hIoo s) i
  have h_step_18144 : ∀ i, i ∉ J → ∃ s s' : auxDef_1609, (Z i : auxDef_1609 → ℂ) s ≠ (Z i : auxDef_1609 → ℂ) s' := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [aux_sym_5952]
    exact eq_of_complex_continuous_lem_9 (h_step_19002 i).1 (fun s s' => by
      show z s i = z s' i
      rw [← aux_sym_5944, ← aux_sym_5944]
      exact hc s s')
  have h_step_14759 := fun i => h_step_47396 (Z i : auxDef_1609 → ℂ) (Z i).2 (hz i)
  let aux_sym_6470 : Fin n → aux_sym_10665 := fun i => ⟨_, (h_step_14759 i).1⟩
  let aux_sym_3450 : Fin n → aux_sym_10665 := fun i => ⟨_, (h_step_14759 i).2.1⟩
  let aux_sym_3342 : Fin n → aux_sym_10665 := fun i => ⟨_, (h_step_14759 i).2.2.1⟩
  let aux_sym_4497 : Fin n → aux_sym_10665 := fun i => ⟨_, (h_step_14759 i).2.2.2.1⟩
  have heqs : ∀ i (s : auxDef_1609),
      aux_decl_179 (aux_sym_3450 i) s = aux_decl_179 (aux_sym_6470 i) s * ((aux_sym_3450 i : auxDef_1609 → ℂ) s ^ 2 - (aux_sym_3342 i : auxDef_1609 → ℂ) s) ∧
      aux_decl_179 (aux_sym_3342 i) s = aux_decl_179 (aux_sym_6470 i) s * (4 * ((aux_sym_3450 i : auxDef_1609 → ℂ) s * (aux_sym_3342 i : auxDef_1609 → ℂ) s -
        (aux_sym_4497 i : auxDef_1609 → ℂ) s)) ∧
      aux_decl_179 (aux_sym_4497 i) s = aux_decl_179 (aux_sym_6470 i) s * (6 * ((aux_sym_3450 i : auxDef_1609 → ℂ) s * (aux_sym_4497 i : auxDef_1609 → ℂ) s -
        (aux_sym_3342 i : auxDef_1609 → ℂ) s ^ 2)) ∧
      (aux_sym_3342 i : auxDef_1609 → ℂ) s ^ 3 ≠ (aux_sym_4497 i : auxDef_1609 → ℂ) s ^ 2 ∧
      1728 * (aux_sym_3342 i : auxDef_1609 → ℂ) s ^ 3 / ((aux_sym_3342 i : auxDef_1609 → ℂ) s ^ 3 - (aux_sym_4497 i : auxDef_1609 → ℂ) s ^ 2) =
        (aux_sym_3950 i : auxDef_1609 → ℂ) s := by
    intro i s
    have h := (h_step_14759 i).2.2.2.2.1 s
    dsimp only at h
    obtain ⟨e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := h
    refine ⟨e1, e2, aux_sym_7858, aux_sym_755, ?_⟩
    rw [h_step_55576, ← aux_sym_5944]
    exact aux_sym_6595
  set c0 : ℂ := 2 * ↑Real.pi * Complex.I / 12 with h_step_17458
  have hc0 : c0 ≠ 0 := by
    rw [h_step_17458]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (by norm_num)
  have htA : ∀ j, aux_sym_6470 j = algebraMap ℂ aux_sym_10665 c0 * Z j := by
    intro j
    apply Subtype.ext
    funext s
    show 2 * ↑Real.pi * Complex.I * (Z j : auxDef_1609 → ℂ) s / 12 = c0 * (Z j : auxDef_1609 → ℂ) s
    rw [h_step_17458]
    ring
  have h_step_36891 : ∀ j, algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_6470 j) =
      algebraMap ℂ (FractionRing aux_sym_10665) c0 * algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z j) := by
    intro j
    rw [htA, map_mul, ← IsScalarTower.algebraMap_apply]
  unfold derivationLocalizationAlgHomDef_3 at h_step_34029
  obtain ⟨D, hD1, aux_sym_8433⟩ := @h_step_34029 inferInstance
  haveI : Nonempty T1 := ⟨⟨h_step_9911.choose, h_step_9911.choose_spec⟩⟩
  have h_step_21322 : ∀ i : T1, D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_6470 i)) ≠ 0 := by
    intro i h0
    obtain ⟨c, hc⟩ := aux_sym_8433 _ h0
    rw [IsScalarTower.algebraMap_apply ℂ aux_sym_10665 (FractionRing aux_sym_10665)] at hc
    have aux_sym_514 := h_step_41981 hc
    obtain ⟨s, s', hss⟩ := h_step_18144 i (Finset.disjoint_left.1 h_step_15187 i.2)
    have e1 : c = 2 * ↑Real.pi * Complex.I * (Z i : auxDef_1609 → ℂ) s / 12 :=
      congrArg (fun f : aux_sym_10665 => (f : auxDef_1609 → ℂ) s) aux_sym_514
    have e2 : c = 2 * ↑Real.pi * Complex.I * (Z i : auxDef_1609 → ℂ) s' / 12 :=
      congrArg (fun f : aux_sym_10665 => (f : auxDef_1609 → ℂ) s') aux_sym_514
    apply hss
    have h3 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) h3
  have hQR : ∀ i : T1, algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3342 i) ^ 3 ≠
      algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_4497 i) ^ 2 := by
    intro i h0
    rw [← map_pow, ← map_pow] at h0
    have h1 := h_step_41981 h0
    have h2 : (aux_sym_3342 i : auxDef_1609 → ℂ) s0 ^ 3 = (aux_sym_4497 i : auxDef_1609 → ℂ) s0 ^ 2 :=
      congrArg (fun f : aux_sym_10665 => (f : auxDef_1609 → ℂ) s0) h1
    exact (heqs i s0).2.2.2.1 h2
  have h_step_12015 : ∀ i : T1,
      D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3450 i)) = D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_6470 i)) *
        (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3450 i) ^ 2 - algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3342 i)) ∧
      D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3342 i)) = D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_6470 i)) *
        (4 * (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3450 i) * algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3342 i) -
          algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_4497 i))) ∧
      D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_4497 i)) = D (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_6470 i)) *
        (6 * (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3450 i) * algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_4497 i) -
          algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3342 i) ^ 2)) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [aux_sym_5234 D hD1 (aux_sym_3450 i) (aux_sym_6470 i) (aux_sym_3450 i ^ 2 - aux_sym_3342 i) (fun s => (heqs i s).1), map_sub, map_pow]
    · rw [aux_sym_5234 D hD1 (aux_sym_3342 i) (aux_sym_6470 i) (algebraMap ℂ aux_sym_10665 4 * (aux_sym_3450 i * aux_sym_3342 i - aux_sym_4497 i))
        (fun s => (heqs i s).2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul]
    · rw [aux_sym_5234 D hD1 (aux_sym_4497 i) (aux_sym_6470 i) (algebraMap ℂ aux_sym_10665 6 * (aux_sym_3450 i * aux_sym_4497 i - aux_sym_3342 i ^ 2))
        (fun s => (heqs i s).2.2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul, map_pow]
  have hxx : ∀ i : T1, aux_sym_2662.auxDef_2825 (fun j : T1 => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3342 j))
      (fun j : T1 => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_4497 j)) i =
        algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 i) := fun i =>
    localization_alg_hom_of_complex_lem (aux_sym_3342 i) (aux_sym_4497 i) (aux_sym_3950 i) (fun s => (heqs i s).2.2.2.1) (fun s => (heqs i s).2.2.2.2) s0
  rcases h_step_38720 ℂ (FractionRing aux_sym_10665) D aux_sym_8433 T1 (fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_6470 i))
      (fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3450 i)) (fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3342 i))
      (fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_4497 i)) h_step_21322 hQR h_step_12015 with hA | ⟨i, k, hik, hr1, aux_sym_4352⟩
  · have hrx : Set.range (aux_sym_2662.auxDef_2825 (fun j : T1 => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3342 j))
        (fun j : T1 => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_4497 j))) =
          (fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 i)) '' ↑T1 := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.2, (hxx i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, hxx ⟨i, hi⟩⟩
    obtain ⟨S, hS, hZS⟩ := localization_alg_hom_le_of_mvpoly_lem T aux_sym_1951 a aux_sym_4881 g z aux_sym_8863 h_step_54327 h_step_46507 J aux_sym_5952 Z aux_sym_5944
    have htS : Set.range (fun i : T1 => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_6470 i)) ⊆ M.closure S := by
      rintro _ ⟨i, rfl⟩
      have h1 : algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_6470 i) ∈
          M.closure {algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (Z i)} := by
        apply mem_of_intermediate_field_lem
        rw [h_step_36891]
        exact mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin _ _ rfl)
      exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.2 (hZS i)) h1
    have aux_sym_1417 : aux_sym_2662.aux_sym_332 ℂ (Set.range fun i : T1 => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_6470 i)) ≤
        1 + ((T.card - ((J \ aux_sym_1951).image a).card : ℕ) : ℕ∞) :=
      ((M.eRk_mono htS).trans (M.eRk_closure_eq S).le).trans hS
    rw [hrx, Fintype.card_coe] at hA
    have h := hA.trans (add_le_add aux_sym_1417 le_rfl)
    generalize aux_sym_2662.aux_sym_332 ℂ ((fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 i)) '' ↑T1) = r at h ⊢
    induction r using ENat.recTopCoe with
    | top => simp
    | coe r =>
      norm_cast at h ⊢
      omega
  · exfalso
    have hik' : (i : Fin n) ≠ k := fun h => hik (Subtype.ext h)
    beta_reduce at hr1 aux_sym_4352
    obtain ⟨H, h_step_8519, h_step_29811⟩ := mvpoly_aeval_ne_zero_lem_22 _ _ hr1
    rw [h_step_36891, h_step_36891] at h_step_29811
    obtain ⟨H', aux_sym_2871, h_step_54944⟩ := mvpoly_aeval_ne_zero_of_alg_hom_lem_2 c0 hc0 _ _ H h_step_8519 h_step_29811
    rw [mvpoly_localization_iff_lem_3] at h_step_54944
    obtain ⟨G, h_step_41509, h_step_23409⟩ := mvpoly_aeval_ne_zero_lem_22 _ _ aux_sym_4352
    rw [hxx, hxx, mvpoly_localization_iff_lem_3] at h_step_23409
    obtain ⟨N, -, hN⟩ := aux_sym_9572 (Z i) (Z k) (Z i).2 (Z k).2 (hz i) (hz k)
      (h_step_18144 i (Finset.disjoint_left.1 h_step_15187 i.2)) (h_step_18144 k (Finset.disjoint_left.1 h_step_15187 k.2))
      H' G aux_sym_2871 h_step_41509 h_step_54944 (fun s => by rw [aux_sym_5944, aux_sym_5944, ← h_step_55576, ← h_step_55576]; exact h_step_23409 s)
    refine h_step_38512 i i.2 k k.2 hik' N (mem_of_complex_continuous_lem_2 h_step_34922 N _ _
      (continuous_of_complex_lem_46 hJ1 _ (h_step_19002 i).1 (fun t ht => aux_sym_6739 t ht i))
      (continuous_of_complex_lem_46 hJ1 _ (h_step_19002 k).1 (fun t ht => aux_sym_6739 t ht k)) (fun t ht => ?_))
    have h5 := hN ⟨t, ht⟩
    rw [aux_sym_5944, aux_sym_5944] at h5
    exact h5

theorem aux_decl_1002 (h_step_54561 : aux_sym_2662.S.auxDef_4816) (h_step_33262 : aux_sym_2662.S.mvpolyAevalDef_45) (h_step_37009 : auxDef_8390) (h_step_54270 : aux_sym_9337) (h_step_34029 : derivationLocalizationAlgHomDef_3)
    (h_step_33072 : complexDef_37) (h_step_47396 : aux_sym_9861) (aux_sym_9572 : AuxNs475) (aux_sym_2979 : aux_sym_9099) (hJ1 : aux_sym_1422.P.aux_sym_6704) (h_step_34922 : aux_sym_1422.J.polyComplexDef_5)
    (h_step_54476 : aux_sym_1422.J.complexDef_284) : aux_sym_5953 := by
  intro h_step_38720 n K0 hFG T aux_sym_1951 a aux_sym_4881 g z aux_sym_8863 h_step_54327 h_step_35866 h_step_18726
  classical
  haveI : IsDomain aux_sym_10665 := h_step_37009
  haveI : FaithfulSMul ℂ (FractionRing aux_sym_10665) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (FractionRing aux_sym_10665)).2
      (algebraMap ℂ (FractionRing aux_sym_10665)).injective
  have h_step_46507 := h_step_35866
  obtain ⟨-, h_step_19002, hnc, aux_sym_2202, -⟩ := h_step_35866
  have aux_sym_6739 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((aux_sym_2202 t ht).2 i).1
  have hIoo : ∀ s : auxDef_1609, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  have h_step_41981 := IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665)
  let Z : Fin n → aux_sym_10665 := fun i => ⟨fun s => z s i, mem_of_complex_lem_178 _ (h_step_19002 i).2⟩
  have aux_sym_5944 : ∀ i s, (Z i : auxDef_1609 → ℂ) s = z s i := fun _ _ => rfl
  let aux_sym_3950 : Fin n → aux_sym_10665 := fun i => ⟨fun s => aux_sym_2662.aux_sym_5590 (z s i), mem_of_complex_lem_178 _ (fun t ht =>
    analytic_of_complex_lem_11 hJ1 _ t ((h_step_19002 i).2 t ht) (aux_sym_6739 t (Set.Ioo_subset_Icc_self ht) i))⟩
  have h_step_55576 : ∀ i s, (aux_sym_3950 i : auxDef_1609 → ℂ) s = aux_sym_2662.aux_sym_5590 (z s i) := fun _ _ => rfl
  let J : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
  have aux_sym_5952 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i := fun i => by simp [J]
  have h_step_9750 : J ≠ Finset.univ := by
    intro h
    obtain ⟨t, ht, aux_sym_8036⟩ := hnc
    apply aux_sym_8036
    funext i
    exact (aux_sym_5952 i).1 (h ▸ Finset.mem_univ i) t ht
  have h_step_6244 : ∀ i, i ∉ J → ∃ s s' : auxDef_1609, z s i ≠ z s' i := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [aux_sym_5952]
    exact eq_of_complex_continuous_lem_9 (h_step_19002 i).1 hc
  let aux_sym_3505 : Fin n → Fin n → Prop := fun i k =>
    ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, complexDef_349 N (aux_sym_2662.aux_sym_5590 (z t i)) (aux_sym_2662.aux_sym_5590 (z t k))
  obtain ⟨T1, h_step_10165, h_step_29198, h_step_6633⟩ := aux_lem_21106 (Finset.univ \ J) aux_sym_3505
    (fun i k ⟨N, h⟩ => ⟨N, fun t ht => h_step_54476 _ _ _ (h t ht)⟩)
    (fun i => (⟨1, fun t ht => of_complex_lem_142 (aux_sym_6739 t ht i)⟩ :
      ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, complexDef_349 N (aux_sym_2662.aux_sym_5590 (z t i)) (aux_sym_2662.aux_sym_5590 (z t i))))
  have h_step_15187 : Disjoint T1 J := by
    rw [Finset.disjoint_left]
    intro i hi h_step_1603
    exact (Finset.mem_sdiff.1 (h_step_10165 hi)).2 h_step_1603
  have h_step_9911 : T1.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
      by_contra h
      push_neg at h
      exact h_step_9750 (Finset.eq_univ_of_forall h)
    obtain ⟨k, hk, -⟩ := h_step_6633 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk⟩
  have h_step_38512 : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, complexDef_349 N (aux_sym_2662.aux_sym_5590 (z t i)) (aux_sym_2662.aux_sym_5590 (z t k)) :=
    fun i hi k hk hik N hN => h_step_29198 i hi k hk hik ⟨N, hN⟩
  have h_step_20283 := localization_alg_hom_le_of_mvpoly_lem_2 h_step_38720 h_step_34029 h_step_47396 aux_sym_9572 h_step_34922 hJ1 T aux_sym_1951 a aux_sym_4881 g z aux_sym_8863 h_step_54327 h_step_46507 J aux_sym_5952 T1 h_step_15187
    h_step_9911 h_step_38512 Z aux_sym_3950 aux_sym_5944 h_step_55576
  haveI : Countable (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) := of_intermediate_field_complex_lem K0 hFG aux_sym_8863 J
  obtain ⟨s0, hs0⟩ := aux_lem_9777 h_step_54270 (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) aux_sym_3950
  let x0 : Fin n → ℂ := fun i => aux_sym_2662.aux_sym_5590 (z s0 i)
  have hiff : ∀ p : MvPolynomial (Fin n) (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J), MvPolynomial.aeval x0 p = 0 ↔
      MvPolynomial.aeval (fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 i)) p = 0 := by
    intro p
    rw [mvpoly_alg_hom_eq_of_intermediate_field_lem_2, mvpoly_localization_iff_lem_2]
    constructor
    · intro h s
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact hs0 p h s
    · intro h
      have h1 := h s0
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at h1
      exact h1
  have h_step_41895 := h_step_33262 (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) ℂ (FractionRing aux_sym_10665) (Fin n) x0
    (fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 i)) hiff ↑T1
  have h_step_38241 := h_step_54561 (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) ℂ (FractionRing aux_sym_10665)
    ((fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 i)) '' ↑T1)
  obtain ⟨I', hI'⟩ :=
    ((AlgebraicIndependent.matroid (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) ℂ).comap x0).exists_isBasis' (↑T1 : Set (Fin n))
  obtain ⟨I, rfl⟩ : ∃ I : Finset (Fin n), (↑I : Set (Fin n)) = I' :=
    ⟨(Set.toFinite I').toFinset, Set.Finite.coe_toFinset _⟩
  have h_step_3919 : I ⊆ T1 := fun i hi => Finset.mem_coe.1 (hI'.subset (Finset.mem_coe.2 hi))
  have h_step_17777 : (I.card : ℕ∞) = aux_sym_2662.aux_sym_332 (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) (x0 '' ↑T1) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hI'.encard_eq_eRk, Matroid.eRk_comap]
    rfl
  have h_step_55010 : aux_sym_2662.aux_sym_332 ℂ ((fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 i)) '' ↑T1) ≤ (I.card : ℕ∞) :=
    h_step_38241.trans (h_step_41895.symm.trans h_step_17777.symm).le
  have hindep : AlgebraicIndependent (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) (fun i : I => x0 i) := by
    have h := hI'.indep
    rw [Matroid.comap_indep_iff] at h
    exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)
  have aux_sym_446 : ∀ k ∈ T1, x0 k ∈ (AlgebraicIndependent.matroid (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) ℂ).closure (x0 '' ↑I) := by
    intro k hk
    have h1 : (↑T1 : Set (Fin n)) ⊆
        ((AlgebraicIndependent.matroid (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) ℂ).comap x0).closure ↑I := by
      rw [hI'.closure_eq_closure]
      exact Matroid.subset_closure _ _ (by simp)
    have h := h1 (Finset.mem_coe.2 hk)
    rw [Matroid.comap_closure_eq] at h
    exact h
  have h_step_11975 : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hI0
    obtain ⟨k, hk⟩ := h_step_9911
    have h_step_27728 : k ∉ J := Finset.disjoint_left.1 h_step_15187 hk
    have h_step_13991 := (h_step_47396 (Z k : auxDef_1609 → ℂ) (Z k).2 (fun s => aux_sym_6739 s (hIoo s) k)).2.2.2.2.2
    obtain ⟨s, s', hss⟩ := h_step_13991 (h_step_6244 k h_step_27728)
    have aux_sym_6778 : Transcendental ℂ (aux_sym_3950 k) := h_step_33072 (aux_sym_3950 k) ⟨s, s', hss⟩
    have h_step_2570 : Transcendental ℂ (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 k)) :=
      (transcendental_algebraMap_iff h_step_41981).2 aux_sym_6778
    have hind : (AlgebraicIndependent.matroid ℂ (FractionRing aux_sym_10665)).Indep
        {algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 k)} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact algebraicIndependent_unique_type_iff.mpr h_step_2570
    have hsub : {algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 k)} ⊆
        (fun i => algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_3950 i)) '' ↑T1 :=
      Set.singleton_subset_iff.2 ⟨k, hk, rfl⟩
    have h1 := hind.encard_le_eRk_of_subset hsub
    rw [Set.encard_singleton] at h1
    have h2 : (1 : ℕ∞) ≤ (I.card : ℕ∞) := h1.trans h_step_55010
    rw [hI0] at h2
    exact absurd h2 (by simp)
  have h_step_25675 : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ intermediateFieldComplexFinsetDef K0 aux_sym_8863 J :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl hx))
  have h_step_44442 : ∀ i ∈ J, aux_sym_8863 i ∈ intermediateFieldComplexFinsetDef K0 aux_sym_8863 J := fun i hi =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, Finset.mem_coe.2 hi, rfl⟩)
  have h_step_47584 : ∀ i ∈ J, x0 i = aux_sym_8863 i := by
    intro i hi
    show aux_sym_2662.aux_sym_5590 (z s0 i) = aux_sym_8863 i
    rw [(aux_sym_5952 i).1 hi s0 (hIoo s0)]
    exact congrFun h_step_18726 i
  have halg : ∀ i, x0 i ∈ (AlgebraicIndependent.matroid (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) ℂ).closure (x0 '' ↑I) := by
    intro i
    by_cases h_step_1603 : i ∈ J
    · rw [aux_iff_lem_2051]
      have hmem : x0 i ∈ IntermediateField.adjoin (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) (x0 '' ↑I) := by
        rw [h_step_47584 i h_step_1603]
        exact IntermediateField.algebraMap_mem _ (⟨aux_sym_8863 i, h_step_44442 i h_step_1603⟩ : intermediateFieldComplexFinsetDef K0 aux_sym_8863 J)
      exact isAlgebraic_algebraMap
        (⟨x0 i, hmem⟩ : IntermediateField.adjoin (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) (x0 '' ↑I))
    · obtain ⟨k, hk, N, hN⟩ := h_step_6633 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h_step_1603⟩)
      have h1 : complexDef_349 N (x0 k) (x0 i) := h_step_54476 _ _ _ (hN s0 (hIoo s0))
      have h2 := intermediate_field_complex_lem (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) h_step_25675 _ _ (aux_sym_2979 N _ _ h1)
      have h3 : x0 i ∈ (AlgebraicIndependent.matroid (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) ℂ).closure {x0 k} :=
        (aux_iff_lem_2051 _ _).2 h2
      exact (AlgebraicIndependent.matroid (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) ℂ).closure_subset_closure_of_subset_closure
        (Set.singleton_subset_iff.2 (aux_sym_446 k hk)) h3
  have hF : ∀ F : MvPolynomial (Fin n) (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J),
      MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval aux_sym_8863 F = 0 := by
    intro F hF0
    have aux_sym_3246 := hs0 F hF0
    let y : ℝ → Fin n → ℂ := fun t i => aux_sym_2662.aux_sym_5590 (z t i)
    have hc : ContinuousOn y (Set.Icc 0 1) :=
      continuousOn_pi.2 (fun i => continuous_of_complex_lem_46 hJ1 _ (h_step_19002 i).1 (fun t ht => aux_sym_6739 t ht i))
    have he : (fun t => MvPolynomial.aeval (y t) F) =
        fun t => MvPolynomial.eval (y t) (MvPolynomial.map (algebraMap (intermediateFieldComplexFinsetDef K0 aux_sym_8863 J) ℂ) F) := by
      funext t
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    have hyc : ContinuousOn (fun t => MvPolynomial.aeval (y t) F) (Set.Icc 0 1) := by
      rw [he]
      exact (MvPolynomial.continuous_eval _).comp_continuousOn hc
    have h0 := eq_of_complex_continuous_lem_4 hyc continuousOn_const (fun t ht => aux_sym_3246 ⟨t, ht⟩) 0 ⟨le_rfl, zero_le_one⟩
    have hxm : aux_sym_8863 = y 0 := h_step_18726.symm
    exact (congrArg (fun v : Fin n → ℂ => MvPolynomial.aeval v F) hxm).trans h0
  refine ⟨J, T1, I, x0, aux_sym_5952, h_step_9750, h_step_15187, ?_, h_step_38512, h_step_3919, h_step_11975, ?_, (aux_sym_2202 s0 (hIoo s0)).1, h_step_47584,
    hindep, fun i => (aux_iff_lem_2051 _ _).1 (halg i), hF⟩
  · intro i hi
    obtain ⟨k, hk, N, hN⟩ := h_step_6633 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk, N, hN, hN s0 (hIoo s0)⟩
  · have h_step_1663 : ((J \ aux_sym_1951).image a) ⊆ T := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact (h_step_54327.2.2.2 j (Finset.mem_sdiff.1 hj).2).1
    have h_step_18364 := Finset.card_le_card h_step_1663
    have h1 := h_step_20283.trans (add_le_add le_rfl h_step_55010)
    norm_cast at h1
    omega

end

end aux_sym_2662.Z.IntermediateFieldDerivationNs15

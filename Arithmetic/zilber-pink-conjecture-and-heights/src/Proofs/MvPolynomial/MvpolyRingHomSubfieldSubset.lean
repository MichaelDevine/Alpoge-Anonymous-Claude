import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
import Proofs.Polynomial.PolyRingHomAlgHom2

set_option autoImplicit false

namespace aux_sym_9078.F

open MvPolynomial aux_sym_9078.PolyRingHomNs2

private theorem subset_of_complex_lem_6 {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') :
    mvpolyComplexCoeffDef_14 θ K ⊆ mvpolyComplexCoeffDef_14 θ K' := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

private theorem of_complex_lem_416 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : 𝓕 ⊆ 𝓕') {W : Set A}
    (hW : aux_sym_223 X 𝓕 W) : aux_sym_223 X 𝓕' W := by
  obtain ⟨T, hT, rfl⟩ := hW
  exact ⟨T, hT.trans h, rfl⟩

private theorem subset_of_complex_lem_7 {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (h : aux_sym_223 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem eq_of_subfield_complex_lem_3 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (E : Subfield ℂ) {V : Set A}
    (hV : aux_sym_223 X (mvpolyComplexCoeffDef_14 θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) (t : Fin w → ℂ)
    (ht : ∀ i, t i ∈ E) : aux_sym_223 X (mvpolyComplexCoeffDef_14 θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨T ∪ Set.range (fun i τ => eval (θ τ) (MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀)), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hT hf
    · refine ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
        fun m => ?_, rfl⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    constructor
    · rintro ⟨⟨hX, hf⟩, hj⟩
      refine ⟨hX, ?_⟩
      rintro f (h_step_48527 | ⟨i, rfl⟩)
      · exact hf f h_step_48527
      · simp [hj i]
    · rintro ⟨hX, hf⟩
      refine ⟨⟨hX, fun f h_step_48527 => hf f (Or.inl h_step_48527)⟩, fun i => ?_⟩
      have h := hf _ (Or.inr ⟨i, rfl⟩)
      simpa [sub_eq_zero] using h

end aux_sym_9078.F

open aux_sym_9078.F aux_sym_9078.PolyRingHomNs2 in
theorem aux_sym_9078.F.aux_lem_12840 : aux_sym_9078.F.auxDef_11238 → aux_sym_9078.F.ringHomSubfieldComplexDef_3 → aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.F.aux_sym_3199 → aux_sym_9078.F.aux_sym_7320 → aux_sym_9078.F.aux_sym_2948 → aux_sym_9078.F.aux_sym_2651 → aux_sym_9078.F.aux_sym_9809 → aux_sym_9078.F.auxDef_1729 := by
  intro h_step_8643 h_step_257 hN1 _ _ h_step_11496 h_step_2971 hP2 h_step_9506 h_step_20804 h_step_25930 h_step_15482 A κ _ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hSp h_step_37224 h_step_27016 V hV
  classical
  have hN := hN1 A X (aux_sym_4243 θ) (h_step_11496 A κ X θ 𝒯 hM).1
  have h_step_11204 : mvpolyComplexCoeffDef_7 θ aux_sym_4014 X := (hSp.sub X hSp.top).2
  obtain ⟨s, h_step_7101⟩ := ((h_step_2971 A κ X θ).1 V hV.1).1
  set E₀ : Subfield ℂ := Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ) with h_step_35869
  have : Countable E₀ := subfield_complex_of_finset_lem _
  set K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield with h_step_23840
  have hKc : Countable K := complex_of_subfield_lem_5 E₀
  have h_step_53887 : IsAlgClosed K := complex_of_subfield_lem E₀
  have h_step_44380 : ∀ k ∈ K, IsAlgebraic E₀ k := fun k hk => mem_algebraicClosure_iff.1 hk
  have h_step_5521 : (E₀ : Set ℂ) ⊆ K := fun x hx =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E₀))
  have h_step_5663 : (Subfield.closure (s : Set ℂ) : Set ℂ) ⊆ E₀ :=
    Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have h_step_21185 : ζ ∈ K := h_step_5521 (Subfield.subset_closure (by simp))
  have h_step_25150 : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ ζ = ζ := fun σ h => h ζ h_step_21185
  have hVK : aux_sym_223 X (mvpolyComplexCoeffDef_14 θ K) V := of_complex_lem_416 (subset_of_complex_lem_6 θ (h_step_5663.trans h_step_5521)) h_step_7101
  have h_step_50806 : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  have h_step_23769 := fun p hp => (h_step_9506 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hSp).2.1 K h_step_53887 p hp
  have h_step_36790 := (hP2 A κ X θ 𝒯 hM).2 h_step_11204 K h_step_53887
  have h_step_31246 : ∀ p ∈ X, p ∈ aux_decl_367 X θ K p := fun p hp => ⟨hp, fun _ _ h => h⟩
  have h_step_30044 : ∀ p ∈ V, aux_decl_367 X θ K p ⊆ V := by
    intro p hp τ hτ
    obtain ⟨T, hT, h_step_43910⟩ := hVK
    rw [h_step_43910] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have hloc : ∀ W, auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V W → ∃ p ∈ W, aux_decl_367 X θ K p = W := by
    intro W hW
    obtain ⟨p, hpW, h_step_44610⟩ := (hP2 A κ X θ 𝒯 hM).1 W K hW.1 h_step_50806
    have hpX : p ∈ X := subset_of_complex_lem_7 hW.1.1 hpW
    refine ⟨p, hpW, ?_⟩
    by_contra aux_sym_8036
    have hlt : W ⊂ aux_decl_367 X θ K p := lt_of_le_of_ne h_step_44610 (Ne.symm aux_sym_8036)
    have h1 := hW.2.2 _ (h_step_36790 p hpX).1 hlt (h_step_30044 p (hW.2.1 hpW))
    have h2 := (h_step_23769 p hpX).2 W hpW h_step_44610
    have h3 := (h_step_23769 p hpX).2 _ (h_step_31246 p hpX) subset_rfl
    have h4 := (hN.2.2.2.2 W hW.1).2 _ (h_step_36790 p hpX).1 hlt
    rw [h2, h3] at h1
    omega
  choose tt h_step_36891 using (h_step_8643 K hKc).2
  let aux_sym_991 : ℕ → Subfield ℂ := fun w =>
    Subfield.closure ((insert ζ s ∪ Finset.univ.image (tt w) : Finset ℂ) : Set ℂ)
  have h_step_47684 : ∀ w, E₀ ≤ aux_sym_991 w := fun w =>
    Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have h_step_27775 : ∀ w i, tt w i ∈ aux_sym_991 w := fun w i => Subfield.subset_closure (by simp)
  let aux_sym_7438 : (w : ℕ) → κ → (Fin w → κ) → Set A := fun w c₀ j =>
    {τ ∈ V | ∀ i, θ τ (j i) = tt w i * θ τ c₀}
  let Fs : (w : ℕ) → κ → (Fin w → κ) → Set (Set A) := fun w c₀ j =>
    {S | ∃ p ∈ aux_sym_7438 w c₀ j, (∀ c₀ c, IsAlgebraic (aux_sym_991 w) (aux_sym_138 θ c₀ p c)) ∧
      ¬ AuxNs156 X θ sp (aux_sym_7438 w c₀ j) p ∧ S = sp p}
  let 𝒬 : Set (Set A) := ⋃ w ∈ Set.Iic (dim X (aux_sym_4243 θ) X), ⋃ c₀ : κ, ⋃ j : Fin w → κ,
    ⋃ S ∈ Fs w c₀ j, {Y | Maximal (fun Y => auxDef_14139 X (aux_sym_4243 θ) Y ∧ Y ⊆ V ∩ S) Y}
  have hfin : 𝒬.Finite := by
    refine (Set.finite_Iic _).biUnion fun w _ => ?_
    refine Set.finite_iUnion fun c₀ => Set.finite_iUnion fun j => ?_
    refine Set.Finite.biUnion ?_ fun S hS => ?_
    · exact h_step_25930 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hSp h_step_27016 (aux_sym_991 w) (subfield_complex_of_finset_lem _)
        (Subfield.subset_closure (by simp)) (h_step_20804 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hSp h_step_37224 _) (aux_sym_7438 w c₀ j)
        (eq_of_subfield_complex_lem_3 X θ (aux_sym_991 w) (of_complex_lem_416 (subset_of_complex_lem_6 θ (h_step_5663.trans (h_step_47684 w))) h_step_7101) c₀ j
          (tt w) (h_step_27775 w))
    · obtain ⟨p, hp, -, -, rfl⟩ := hS
      have hpX : p ∈ X := subset_of_complex_lem_7 hV.1 hp.1
      exact (hN.2.1 _ (hN.1 _ _ hV.1 (hSp.sub _ (hSp.least p hpX).1.1).1.1)).1
  refine hfin.subset fun W hW => ?_
  obtain ⟨p, hpW, h_step_50553⟩ := hloc W hW
  have hpX : p ∈ X := subset_of_complex_lem_7 hW.1.1 hpW
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hpX (funext fun c => not_not.1 fun hc => h ⟨c, hc⟩)
  obtain ⟨j, hj⟩ := ((h_step_36790 p hpX).2 c₀ hc₀).2 (dim X (aux_sym_4243 θ) W) |>.1 (by rw [h_step_50553])
  obtain ⟨σ, h_step_45491, h_step_44830⟩ := (h_step_257 K hKc).1 _ (aux_sym_138 θ c₀ p ∘ j) (tt _) hj (h_step_36891 _)
  obtain ⟨p', hconj, -⟩ := hSp.aux_sym_7594 σ (h_step_25150 σ h_step_45491) p hpX
  have h_step_26487 : p' ∈ X := hconj.2.1
  obtain ⟨a, ha, aux_sym_5649⟩ := hconj.2.2
  have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun aux_sym_5649 c
  have h_step_37913 : θ p' c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc₀)
  have aux_sym_8683 : ∀ c, aux_sym_138 θ c₀ p' c = σ (aux_sym_138 θ c₀ p c) := fun c => by
    simp only [aux_sym_138, hθ, map_div₀]
    exact mul_div_mul_left _ _ ha
  have hti : ∀ i, aux_sym_138 θ c₀ p' (j i) = tt (dim X (aux_sym_4243 θ) W) i := fun i => by
    rw [aux_sym_8683]; exact h_step_44830 i
  have h_step_1403 : aux_decl_367 X θ K p' = W := by
    rw [((h_step_9506 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hSp).2.2 σ (h_step_25150 σ h_step_45491)).2 p p' hconj |>.2 K h_step_45491 |>.1, h_step_50553]
  have h_step_145 : p' ∈ W := h_step_1403 ▸ h_step_31246 p' h_step_26487
  have h_step_40805 : ∀ W' : Set A, aux_decl_367 X θ K p' = W' → auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V W' →
      ∀ j' : Fin (dim X (aux_sym_4243 θ) W') → κ, AlgebraicIndependent K (aux_sym_138 θ c₀ p' ∘ j') →
      ¬ AuxNs156 X θ sp {τ ∈ V | ∀ i, θ τ (j' i) = aux_sym_138 θ c₀ p' (j' i) * θ τ c₀} p' := by
    rintro W' rfl h_step_45595 j' hj'
    exact h_step_15482 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hSp K hKc h_step_53887 V hVK p' h_step_26487 h_step_45595 c₀ j' h_step_37913 hj'
  have hind : AlgebraicIndependent K (aux_sym_138 θ c₀ p' ∘ j) := by
    have : aux_sym_138 θ c₀ p' ∘ j = tt _ := funext hti
    rw [this]; exact h_step_36891 _
  have hnj := h_step_40805 W h_step_1403 hW j hind
  simp only [hti] at hnj
  have h_step_20269 : ∀ c, aux_sym_138 θ c₀ p' c ∈ algebraicClosure (aux_sym_991 (dim X (aux_sym_4243 θ) W)) ℂ := by
    intro c
    refine complex_mem_of_subfield_lem (tt _)
      (fun k hk => aux_lem_18188 (h_step_47684 _) (h_step_44380 k hk)) (h_step_27775 _) (h_step_36891 _) _ fun hi => ?_
    have hle := ((h_step_36790 p' h_step_26487).2 c₀ h_step_37913).2 (dim X (aux_sym_4243 θ) W + 1) |>.2
      ⟨Fin.cons c j, by rw [Fin.comp_cons, show aux_sym_138 θ c₀ p' ∘ j = tt _ from funext hti]; exact hi⟩
    rw [h_step_1403] at hle
    omega
  have halg : ∀ c₁ c, IsAlgebraic (aux_sym_991 (dim X (aux_sym_4243 θ) W)) (aux_sym_138 θ c₁ p' c) := by
    intro c₁ c
    have : aux_sym_138 θ c₁ p' c = aux_sym_138 θ c₀ p' c / aux_sym_138 θ c₀ p' c₁ :=
      (div_div_div_cancel_right₀ h_step_37913 _ _).symm
    rw [this]
    exact mem_algebraicClosure_iff.1 (div_mem (h_step_20269 c) (h_step_20269 c₁))
  have h_step_17958 : p' ∈ aux_sym_7438 (dim X (aux_sym_4243 θ) W) c₀ j := by
    refine ⟨hW.2.1 h_step_145, fun i => ?_⟩
    rw [← hti i]
    exact (div_mul_cancel₀ _ h_step_37913).symm
  have h_step_34360 : sp p' ∈ Fs (dim X (aux_sym_4243 θ) W) c₀ j := ⟨p', h_step_17958, halg, hnj, rfl⟩
  have h_step_18403 : W ⊆ sp p' := by rw [← h_step_1403]; exact (h_step_23769 p' h_step_26487).1
  have h_step_17207 := (h_step_23769 p' h_step_26487).2 W h_step_145 (by rw [h_step_1403])
  have hmax : Maximal (fun Y => auxDef_14139 X (aux_sym_4243 θ) Y ∧ Y ⊆ V ∩ sp p') W := by
    refine ⟨⟨hW.1, Set.subset_inter hW.2.1 h_step_18403⟩, fun Y hY hWY => ?_⟩
    by_contra hYW
    have hlt : W ⊂ Y := lt_of_le_of_ne hWY (fun h => hYW (h ▸ le_rfl))
    have h1 := hW.2.2 Y hY.1 hlt (hY.2.trans Set.inter_subset_left)
    have h2 : sInf {n | ∃ S, aux_sym_1043 S ∧ Y ⊆ S ∧ dim X (aux_sym_4243 θ) S = n} ≤ dim X (aux_sym_4243 θ) (sp p') :=
      Nat.sInf_le ⟨sp p', (hSp.least p' h_step_26487).1.1, hY.2.trans Set.inter_subset_right, rfl⟩
    have h4 := (hN.2.2.2.2 W hW.1).2 Y hY.1 hlt
    rw [h_step_17207] at h1
    unfold aux_sym_3781 at h1
    omega
  have h_step_37863 : dim X (aux_sym_4243 θ) W ≤ dim X (aux_sym_4243 θ) X := hN.2.2.2.1 W X (subset_of_complex_lem_7 hW.1.1)
  exact Set.mem_biUnion (x := dim X (aux_sym_4243 θ) W) h_step_37863
    (Set.mem_iUnion.2 ⟨c₀, Set.mem_iUnion.2 ⟨j, Set.mem_biUnion h_step_34360 hmax⟩⟩)

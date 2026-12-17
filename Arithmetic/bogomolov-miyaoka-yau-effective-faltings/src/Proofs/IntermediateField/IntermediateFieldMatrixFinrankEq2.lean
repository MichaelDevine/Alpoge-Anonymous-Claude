import Proofs.IntermediateField.IntermediateFieldMatrixNnrealEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem Sub.lift (C : Sub Ω x) (T : aux_sym_10109 K) (h : ∀ a ∈ T.1, ∃ a', algebraMap C.F K a' = a) :
    ∃ s : T.1 → C.F, (∀ e, algebraMap C.F K (s e) = e) ∧ Finset.univ.image (algebraMap C.F K ∘ s) = T.1 ∧ s ≠ 0 ∧
      aux_sym_205 (algebraMap C.F K ∘ s) = Finsupp.single T 1 := by
  choose s hs using h
  obtain ⟨a, ha, h0⟩ := T.2
  have h1 : Finset.univ.image (algebraMap C.F K ∘ fun e : T.1 => s e.1 e.2) = T.1 := by
    ext a
    simp [hs]
  have h2 : (fun e : T.1 => s e.1 e.2) ≠ 0 := Function.ne_iff.2 ⟨⟨a, ha⟩, fun h => h0 (by
    rw [← hs a ha, h]; simp)⟩
  obtain ⟨T', e1, e2⟩ := aux_lem_29859 (ne_zero_of_ring_hom_lem_4 (algebraMap C.F K) h2)
  exact ⟨_, fun e => hs e.1 e.2, h1, h2, by rw [e2, Subtype.ext (e1.trans h1)]⟩

theorem Sub.aux_eq_lem_109 {C C₁ C₂ : Sub Ω x} {j₁ : C₁.F →ₐ[Ω] C.F} {j₂ : C₂.F →ₐ[Ω] C.F}
    (h₁ : ∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) (h₂ : ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s₁ : ι → C₁.F} {s₂ : κ → C₂.F}
    (h : Finset.univ.image (algebraMap C₁.F K ∘ s₁) = Finset.univ.image (algebraMap C₂.F K ∘ s₂)) :
    Set.range (j₁ ∘ s₁) = Set.range (j₂ ∘ s₂) := by
  ext a
  have := Finset.ext_iff.1 h (algebraMap C.F K a)
  simpa [← h₁, ← h₂] using this

theorem AuxNs9.up (hP : AuxNs1492) (hG : AuxNs1889) (hI : Indep) (hE : AuxNs289) (ht : AuxNs311 L t) {C C' : Sub Ω x}
    (hy : Transcendental Ω C.y) {j : C.F →ₐ[Ω] C'.F} (hj : ∀ a, algebraMap C'.F K (j a) = algebraMap C.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → C.F} {s' : κ → C.F} {Φ Φ' σ τ} (h1 : AuxNs295 Φ s) (h2 : AuxNs295 Φ s')
    (h3 : AuxNs295 Φ' (j ∘ s)) (h4 : AuxNs295 Φ' (j ∘ s')) (hσ : aux_sym_8606 L t Φ s σ) (hτ : aux_sym_8606 L t Φ' (j ∘ s) τ) :
    finrank Ω⟮C.y⟯ C.F * aux_sym_373 L t (j ∘ s') (j ∘ s) τ = finrank Ω⟮C'.y⟯ C'.F * aux_sym_373 L t s' s σ := by
  have := ht.aux_lem_595
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := hG L Ω _ t ht ι s h1.1 Φ ∅ h1
  obtain ⟨Z', h_step_51088, h_step_1699⟩ := hG L Ω _ t ht ι _ h3.1 Φ' ∅ h3
  obtain ⟨l, hl⟩ := hP L ι (Z ∪ Z') (by simp [aux_sym_7014, h_step_51088])
  have a := (aux_sym_619 l fun z hz => hl z (Finset.mem_union_left _ hz)).1
  have a' := (h_step_1699 l fun z hz => hl z (Finset.mem_union_right _ hz)).1
  obtain ⟨d, -, d1, d2⟩ := hE L Ω _ t ht _ j C.y hy
  rw [show j C.y = C'.y from (algebraMap C'.F K).injective (by rw [hj, C.hy, C'.hy])] at d1
  rw [(hI L Ω _ t ht ι s h1.1 κ s' Φ Φ σ _ h1 h2 h1 h2 hσ).2 a,
    (hI L Ω _ t ht ι _ h3.1 κ _ Φ' Φ' τ _ h3 h4 h3 h4 hτ).2 a',
    show aux_decl_730 Ω (j ∘ s) l = j (aux_decl_730 Ω s l) by simp [aux_decl_730], (d2 ι s h1.1).2 κ s' _ h2.1 a.1, d1]
  push_cast
  ring

theorem aux_sym_7627 : auxDef_10374 := by
  intro hF hP hG hI hE aux_sym_5952 L Ω K _ _ _ _ _ t x ht hx T' T
  obtain ⟨⟨C₁⟩, aux_sym_4350, aux_sym_725⟩ := aux_sym_5952 Ω K x hx
  obtain ⟨C₀, -, -, hT, -⟩ := aux_sym_725 C₁ C₁ (T.1 ∪ T'.1)
  obtain ⟨s₀, -, a1, a2, -⟩ := C₀.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
  obtain ⟨s₀', -, aux_sym_8407, aux_sym_6691, -⟩ := C₀.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
  obtain ⟨Φ₀, c1, c2⟩ := aux_exists_lem_14 a2 aux_sym_6691
  obtain ⟨σ₀, h_step_36334, -⟩ := aux_sym_3478 hP hG ht c1 ∅
  refine ⟨aux_sym_373 L t s₀' s₀ σ₀ / finrank Ω⟮C₀.y⟯ C₀.F, fun C ι κ _ _ s s' Φ σ e e' h1 h2 hσ => ?_⟩
  obtain ⟨C', j₀, j, -, aux_sym_1391, hj⟩ := aux_sym_725 C₀ C ∅
  obtain ⟨Φ', h3, h4⟩ := aux_exists_lem_14 (ne_zero_of_ring_hom_lem_4 (j : C.F →+* C'.F) h1.1) (ne_zero_of_ring_hom_lem_4 (j : C.F →+* C'.F) h2.1)
  obtain ⟨τ, hτ, -⟩ := aux_sym_3478 hP hG ht h3 ∅
  obtain ⟨p1, -, aux_sym_838, aux_sym_2364⟩ := (hF L Ω _ t ht ι _ h3.1).2.2.2.2 _ (j₀ ∘ s₀) (Sub.aux_eq_lem_109 aux_sym_1391 hj (a1.trans e.symm))
  obtain ⟨aux_sym_1323, aux_sym_1492, -, aux_sym_9620⟩ := (hF L Ω _ t ht κ _ h4.1).2.2.2.2 _ (j₀ ∘ s₀') (Sub.aux_eq_lem_109 aux_sym_1391 hj (aux_sym_8407.trans e'.symm))
  have u := AuxNs9.up hP hG hI hE ht (aux_sym_4350 C).1 hj h1 h2 h3 h4 hσ hτ
  have u₀ := AuxNs9.up hP hG hI hE ht (aux_sym_4350 C₀).1 aux_sym_1391 c1 c2 ((aux_sym_2364 _).1 h3) ((aux_sym_9620 _).1 h4) h_step_36334 ((aux_sym_2364 _).2 _ hτ)
  have e : aux_sym_373 L t (j₀ ∘ s₀') (j₀ ∘ s₀) τ = aux_sym_373 L t (j ∘ s') (j ∘ s) τ := by
    simp only [aux_sym_373, aux_sym_1389, p1, aux_sym_838, aux_sym_1323, aux_sym_1492]
    rfl
  have n₀ : (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (aux_sym_4350 C₀).2.ne'
  have n' : (finrank Ω⟮C'.y⟯ C'.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (aux_sym_4350 C').2.ne'
  rw [e] at u₀
  rw [← mul_div_assoc, div_eq_iff n₀]
  apply mul_left_cancel₀ n'
  linear_combination (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) * u - (finrank Ω⟮C.y⟯ C.F : ℝ) * u₀

theorem aux_sym_1702 : auxDef_4385 := by
  intro hP hG hI aux_sym_5952 L Ω K _ _ _ _ _ t x ht hx B hB D D'
  obtain ⟨⟨C₁⟩, aux_sym_4350, aux_sym_725⟩ := aux_sym_5952 Ω K x hx
  have key : B = B.flip := by
    ext T' T
    obtain ⟨C, -, -, hT, -⟩ := aux_sym_725 C₁ C₁ (T.1 ∪ T'.1)
    obtain ⟨s, -, a1, a2, -⟩ := C.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
    obtain ⟨s', -, aux_sym_8407, aux_sym_6691, -⟩ := C.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
    obtain ⟨Φ, c1, c2⟩ := aux_exists_lem_14 a2 aux_sym_6691
    obtain ⟨σ, hσ, -⟩ := aux_sym_3478 hP hG ht c1 ∅
    obtain ⟨σ', hσ', -⟩ := aux_sym_3478 hP hG ht c2 ∅
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (aux_sym_4350 C).2.ne') ((hB T' T C _ _ s s' Φ σ a1 aux_sym_8407 c1 c2 hσ).trans
      (((hI L Ω _ t ht _ s a2 _ s' Φ Φ σ σ' c1 c2 c1 c2 hσ).1 hσ').trans
        (hB T T' C _ _ s' s Φ σ' aux_sym_8407 a1 c2 c1 hσ').symm))
  exact LinearMap.congr_fun (LinearMap.congr_fun key D) D'

theorem aux_sym_9601 : auxDef_871 := by
  intro k l hF hP hG L Ω K _ _ _ _ _ t x ht hx B hB C ι _ s hs
  have hC := k.aux_sym_5632
  have h0 : (![1, algebraMap Ω C.F t] : Fin 2 → C.F) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  obtain ⟨Φ, c1, c2⟩ := aux_exists_lem_14 hs h0
  obtain ⟨σ, hσ, -⟩ := aux_sym_3478 hP hG ht c1 ∅
  have e := hB.aux_sym_373 C c1 c2 hσ
  rw [show algebraMap C.F K ∘ ![1, algebraMap Ω C.F t] = ![1, algebraMap Ω K t] by
    ext i; fin_cases i <;> simp [← IsScalarTower.algebraMap_apply]] at e
  have f1 := (hF L Ω _ t ht _ _ h0).1
  have hl : ∀ P : aux_sym_9762 Ω C.F, low ![1, algebraMap Ω C.F t] P = 0 := fun P => by
    obtain ⟨i, hi, h⟩ := (f1 P).2.2.1
    fin_cases i
    · exact h.symm.trans (P.aux_lem_603 hC.aux_sym_7194)
    · exact h.symm.trans (hC.fld_124 Ω _ P t (by simpa using hi))
  have hh : ∀ P : aux_sym_9762 Ω C.F, aux_decl_372 L ![1, algebraMap Ω C.F t] t P = 1 := fun P => by
    have : ∀ b : aux_sym_3292 L t, aux_decl_367 ![1, algebraMap Ω C.F t] P b.1 = max 1 (b.1 t) := fun b => by
      simp [aux_decl_367, hl, Finset.univ_fin2, P.aux_lem_319 hC, P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
    simp only [aux_decl_372, this, (l.fld_1828 L Ω t ht).2.1, neg_neg]
  have hz : aux_sym_6598 Ω ![1, algebraMap Ω C.F t] = 0 := Finsupp.ext fun P => by simp [(f1 P).1, hl]
  rw [aux_sym_347, e, ← ((hF L Ω _ t ht ι s hs).2.2.2.1 σ hσ.1).1]
  simp [aux_sym_373, hh, hz, AuxNs84.aux_sym_377, Finsupp.sum]

end aux_sym_5167.AuxNs6225.Inter

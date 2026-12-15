import Proofs.ArtinGalois.InterCoreArithmeticEventually

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem Sub.lift (C : Sub Ω x) (T : WittSubspaceNs1120 K) (h : ∀ a ∈ T.1, ∃ a', algebraMap C.F K a' = a) :
    ∃ s : T.1 → C.F, (∀ e, algebraMap C.F K (s e) = e) ∧ Finset.univ.image (algebraMap C.F K ∘ s) = T.1 ∧ s ≠ 0 ∧
      IsSubmoduleIffPred (algebraMap C.F K ∘ s) = Finsupp.single T 1 := by
  choose s hs using h
  obtain ⟨a, ha, h0⟩ := T.2
  have h1 : Finset.univ.image (algebraMap C.F K ∘ fun e : T.1 => s e.1 e.2) = T.1 := by
    ext a
    simp [hs]
  have h2 : (fun e : T.1 => s e.1 e.2) ≠ 0 := Function.ne_iff.2 ⟨⟨a, ha⟩, fun h => h0 (by
    rw [← hs a ha, h]; simp)⟩
  obtain ⟨T', e1, e2⟩ := tensor_liouville_eq_lem_860 (artin_galois_ne_zero_lem_140 (algebraMap C.F K) h2)
  exact ⟨_, fun e => hs e.1 e.2, h1, h2, by rw [e2, Subtype.ext (e1.trans h1)]⟩

theorem Sub.matrix_linear_eq_lem_82 {C C₁ C₂ : Sub Ω x} {j₁ : C₁.F →ₐ[Ω] C.F} {j₂ : C₂.F →ₐ[Ω] C.F}
    (h₁ : ∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) (h₂ : ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s₁ : ι → C₁.F} {s₂ : κ → C₂.F}
    (h : Finset.univ.image (algebraMap C₁.F K ∘ s₁) = Finset.univ.image (algebraMap C₂.F K ∘ s₂)) :
    Set.range (j₁ ∘ s₁) = Set.range (j₂ ∘ s₂) := by
  ext a
  have := Finset.ext_iff.1 h (algebraMap C.F K a)
  simpa [← h₁, ← h₂] using this

theorem WittSubspaceNs2.up (hP : WittSubspaceNs224) (hG : General) (hI : Indep) (hE : CoreArithmeticNs144) (ht : CoreArithmeticValuesNs L t) {C C' : Sub Ω x}
    (hy : Transcendental Ω C.y) {j : C.F →ₐ[Ω] C'.F} (hj : ∀ a, algebraMap C'.F K (j a) = algebraMap C.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → C.F} {s' : κ → C.F} {Φ Φ' σ τ} (h1 : CoreArithmeticNs150 Φ s) (h2 : CoreArithmeticNs150 Φ s')
    (h3 : CoreArithmeticNs150 Φ' (j ∘ s)) (h4 : CoreArithmeticNs150 Φ' (j ∘ s')) (hσ : CoreArithmeticNs3170 L t Φ s σ) (hτ : CoreArithmeticNs3170 L t Φ' (j ∘ s) τ) :
    finrank Ω⟮C.y⟯ C.F * abelian_heights_le_lem_14 L t (j ∘ s') (j ∘ s) τ = finrank Ω⟮C'.y⟯ C'.F * abelian_heights_le_lem_14 L t s' s σ := by
  have := ht.core_arithmetic_eq_lem_294
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hG L Ω _ t ht ι s h1.1 Φ ∅ h1
  obtain ⟨Z', h_eq_hyp_8918, h_step_hyp_1958⟩ := hG L Ω _ t ht ι _ h3.1 Φ' ∅ h3
  obtain ⟨l, hl⟩ := hP L ι (Z ∪ Z') (by simp [matrix_linear_mem_lem_1776, h_eq_hyp_8918])
  have a := (matrix_linear_ne_zero_lem_38 l fun z hz => hl z (Finset.mem_union_left _ hz)).1
  have a' := (h_step_hyp_1958 l fun z hz => hl z (Finset.mem_union_right _ hz)).1
  obtain ⟨d, -, d1, d2⟩ := hE L Ω _ t ht _ j C.y hy
  rw [show j C.y = C'.y from (algebraMap C'.F K).injective (by rw [hj, C.hy, C'.hy])] at d1
  rw [(hI L Ω _ t ht ι s h1.1 κ s' Φ Φ σ _ h1 h2 h1 h2 hσ).2 a,
    (hI L Ω _ t ht ι _ h3.1 κ _ Φ' Φ' τ _ h3 h4 h3 h4 hτ).2 a',
    show convex_measure_mem_of_norm_lem_2 Ω (j ∘ s) l = j (convex_measure_mem_of_norm_lem_2 Ω s l) by simp [convex_measure_mem_of_norm_lem_2], (d2 ι s h1.1).2 κ s' _ h2.1 a.1, d1]
  push_cast
  ring

theorem artin_galois_eq_lem_7162 : IsArtinGaloisEqPred1622 := by
  intro hF hP hG hI hE matrix_eq_zero_lem_168 L Ω K _ _ _ _ _ t x ht hx T' T
  obtain ⟨⟨C₁⟩, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := matrix_eq_zero_lem_168 Ω K x hx
  obtain ⟨C₀, -, -, hT, -⟩ := prop_fld_68 C₁ C₁ (T.1 ∪ T'.1)
  obtain ⟨s₀, -, a1, a2, -⟩ := C₀.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
  obtain ⟨s₀', -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := C₀.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
  obtain ⟨Φ₀, c1, c2⟩ := artin_galois_exists_lem_32 a2 polynomial_rings_eq_lem_4406
  obtain ⟨σ₀, h_step_hyp_41162, -⟩ := core_arithmetic_eventually_of_abs_lem hP hG ht c1 ∅
  refine ⟨abelian_heights_le_lem_14 L t s₀' s₀ σ₀ / finrank Ω⟮C₀.y⟯ C₀.F, fun C ι κ _ _ s s' Φ σ e e' h1 h2 hσ => ?_⟩
  obtain ⟨C', j₀, j, -, prop_fld_236, hj⟩ := prop_fld_68 C₀ C ∅
  obtain ⟨Φ', h3, h4⟩ := artin_galois_exists_lem_32 (artin_galois_ne_zero_lem_140 (j : C.F →+* C'.F) h1.1) (artin_galois_ne_zero_lem_140 (j : C.F →+* C'.F) h2.1)
  obtain ⟨τ, hτ, -⟩ := core_arithmetic_eventually_of_abs_lem hP hG ht h3 ∅
  obtain ⟨p1, -, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := (hF L Ω _ t ht ι _ h3.1).2.2.2.2 _ (j₀ ∘ s₀) (Sub.matrix_linear_eq_lem_82 prop_fld_236 hj (a1.trans e.symm))
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -, core_arithmetic_exists_lem_1208⟩ := (hF L Ω _ t ht κ _ h4.1).2.2.2.2 _ (j₀ ∘ s₀') (Sub.matrix_linear_eq_lem_82 prop_fld_236 hj (mvpoly_poly_eq_lem_1986.trans e'.symm))
  have u := WittSubspaceNs2.up hP hG hI hE ht (core_arithmetic_eq_lem_9840 C).1 hj h1 h2 h3 h4 hσ hτ
  have u₀ := WittSubspaceNs2.up hP hG hI hE ht (core_arithmetic_eq_lem_9840 C₀).1 prop_fld_236 c1 c2 ((matrix_linear_le_lem_512 _).1 h3) ((core_arithmetic_exists_lem_1208 _).1 h4) h_step_hyp_41162 ((matrix_linear_le_lem_512 _).2 _ hτ)
  have e : abelian_heights_le_lem_14 L t (j₀ ∘ s₀') (j₀ ∘ s₀) τ = abelian_heights_le_lem_14 L t (j ∘ s') (j ∘ s) τ := by
    simp only [abelian_heights_le_lem_14, polynomial_rings_eq_lem_776, p1, core_arithmetic_ne_zero_lem_70, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182]
    rfl
  have n₀ : (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (core_arithmetic_eq_lem_9840 C₀).2.ne'
  have n' : (finrank Ω⟮C'.y⟯ C'.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (core_arithmetic_eq_lem_9840 C').2.ne'
  rw [e] at u₀
  rw [← mul_div_assoc, div_eq_iff n₀]
  apply mul_left_cancel₀ n'
  linear_combination (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) * u - (finrank Ω⟮C.y⟯ C.F : ℝ) * u₀

theorem artin_galois_eq_lem_1412 : IsArtinGaloisEqPred712 := by
  intro hP hG hI matrix_eq_zero_lem_168 L Ω K _ _ _ _ _ t x ht hx B hB D D'
  obtain ⟨⟨C₁⟩, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := matrix_eq_zero_lem_168 Ω K x hx
  have key : B = B.flip := by
    ext T' T
    obtain ⟨C, -, -, hT, -⟩ := prop_fld_68 C₁ C₁ (T.1 ∪ T'.1)
    obtain ⟨s, -, a1, a2, -⟩ := C.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
    obtain ⟨s', -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := C.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
    obtain ⟨Φ, c1, c2⟩ := artin_galois_exists_lem_32 a2 polynomial_rings_eq_lem_4406
    obtain ⟨σ, hσ, -⟩ := core_arithmetic_eventually_of_abs_lem hP hG ht c1 ∅
    obtain ⟨σ', hσ', -⟩ := core_arithmetic_eventually_of_abs_lem hP hG ht c2 ∅
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (core_arithmetic_eq_lem_9840 C).2.ne') ((hB T' T C _ _ s s' Φ σ a1 mvpoly_poly_eq_lem_1986 c1 c2 hσ).trans
      (((hI L Ω _ t ht _ s a2 _ s' Φ Φ σ σ' c1 c2 c1 c2 hσ).1 hσ').trans
        (hB T T' C _ _ s' s Φ σ' mvpoly_poly_eq_lem_1986 a1 c2 c1 hσ').symm))
  exact LinearMap.congr_fun (LinearMap.congr_fun key D) D'

theorem artin_galois_eq_lem_9152 : IsArtinGaloisEqPred100 := by
  intro k l hF hP hG L Ω K _ _ _ _ _ t x ht hx B hB C ι _ s hs
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have h0 : (![1, algebraMap Ω C.F t] : Fin 2 → C.F) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  obtain ⟨Φ, c1, c2⟩ := artin_galois_exists_lem_32 hs h0
  obtain ⟨σ, hσ, -⟩ := core_arithmetic_eventually_of_abs_lem hP hG ht c1 ∅
  have e := hB.abelian_heights_le_lem_14 C c1 c2 hσ
  rw [show algebraMap C.F K ∘ ![1, algebraMap Ω C.F t] = ![1, algebraMap Ω K t] by
    ext i; fin_cases i <;> simp [← IsScalarTower.algebraMap_apply]] at e
  have f1 := (hF L Ω _ t ht _ _ h0).1
  have hl : ∀ P : Place Ω C.F, low ![1, algebraMap Ω C.F t] P = 0 := fun P => by
    obtain ⟨i, hi, h⟩ := (f1 P).2.2.1
    fin_cases i
    · exact h.symm.trans (P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308)
    · exact h.symm.trans (hC.val_fld_270 Ω _ P t (by simpa using hi))
  have hh : ∀ P : Place Ω C.F, affineHeight L ![1, algebraMap Ω C.F t] t P = 1 := fun P => by
    have : ∀ b : ArtinGaloisDefsNs6 L t, core_arithmetic_eq_lem_236 ![1, algebraMap Ω C.F t] P b.1 = max 1 (b.1 t) := fun b => by
      simp [core_arithmetic_eq_lem_236, hl, Finset.univ_fin2, P.tensor_liouville_eq_zero_lem_2 hC, P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
    simp only [affineHeight, this, (l.val_fld_4148 L Ω t ht).2.1, neg_neg]
  have hz : matrix_eq_of_mvpoly_poly_lem_14 Ω ![1, algebraMap Ω C.F t] = 0 := Finsupp.ext fun P => by simp [(f1 P).1, hl]
  rw [convex_measure_eq_lem_120, e, ← ((hF L Ω _ t ht ι s hs).2.2.2.1 σ hσ.1).1]
  simp [abelian_heights_le_lem_14, hh, hz, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum]

end Arithmetic2.Parshin.Inter

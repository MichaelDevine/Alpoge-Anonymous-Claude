import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

variable {α : Type*}

def IsAbsLtPred2 (E : List α) (j : ℕ) : List α :=
  match E[j]? with
  | some a => a :: E.eraseIdx j
  | none => E

theorem schemes_curves_prop_lem_928 (E : List α) (j : ℕ) (hj : j < E.length) :
    IsAbsLtPred2 E j = (E[j]'hj) :: E.eraseIdx j := by
  simp [IsAbsLtPred2, List.getElem?_eq_getElem hj]

theorem schemes_curves_eq_lem_110 (E : List α) (j : ℕ) (hj : j < E.length) :
    (IsAbsLtPred2 E j).length = E.length := by
  rw [schemes_curves_prop_lem_928 E j hj, List.length_cons,
    List.length_eraseIdx_add_one hj]

def absDef_62 (j : ℕ) : ℕ → ℕ
  | 0 => j
  | (i + 1) => if i < j then i else i + 1

theorem schemes_curves_lt_lem_128 (j : ℕ) : absDef_62 j 0 = j := rfl

theorem inj_lt_lem (j i : ℕ) : absDef_62 j (i + 1) = if i < j then i else i + 1 := rfl

theorem inj_abs_lt_lem_12 (j : ℕ) : Function.Injective (absDef_62 j) := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ i =>
      exfalso
      simp only [absDef_62] at hab
      split_ifs at hab <;> omega
  | succ i =>
    cases b with
    | zero =>
      exfalso
      simp only [absDef_62] at hab
      split_ifs at hab <;> omega
    | succ i' =>
      simp only [absDef_62] at hab
      split_ifs at hab <;> omega

theorem schemes_curves_lt_lem_154 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) : absDef_62 j i < E.length := by
  cases i with
  | zero => exact hj
  | succ n =>
    show (if n < j then n else n + 1) < E.length
    split <;> omega

theorem schemes_curves_eq_lem_812 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < (IsAbsLtPred2 E j).length) :
    (IsAbsLtPred2 E j)[i]'hi =
      E[absDef_62 j i]'(schemes_curves_lt_lem_154 E j hj i (by
        rw [schemes_curves_eq_lem_110 E j hj] at hi; exact hi)) := by
  have hi' : i < E.length := by rw [schemes_curves_eq_lem_110 E j hj] at hi; exact hi
  have hlt : absDef_62 j i < E.length := schemes_curves_lt_lem_154 E j hj i hi'
  have key : (IsAbsLtPred2 E j)[i]? = E[absDef_62 j i]? := by
    rw [schemes_curves_prop_lem_928 E j hj]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, schemes_curves_lt_lem_128, List.getElem?_eq_getElem hj]
    | succ m =>
      rw [List.getElem?_cons_succ, inj_lt_lem]
      by_cases hm : m < j
      · rw [if_pos hm]
        simp [List.getElem?_eraseIdx_of_lt, hm]
      · rw [if_neg hm]
        have hm' : j ≤ m := by omega
        simp [List.getElem?_eraseIdx_of_ge, hm']
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt] at key
  exact Option.some.inj key

def IsSchemesCurvesEqZeroPred (j : ℕ) (i : ℕ) : ℕ := if i = j then 0 else if i < j then i + 1 else i

theorem inj_eq_zero_lem_4 (j : ℕ) : IsSchemesCurvesEqZeroPred j j = 0 := by
  simp [IsSchemesCurvesEqZeroPred]

theorem inj_lt_lem_20 (j : ℕ) : Function.Injective (IsSchemesCurvesEqZeroPred j) := by
  intro a b hab
  simp only [IsSchemesCurvesEqZeroPred] at hab
  split_ifs at hab <;> omega

theorem schemes_curves_lt_lem_54 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ) (hi : i < E.length) :
    IsSchemesCurvesEqZeroPred j i < (IsAbsLtPred2 E j).length := by
  rw [schemes_curves_eq_lem_110 E j hj]
  show (if i = j then 0 else if i < j then i + 1 else i) < E.length
  split_ifs <;> omega

theorem schemes_curves_eq_lem_670 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) :
    E[i]'hi = (IsAbsLtPred2 E j)[IsSchemesCurvesEqZeroPred j i]'(schemes_curves_lt_lem_54 E j hj i hi) := by
  rcases lt_trichotomy i j with h | h | h
  · have hb : IsSchemesCurvesEqZeroPred j i = i + 1 := by
      simp only [IsSchemesCurvesEqZeroPred]
      split_ifs <;> omega
    simp [schemes_curves_prop_lem_928 E j hj, hb, List.getElem_eraseIdx_of_lt, h]
  · subst h
    simp only [schemes_curves_prop_lem_928 E _ hj, inj_eq_zero_lem_4, List.getElem_cons_zero]
  · have hb : IsSchemesCurvesEqZeroPred j i = i := by
      simp only [IsSchemesCurvesEqZeroPred]
      split_ifs <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hjk : j ≤ k := by omega
    simp [schemes_curves_prop_lem_928 E j hj, hb, List.getElem_eraseIdx_of_ge, hjk]

theorem schemes_curves_mem_lem_98 (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ IsAbsLtPred2 E j) : D ∈ E := by
  rw [schemes_curves_prop_lem_928 E j hj] at hD
  rcases List.mem_cons.mp hD with h1 | h2
  · subst h1
    simp
  · exact List.mem_of_mem_eraseIdx h2

private theorem schemes_curves_mem_lem_110 {β : Type*} (l : List β) (j : ℕ) (a : β)
    (ha : a ∈ l) : l[j]? = some a ∨ a ∈ l.eraseIdx j := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  exact (eq_or_ne i j).imp (fun h => by rw [← h]; exact hi)
    (fun h => List.mem_eraseIdx_iff_getElem?.2 ⟨i, h, hi⟩)

theorem schemes_curves_mem_lem_290 (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ E) : D ∈ IsAbsLtPred2 E j := by
  rw [schemes_curves_prop_lem_928 E j hj]
  rcases schemes_curves_mem_lem_110 E j D hD with h | h
  · rw [List.getElem?_eq_getElem hj] at h
    have h_zmod_eq_hyp_14 : (E[j]'hj) = D := Option.some.inj h
    rw [h_zmod_eq_hyp_14]
    exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr h)

theorem schemes_curves_prop_of_ideal_inj_lem_2 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (a : ℕ → Option (Fin m))
    (E E' : List X.IdealSheafData) (σ : ℕ → ℕ)
    (hinj : Function.Injective σ)
    (hlt : ∀ i, i < E'.length → σ i < E.length)
    (h_zmod_eq_hyp_14 : ∀ i, ∀ h : i < E'.length, (E'[i]'h) = E[σ i]'(hlt i h))
    (hainj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ i, ∀ h : i < E.length, a i = none → idealSchemeIdealDef_4 (E[i]'h) U = ⊤)
    (hsome : ∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      idealSchemeIdealDef_4 (E[i]'h) U = c.mvpolyPolyIdealDef_54 {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        (a ∘ σ) i = some t → (a ∘ σ) j = some t → i = j) ∧
      (∀ i, ∀ h : i < E'.length, (a ∘ σ) i = none → idealSchemeIdealDef_4 (E'[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E'.length, ∀ t : Fin m, (a ∘ σ) i = some t →
        idealSchemeIdealDef_4 (E'[i]'h) U = c.mvpolyPolyIdealDef_54 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t core_arithmetic_le_of_exp_norm_lem h_step_hyp_17044
    simp only [Function.comp_apply] at core_arithmetic_le_of_exp_norm_lem h_step_hyp_17044
    exact hinj (hainj (σ i) (hlt i hi) (σ j) (hlt j hj) t core_arithmetic_le_of_exp_norm_lem h_step_hyp_17044)
  · intro i h hn
    simp only [Function.comp_apply] at hn
    rw [h_zmod_eq_hyp_14 i h]
    exact hnone (σ i) (hlt i h) hn
  · intro i h t ht
    simp only [Function.comp_apply] at ht
    rw [h_zmod_eq_hyp_14 i h]
    exact hsome (σ i) (hlt i h) t ht

theorem schemes_curves_prop_of_ideal_scheme_lem_372 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : SchemesCurvesNs108 p E) :
    SchemesCurvesNs108 p (IsAbsLtPred2 E j) := by
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hE.1 D (schemes_curves_mem_lem_98 E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    have hlen : (IsAbsLtPred2 E j).length = E.length := schemes_curves_eq_lem_110 E j hj
    have hlt : ∀ i, i < (IsAbsLtPred2 E j).length → absDef_62 j i < E.length := by
      intro i hi
      refine schemes_curves_lt_lem_154 E j hj i ?_
      rw [hlen] at hi
      exact hi
    have h_zmod_eq_hyp_14 : ∀ i, ∀ h : i < (IsAbsLtPred2 E j).length,
        ((IsAbsLtPred2 E j)[i]'h) = E[absDef_62 j i]'(hlt i h) :=
      fun i h => schemes_curves_eq_lem_812 E j hj i h
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := schemes_curves_prop_of_ideal_inj_lem_2 c a E (IsAbsLtPred2 E j) (absDef_62 j)
      (inj_abs_lt_lem_12 j) hlt h_zmod_eq_hyp_14 h1 h2 h3
    exact ⟨U, hxU, m, c, a ∘ absDef_62 j, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_198 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : SchemesCurvesNs108 p (IsAbsLtPred2 E j)) :
    SchemesCurvesNs108 p E := by
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, matrix_linear_exists_lem_288⟩ := hE
  refine ⟨?_, ?_⟩
  · intro D hD
    exact polynomial_rings_eq_of_mvpoly_poly_lem_560 D (schemes_curves_mem_lem_290 E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := matrix_linear_exists_lem_288 x
    refine ⟨U, hxU, m, c, a ∘ IsSchemesCurvesEqZeroPred j, ?_, ?_, ?_⟩
    · intro i hi i' hi' t hti h_le_hyp_12980
      have hb := h1 (IsSchemesCurvesEqZeroPred j i) (schemes_curves_lt_lem_54 E j hj i hi) (IsSchemesCurvesEqZeroPred j i')
        (schemes_curves_lt_lem_54 E j hj i' hi') t hti h_le_hyp_12980
      exact inj_lt_lem_20 j hb
    · intro i hi hnone
      rw [schemes_curves_eq_lem_670 E j hj i hi]
      exact h2 (IsSchemesCurvesEqZeroPred j i) (schemes_curves_lt_lem_54 E j hj i hi) hnone
    · intro i hi t hsome
      rw [schemes_curves_eq_lem_670 E j hj i hi]
      exact h3 (IsSchemesCurvesEqZeroPred j i) (schemes_curves_lt_lem_54 E j hj i hi) t hsome

theorem schemes_curves_prop_of_ideal_scheme_lem_238 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) :
    SchemesCurvesBaseNs2 p Z (IsAbsLtPred2 E j) := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, hZU⟩ := IsConvexMeasureExistsPred82 x hx
  have hlt : ∀ i, i < (IsAbsLtPred2 E j).length → absDef_62 j i < E.length := by
    intro i hi
    rw [schemes_curves_eq_lem_110 E j hj] at hi
    exact schemes_curves_lt_lem_154 E j hj i hi
  have h_zmod_eq_hyp_14 : ∀ i, ∀ h : i < (IsAbsLtPred2 E j).length,
      ((IsAbsLtPred2 E j)[i]'h) = E[absDef_62 j i]'(hlt i h) := by
    intro i h
    exact schemes_curves_eq_lem_812 E j hj i h
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ :=
    schemes_curves_prop_of_ideal_inj_lem_2 c a E (IsAbsLtPred2 E j) (absDef_62 j) (inj_abs_lt_lem_12 j)
      hlt h_zmod_eq_hyp_14 h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ absDef_62 j, S, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, hZU⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_548 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z (IsAbsLtPred2 E j)) :
    SchemesCurvesBaseNs2 p Z E := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := IsConvexMeasureExistsPred82 x hx
  have hlt : ∀ i, i < E.length → IsSchemesCurvesEqZeroPred j i < (IsAbsLtPred2 E j).length :=
    fun i hi => schemes_curves_lt_lem_54 E j hj i hi
  have h_zmod_eq_hyp_14 : ∀ i, ∀ h : i < E.length,
      (E[i]'h) = (IsAbsLtPred2 E j)[IsSchemesCurvesEqZeroPred j i]'(hlt i h) :=
    fun i h => schemes_curves_eq_lem_670 E j hj i h
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := schemes_curves_prop_of_ideal_inj_lem_2 c a (IsAbsLtPred2 E j) E (IsSchemesCurvesEqZeroPred j)
    (inj_lt_lem_20 j) hlt h_zmod_eq_hyp_14 h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ IsSchemesCurvesEqZeroPred j, S, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, h4⟩

end SchemesCurvesNs936

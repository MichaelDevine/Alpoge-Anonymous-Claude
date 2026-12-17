import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

variable {α : Type*}

def listDef_2 (E : List α) (j : ℕ) : List α :=
  match E[j]? with
  | some a => a :: E.eraseIdx j
  | none => E

theorem eq_of_list_lem_90 (E : List α) (j : ℕ) (hj : j < E.length) :
    listDef_2 E j = (E[j]'hj) :: E.eraseIdx j := by
  simp [listDef_2, List.getElem?_eq_getElem hj]

theorem eq_of_list_lem_5 (E : List α) (j : ℕ) (hj : j < E.length) :
    (listDef_2 E j).length = E.length := by
  rw [eq_of_list_lem_90 E j hj, List.length_cons,
    List.length_eraseIdx_add_one hj]

def auxDef_1031 (j : ℕ) : ℕ → ℕ
  | 0 => j
  | (i + 1) => if i < j then i else i + 1

theorem aux_eq_lem_13483 (j : ℕ) : auxDef_1031 j 0 = j := rfl

theorem aux_lt_lem_60 (j i : ℕ) : auxDef_1031 j (i + 1) = if i < j then i else i + 1 := rfl

theorem aux_injective_lem_227 (j : ℕ) : Function.Injective (auxDef_1031 j) := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ i =>
      exfalso
      simp only [auxDef_1031] at hab
      split_ifs at hab <;> omega
  | succ i =>
    cases b with
    | zero =>
      exfalso
      simp only [auxDef_1031] at hab
      split_ifs at hab <;> omega
    | succ i' =>
      simp only [auxDef_1031] at hab
      split_ifs at hab <;> omega

theorem lt_of_list_lem_8 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) : auxDef_1031 j i < E.length := by
  cases i with
  | zero => exact hj
  | succ n =>
    show (if n < j then n else n + 1) < E.length
    split <;> omega

theorem of_list_lem_17 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < (listDef_2 E j).length) :
    (listDef_2 E j)[i]'hi =
      E[auxDef_1031 j i]'(lt_of_list_lem_8 E j hj i (by
        rw [eq_of_list_lem_5 E j hj] at hi; exact hi)) := by
  have hi' : i < E.length := by rw [eq_of_list_lem_5 E j hj] at hi; exact hi
  have hlt : auxDef_1031 j i < E.length := lt_of_list_lem_8 E j hj i hi'
  have key : (listDef_2 E j)[i]? = E[auxDef_1031 j i]? := by
    rw [eq_of_list_lem_90 E j hj]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, aux_eq_lem_13483, List.getElem?_eq_getElem hj]
    | succ m =>
      rw [List.getElem?_cons_succ, aux_lt_lem_60]
      by_cases hm : m < j
      · rw [if_pos hm]
        simp [List.getElem?_eraseIdx_of_lt, hm]
      · rw [if_neg hm]
        have hm' : j ≤ m := by omega
        simp [List.getElem?_eraseIdx_of_ge, hm']
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt] at key
  exact Option.some.inj key

def auxDef_2152 (j : ℕ) (i : ℕ) : ℕ := if i = j then 0 else if i < j then i + 1 else i

theorem aux_eq_zero_lem_298 (j : ℕ) : auxDef_2152 j j = 0 := by
  simp [auxDef_2152]

theorem aux_injective_lem_187 (j : ℕ) : Function.Injective (auxDef_2152 j) := by
  intro a b hab
  simp only [auxDef_2152] at hab
  split_ifs at hab <;> omega

theorem lt_of_list_lem_2 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ) (hi : i < E.length) :
    auxDef_2152 j i < (listDef_2 E j).length := by
  rw [eq_of_list_lem_5 E j hj]
  show (if i = j then 0 else if i < j then i + 1 else i) < E.length
  split_ifs <;> omega

theorem eq_of_list_lem_29 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) :
    E[i]'hi = (listDef_2 E j)[auxDef_2152 j i]'(lt_of_list_lem_2 E j hj i hi) := by
  rcases lt_trichotomy i j with h | h | h
  · have hb : auxDef_2152 j i = i + 1 := by
      simp only [auxDef_2152]
      split_ifs <;> omega
    simp [eq_of_list_lem_90 E j hj, hb, List.getElem_eraseIdx_of_lt, h]
  · subst h
    simp only [eq_of_list_lem_90 E _ hj, aux_eq_zero_lem_298, List.getElem_cons_zero]
  · have hb : auxDef_2152 j i = i := by
      simp only [auxDef_2152]
      split_ifs <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hjk : j ≤ k := by omega
    simp [eq_of_list_lem_90 E j hj, hb, List.getElem_eraseIdx_of_ge, hjk]

theorem mem_of_list_lem_17 (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ listDef_2 E j) : D ∈ E := by
  rw [eq_of_list_lem_90 E j hj] at hD
  rcases List.mem_cons.mp hD with h1 | h2
  · subst h1
    simp
  · exact List.mem_of_mem_eraseIdx h2

private theorem aux_sym_2571 {β : Type*} (l : List β) (j : ℕ) (a : β)
    (ha : a ∈ l) : l[j]? = some a ∨ a ∈ l.eraseIdx j := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  exact (eq_or_ne i j).imp (fun h => by rw [← h]; exact hi)
    (fun h => List.mem_eraseIdx_iff_getElem?.2 ⟨i, h, hi⟩)

theorem mem_of_list_lem_47 (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ E) : D ∈ listDef_2 E j := by
  rw [eq_of_list_lem_90 E j hj]
  rcases aux_sym_2571 E j D hD with h | h
  · rw [List.getElem?_eq_getElem hj] at h
    have h_step_12015 : (E[j]'hj) = D := Option.some.inj h
    rw [h_step_12015]
    exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr h)

theorem lt_of_scheme_sheaf_lem_13 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (a : ℕ → Option (Fin m))
    (E E' : List X.IdealSheafData) (σ : ℕ → ℕ)
    (hinj : Function.Injective σ)
    (hlt : ∀ i, i < E'.length → σ i < E.length)
    (h_step_12015 : ∀ i, ∀ h : i < E'.length, (E'[i]'h) = E[σ i]'(hlt i h))
    (hainj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ i, ∀ h : i < E.length, a i = none → schemeSheafComapDef_13 (E[i]'h) U = ⊤)
    (hsome : ∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      schemeSheafComapDef_13 (E[i]'h) U = c.finsetDef_119 {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        (a ∘ σ) i = some t → (a ∘ σ) j = some t → i = j) ∧
      (∀ i, ∀ h : i < E'.length, (a ∘ σ) i = none → schemeSheafComapDef_13 (E'[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E'.length, ∀ t : Fin m, (a ∘ σ) i = some t →
        schemeSheafComapDef_13 (E'[i]'h) U = c.finsetDef_119 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t aux_sym_6565 h_step_15035
    simp only [Function.comp_apply] at aux_sym_6565 h_step_15035
    exact hinj (hainj (σ i) (hlt i hi) (σ j) (hlt j hj) t aux_sym_6565 h_step_15035)
  · intro i h hn
    simp only [Function.comp_apply] at hn
    rw [h_step_12015 i h]
    exact hnone (σ i) (hlt i h) hn
  · intro i h t ht
    simp only [Function.comp_apply] at ht
    rw [h_step_12015 i h]
    exact hsome (σ i) (hlt i h) t ht

theorem of_scheme_sheaf_lem_183 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : AuxNs918 p E) :
    AuxNs918 p (listDef_2 E j) := by
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hE.1 D (mem_of_list_lem_17 E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    have hlen : (listDef_2 E j).length = E.length := eq_of_list_lem_5 E j hj
    have hlt : ∀ i, i < (listDef_2 E j).length → auxDef_1031 j i < E.length := by
      intro i hi
      refine lt_of_list_lem_8 E j hj i ?_
      rw [hlen] at hi
      exact hi
    have h_step_12015 : ∀ i, ∀ h : i < (listDef_2 E j).length,
        ((listDef_2 E j)[i]'h) = E[auxDef_1031 j i]'(hlt i h) :=
      fun i h => of_list_lem_17 E j hj i h
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := lt_of_scheme_sheaf_lem_13 c a E (listDef_2 E j) (auxDef_1031 j)
      (aux_injective_lem_227 j) hlt h_step_12015 h1 h2 h3
    exact ⟨U, hxU, m, c, a ∘ auxDef_1031 j, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩

theorem of_scheme_sheaf_lem_101 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : AuxNs918 p (listDef_2 E j)) :
    AuxNs918 p E := by
  obtain ⟨aux_sym_4595, aux_sym_2202⟩ := hE
  refine ⟨?_, ?_⟩
  · intro D hD
    exact aux_sym_4595 D (mem_of_list_lem_47 E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := aux_sym_2202 x
    refine ⟨U, hxU, m, c, a ∘ auxDef_2152 j, ?_, ?_, ?_⟩
    · intro i hi i' hi' t hti h_step_46736
      have hb := h1 (auxDef_2152 j i) (lt_of_list_lem_2 E j hj i hi) (auxDef_2152 j i')
        (lt_of_list_lem_2 E j hj i' hi') t hti h_step_46736
      exact aux_injective_lem_187 j hb
    · intro i hi hnone
      rw [eq_of_list_lem_29 E j hj i hi]
      exact h2 (auxDef_2152 j i) (lt_of_list_lem_2 E j hj i hi) hnone
    · intro i hi t hsome
      rw [eq_of_list_lem_29 E j hj i hi]
      exact h3 (auxDef_2152 j i) (lt_of_list_lem_2 E j hj i hi) t hsome

theorem of_scheme_sheaf_lem_125 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (aux_sym_5944 : AuxNs3933 p Z E) :
    AuxNs3933 p Z (listDef_2 E j) := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, hZU⟩ := aux_sym_5944 x hx
  have hlt : ∀ i, i < (listDef_2 E j).length → auxDef_1031 j i < E.length := by
    intro i hi
    rw [eq_of_list_lem_5 E j hj] at hi
    exact lt_of_list_lem_8 E j hj i hi
  have h_step_12015 : ∀ i, ∀ h : i < (listDef_2 E j).length,
      ((listDef_2 E j)[i]'h) = E[auxDef_1031 j i]'(hlt i h) := by
    intro i h
    exact of_list_lem_17 E j hj i h
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ :=
    lt_of_scheme_sheaf_lem_13 c a E (listDef_2 E j) (auxDef_1031 j) (aux_injective_lem_227 j)
      hlt h_step_12015 h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ auxDef_1031 j, S, aux_sym_1323, aux_sym_1492, aux_sym_4257, hZU⟩

theorem of_scheme_sheaf_lem_289 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (aux_sym_5944 : AuxNs3933 p Z (listDef_2 E j)) :
    AuxNs3933 p Z E := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := aux_sym_5944 x hx
  have hlt : ∀ i, i < E.length → auxDef_2152 j i < (listDef_2 E j).length :=
    fun i hi => lt_of_list_lem_2 E j hj i hi
  have h_step_12015 : ∀ i, ∀ h : i < E.length,
      (E[i]'h) = (listDef_2 E j)[auxDef_2152 j i]'(hlt i h) :=
    fun i h => eq_of_list_lem_29 E j hj i h
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := lt_of_scheme_sheaf_lem_13 c a (listDef_2 E j) E (auxDef_2152 j)
    (aux_injective_lem_187 j) hlt h_step_12015 h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ auxDef_2152 j, S, aux_sym_5336, aux_sym_5555, aux_sym_3657, h4⟩

end AuxNs6572

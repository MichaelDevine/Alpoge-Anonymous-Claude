import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

variable {X : Scheme.{u}} {k : Type u} [Field k]

noncomputable def sheafListDef_4 (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem sheaf_list_eq_lem : sheafListDef_4 ([] : List X.IdealSheafData) = [] := rfl

private theorem eq_of_sheaf_list_lem_11 (D : X.IdealSheafData) (T : List X.IdealSheafData)
    (h : D ≠ ⊤) : sheafListDef_4 (D :: T) = D :: sheafListDef_4 T := by
  simp [sheafListDef_4, h]

private theorem sheaf_eq_of_list_lem (T : List X.IdealSheafData) :
    sheafListDef_4 ((⊤ : X.IdealSheafData) :: T) = sheafListDef_4 T := by
  simp [sheafListDef_4]

private theorem mem_of_sheaf_list_lem_2 {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : D ∈ sheafListDef_4 E) : D ∈ E := by
  simp only [sheafListDef_4, List.mem_filter] at h
  exact h.1

private theorem mem_of_sheaf_list_lem {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (hD : D ∈ E) (h : D ≠ ⊤) : D ∈ sheafListDef_4 E := by
  simp only [sheafListDef_4, List.mem_filter]
  exact ⟨hD, by simpa using h⟩

private def auxDef_4454 (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i

private def auxDef_11675 (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i + 1

private theorem sheaf_list_le_lem_2 (n : ℕ) :
    ∀ (E E' : List X.IdealSheafData),
    E.length + E'.length ≤ n → sheafListDef_4 E' = sheafListDef_4 E →
    ∃ g : ℕ → ℕ,
      (∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?) ∧
      (∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
        g i = g j → i = j) := by
  induction n with
  | zero =>
    intro E E' hlen _
    have h0 : E'.length = 0 := by omega
    exact ⟨id, fun i hi _ => absurd hi (by omega), fun i j hi _ _ _ _ => absurd hi (by omega)⟩
  | succ n ih =>
    intro E E' hlen h_step_27863
    cases E' with
    | nil =>
      exact ⟨id, fun i hi _ => absurd hi (by simp), fun i j hi _ _ _ _ => absurd hi (by simp)⟩
    | cons D T' =>
      by_cases hD : D = ⊤
      · subst hD
        rw [sheaf_eq_of_list_lem] at h_step_27863
        have hlen' : E.length + T'.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨g₀, h1, h2⟩ := ih E T' hlen' h_step_27863
        refine ⟨auxDef_4454 g₀, ?_, ?_⟩
        · intro i hi aux_sym_8036
          cases i with
          | zero => simp at aux_sym_8036
          | succ i =>
            simp only [List.getElem?_cons_succ] at aux_sym_8036
            simp only [List.length_cons] at hi
            simp only [auxDef_4454, List.getElem?_cons_succ]
            exact h1 i (by omega) aux_sym_8036
        · intro i j hi hj hni hnj hgij
          cases i with
          | zero => simp at hni
          | succ i =>
            cases j with
            | zero => simp at hnj
            | succ j =>
              have e1 : auxDef_4454 g₀ (i + 1) = g₀ i := rfl
              have e2 : auxDef_4454 g₀ (j + 1) = g₀ j := rfl
              have hij : g₀ i = g₀ j := by omega
              simp only [List.getElem?_cons_succ] at hni hnj
              simp only [List.length_cons] at hi hj
              have := h2 i j (by omega) (by omega) hni hnj hij
              omega
      · rw [eq_of_sheaf_list_lem_11 D T' hD] at h_step_27863
        cases E with
        | nil =>
          rw [sheaf_list_eq_lem] at h_step_27863
          exact absurd h_step_27863 (List.cons_ne_nil _ _)
        | cons C T =>
          by_cases hC : C = ⊤
          · subst hC
            rw [sheaf_eq_of_list_lem] at h_step_27863
            have hlen' : T.length + (D :: T').length ≤ n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            have h_step_4062 : sheafListDef_4 (D :: T') = sheafListDef_4 T := by
              rw [eq_of_sheaf_list_lem_11 D T' hD]
              exact h_step_27863
            obtain ⟨g₀, h1, h2⟩ := ih T (D :: T') hlen' h_step_4062
            refine ⟨fun i => g₀ i + 1, ?_, ?_⟩
            · intro i hi aux_sym_8036
              obtain ⟨ha, hb⟩ := h1 i hi aux_sym_8036
              refine ⟨by simp only [List.length_cons]; omega, ?_⟩
              simpa using hb
            · intro i j hi hj hni hnj hgij
              have h_step_30540 : g₀ i + 1 = g₀ j + 1 := hgij
              exact h2 i j hi hj hni hnj (by omega)
          · rw [eq_of_sheaf_list_lem_11 C T hC] at h_step_27863
            simp only [List.cons.injEq] at h_step_27863
            obtain ⟨h_step_7549, h_step_23329⟩ := h_step_27863
            have hlen' : T.length + T'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            obtain ⟨g₀, h1, h2⟩ := ih T T' hlen' h_step_23329
            refine ⟨auxDef_11675 g₀, ?_, ?_⟩
            · intro i hi aux_sym_8036
              cases i with
              | zero =>
                simp only [auxDef_11675]
                refine ⟨by simp, ?_⟩
                simp [h_step_7549]
              | succ i =>
                simp only [List.getElem?_cons_succ] at aux_sym_8036
                simp only [List.length_cons] at hi
                obtain ⟨ha, hb⟩ := h1 i (by omega) aux_sym_8036
                simp only [auxDef_11675, List.getElem?_cons_succ]
                exact ⟨by simp only [List.length_cons]; omega, hb⟩
            · intro i j hi hj hni hnj hgij
              cases i with
              | zero =>
                cases j with
                | zero => rfl
                | succ j =>
                  have e1 : auxDef_11675 g₀ 0 = 0 := rfl
                  have e2 : auxDef_11675 g₀ (j + 1) = g₀ j + 1 := rfl
                  omega
              | succ i =>
                cases j with
                | zero =>
                  have e1 : auxDef_11675 g₀ 0 = 0 := rfl
                  have e2 : auxDef_11675 g₀ (i + 1) = g₀ i + 1 := rfl
                  omega
                | succ j =>
                  have e1 : auxDef_11675 g₀ (i + 1) = g₀ i + 1 := rfl
                  have e2 : auxDef_11675 g₀ (j + 1) = g₀ j + 1 := rfl
                  have hij : g₀ i = g₀ j := by omega
                  simp only [List.getElem?_cons_succ] at hni hnj
                  simp only [List.length_cons] at hi hj
                  have := h2 i j (by omega) (by omega) hni hnj hij
                  omega

open Classical in
private def sheafListOptionDef {m : ℕ} (E' : List X.IdealSheafData) (a : ℕ → Option (Fin m))
    (g : ℕ → ℕ) : ℕ → Option (Fin m) :=
  fun i => if E'[i]? = some ⊤ then none else a (g i)

private theorem eq_of_sheaf_list_lem_36 {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? = some ⊤) :
    sheafListOptionDef E' a g i = none := by
  simp [sheafListOptionDef, h]

private theorem eq_of_sheaf_list_lem_18 {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? ≠ some ⊤) :
    sheafListOptionDef E' a g i = a (g i) := by
  simp [sheafListOptionDef, h]

private theorem lt_of_scheme_sheaf_lem_5 {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (E E' : List X.IdealSheafData) (a : ℕ → Option (Fin m)) (g : ℕ → ℕ)
    (hg1 : ∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?)
    (hg2 : ∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
      g i = g j → i = j)
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → schemeSheafComapDef_13 E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      schemeSheafComapDef_13 E[i] U = c.finsetDef_119 {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        sheafListOptionDef E' a g i = some t → sheafListOptionDef E' a g j = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < E'.length), sheafListOptionDef E' a g i = none →
        schemeSheafComapDef_13 E'[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < E'.length) (t : Fin m), sheafListOptionDef E' a g i = some t →
        schemeSheafComapDef_13 E'[i] U = c.finsetDef_119 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t hti aux_sym_3332
    have hni : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [eq_of_sheaf_list_lem_36 E' a g i hc] at hti
      simp at hti
    have hnj : E'[j]? ≠ some ⊤ := by
      intro hc
      rw [eq_of_sheaf_list_lem_36 E' a g j hc] at aux_sym_3332
      simp at aux_sym_3332
    rw [eq_of_sheaf_list_lem_18 E' a g i hni] at hti
    rw [eq_of_sheaf_list_lem_18 E' a g j hnj] at aux_sym_3332
    obtain ⟨hgi, -⟩ := hg1 i hi hni
    obtain ⟨h_step_9107, -⟩ := hg1 j hj hnj
    exact hg2 i j hi hj hni hnj (hinj (g i) hgi (g j) h_step_9107 t hti aux_sym_3332)
  · intro i hi hn
    by_cases hc : E'[i]? = some ⊤
    · have he : E'[i] = ⊤ := by
        rw [List.getElem?_eq_getElem hi] at hc
        exact Option.some_inj.mp hc
      rw [he]
      exact Scheme.IdealSheafData.comap_top U.ι
    · rw [eq_of_sheaf_list_lem_18 E' a g i hc] at hn
      obtain ⟨hgi, hb⟩ := hg1 i hi hc
      have he : E[g i] = E'[i] := by
        rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
        exact Option.some_inj.mp hb
      rw [← he]
      exact hnone (g i) hgi hn
  · intro i hi t hti
    have hc : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [eq_of_sheaf_list_lem_36 E' a g i hc] at hti
      simp at hti
    rw [eq_of_sheaf_list_lem_18 E' a g i hc] at hti
    obtain ⟨hgi, hb⟩ := hg1 i hi hc
    have he : E[g i] = E'[i] := by
      rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
      exact Option.some_inj.mp hb
    rw [← he]
    exact hsome (g i) hgi t hti

theorem sheaf_of_scheme_lem_2 (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] :
    schemeSheafDef_14 p (⊤ : X.IdealSheafData) := by
  refine of_sheaf_lem_19 (p := p) ⊤ ?_
  intro x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := aux_lem_10964 p x
  exact ⟨U, hxU, m, c, Or.inl (Scheme.IdealSheafData.comap_top U.ι)⟩

theorem of_scheme_sheaf_lem_287 (p : X ⟶ Spec (CommRingCat.of k))
    (E E' : List X.IdealSheafData) (h : sheafListDef_4 E = sheafListDef_4 E') (x : X)
    (hE : AuxNs6368 p E x) : AuxNs6368 p E' x := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hE.aux_lem_7012
  obtain ⟨g, hg1, hg2⟩ :=
    sheaf_list_le_lem_2 (E.length + E'.length) E E' le_rfl h.symm
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := lt_of_scheme_sheaf_lem_5 c E E' a g hg1 hg2 hinj hnone hsome
  exact of_scheme_sheaf_lem_128 ⟨U, hxU, m, c, sheafListOptionDef E' a g, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩

theorem of_scheme_sheaf_lem_297 (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E E' : List X.IdealSheafData)
    (h : sheafListDef_4 E = sheafListDef_4 E') (hE : AuxNs918 p E) :
    AuxNs918 p E' := by
  rw [iff_of_scheme_sheaf_lem_39] at hE ⊢
  obtain ⟨aux_sym_4595, hpos⟩ := hE
  refine ⟨?_, fun x => of_scheme_sheaf_lem_287 p E E' h x (hpos x)⟩
  intro D hD
  by_cases h_step_21322 : D = ⊤
  · rw [h_step_21322]
    exact sheaf_of_scheme_lem_2 p
  · have h1 : D ∈ sheafListDef_4 E' := mem_of_sheaf_list_lem hD h_step_21322
    rw [← h] at h1
    exact aux_sym_4595 D (mem_of_sheaf_list_lem_2 h1)

theorem of_scheme_sheaf_lem_300 (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData) (E E' : List X.IdealSheafData)
    (h : sheafListDef_4 E = sheafListDef_4 E') (hE : AuxNs3933 p Z E) :
    AuxNs3933 p Z E' := by
  obtain ⟨g, hg1, hg2⟩ :=
    sheaf_list_le_lem_2 (E.length + E'.length) E E' le_rfl h.symm
  refine of_scheme_sheaf_lem_299 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, aux_sym_5944⟩ := hE.aux_lem_7012 hx
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := lt_of_scheme_sheaf_lem_5 c E E' a g hg1 hg2 hinj hnone hsome
  exact ⟨U, hxU, m, c, sheafListOptionDef E' a g, S, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_5944⟩

end AuxNs6572

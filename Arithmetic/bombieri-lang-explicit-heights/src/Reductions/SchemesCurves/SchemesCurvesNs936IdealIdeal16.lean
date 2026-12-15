import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

variable {X : Scheme.{u}} {k : Type u} [Field k]

noncomputable def idealIdealDef_16 (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem ideal_ne_lem_12 : idealIdealDef_16 ([] : List X.IdealSheafData) = [] := rfl

private theorem schemes_curves_prop_of_ideal_lem_62 (D : X.IdealSheafData) (T : List X.IdealSheafData)
    (h : D ≠ ⊤) : idealIdealDef_16 (D :: T) = D :: idealIdealDef_16 T := by
  simp [idealIdealDef_16, h]

private theorem ideal_eq_of_scheme_lem_100 (T : List X.IdealSheafData) :
    idealIdealDef_16 ((⊤ : X.IdealSheafData) :: T) = idealIdealDef_16 T := by
  simp [idealIdealDef_16]

private theorem schemes_curves_mem_of_ideal_lem_60 {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : D ∈ idealIdealDef_16 E) : D ∈ E := by
  simp only [idealIdealDef_16, List.mem_filter] at h
  exact h.1

private theorem schemes_curves_mem_of_ideal_lem_30 {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (hD : D ∈ E) (h : D ≠ ⊤) : D ∈ idealIdealDef_16 E := by
  simp only [idealIdealDef_16, List.mem_filter]
  exact ⟨hD, by simpa using h⟩

private def IsIdealAbsNePred (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i

private def combinatoricsGraphDef_578 (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i + 1

private theorem schemes_curves_ne_of_ideal_lem_10 (n : ℕ) :
    ∀ (E E' : List X.IdealSheafData),
    E.length + E'.length ≤ n → idealIdealDef_16 E' = idealIdealDef_16 E →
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
    intro E E' hlen h_sum_mem_hyp_82
    cases E' with
    | nil =>
      exact ⟨id, fun i hi _ => absurd hi (by simp), fun i j hi _ _ _ _ => absurd hi (by simp)⟩
    | cons D T' =>
      by_cases hD : D = ⊤
      · subst hD
        rw [ideal_eq_of_scheme_lem_100] at h_sum_mem_hyp_82
        have hlen' : E.length + T'.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨g₀, h1, h2⟩ := ih E T' hlen' h_sum_mem_hyp_82
        refine ⟨IsIdealAbsNePred g₀, ?_, ?_⟩
        · intro i hi coeff_ne_zero_of_val_lem
          cases i with
          | zero => simp at coeff_ne_zero_of_val_lem
          | succ i =>
            simp only [List.getElem?_cons_succ] at coeff_ne_zero_of_val_lem
            simp only [List.length_cons] at hi
            simp only [IsIdealAbsNePred, List.getElem?_cons_succ]
            exact h1 i (by omega) coeff_ne_zero_of_val_lem
        · intro i j hi hj hni hnj hgij
          cases i with
          | zero => simp at hni
          | succ i =>
            cases j with
            | zero => simp at hnj
            | succ j =>
              have e1 : IsIdealAbsNePred g₀ (i + 1) = g₀ i := rfl
              have e2 : IsIdealAbsNePred g₀ (j + 1) = g₀ j := rfl
              have hij : g₀ i = g₀ j := by omega
              simp only [List.getElem?_cons_succ] at hni hnj
              simp only [List.length_cons] at hi hj
              have := h2 i j (by omega) (by omega) hni hnj hij
              omega
      · rw [schemes_curves_prop_of_ideal_lem_62 D T' hD] at h_sum_mem_hyp_82
        cases E with
        | nil =>
          rw [ideal_ne_lem_12] at h_sum_mem_hyp_82
          exact absurd h_sum_mem_hyp_82 (List.cons_ne_nil _ _)
        | cons C T =>
          by_cases hC : C = ⊤
          · subst hC
            rw [ideal_eq_of_scheme_lem_100] at h_sum_mem_hyp_82
            have hlen' : T.length + (D :: T').length ≤ n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            have h_step_hyp_4632 : idealIdealDef_16 (D :: T') = idealIdealDef_16 T := by
              rw [schemes_curves_prop_of_ideal_lem_62 D T' hD]
              exact h_sum_mem_hyp_82
            obtain ⟨g₀, h1, h2⟩ := ih T (D :: T') hlen' h_step_hyp_4632
            refine ⟨fun i => g₀ i + 1, ?_, ?_⟩
            · intro i hi coeff_ne_zero_of_val_lem
              obtain ⟨ha, hb⟩ := h1 i hi coeff_ne_zero_of_val_lem
              refine ⟨by simp only [List.length_cons]; omega, ?_⟩
              simpa using hb
            · intro i j hi hj hni hnj hgij
              have h_step_hyp_34648 : g₀ i + 1 = g₀ j + 1 := hgij
              exact h2 i j hi hj hni hnj (by omega)
          · rw [schemes_curves_prop_of_ideal_lem_62 C T hC] at h_sum_mem_hyp_82
            simp only [List.cons.injEq] at h_sum_mem_hyp_82
            obtain ⟨h_step_hyp_8570, h_step_hyp_26376⟩ := h_sum_mem_hyp_82
            have hlen' : T.length + T'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            obtain ⟨g₀, h1, h2⟩ := ih T T' hlen' h_step_hyp_26376
            refine ⟨combinatoricsGraphDef_578 g₀, ?_, ?_⟩
            · intro i hi coeff_ne_zero_of_val_lem
              cases i with
              | zero =>
                simp only [combinatoricsGraphDef_578]
                refine ⟨by simp, ?_⟩
                simp [h_step_hyp_8570]
              | succ i =>
                simp only [List.getElem?_cons_succ] at coeff_ne_zero_of_val_lem
                simp only [List.length_cons] at hi
                obtain ⟨ha, hb⟩ := h1 i (by omega) coeff_ne_zero_of_val_lem
                simp only [combinatoricsGraphDef_578, List.getElem?_cons_succ]
                exact ⟨by simp only [List.length_cons]; omega, hb⟩
            · intro i j hi hj hni hnj hgij
              cases i with
              | zero =>
                cases j with
                | zero => rfl
                | succ j =>
                  have e1 : combinatoricsGraphDef_578 g₀ 0 = 0 := rfl
                  have e2 : combinatoricsGraphDef_578 g₀ (j + 1) = g₀ j + 1 := rfl
                  omega
              | succ i =>
                cases j with
                | zero =>
                  have e1 : combinatoricsGraphDef_578 g₀ 0 = 0 := rfl
                  have e2 : combinatoricsGraphDef_578 g₀ (i + 1) = g₀ i + 1 := rfl
                  omega
                | succ j =>
                  have e1 : combinatoricsGraphDef_578 g₀ (i + 1) = g₀ i + 1 := rfl
                  have e2 : combinatoricsGraphDef_578 g₀ (j + 1) = g₀ j + 1 := rfl
                  have hij : g₀ i = g₀ j := by omega
                  simp only [List.getElem?_cons_succ] at hni hnj
                  simp only [List.length_cons] at hi hj
                  have := h2 i j (by omega) (by omega) hni hnj hij
                  omega

open Classical in
private def idealDef_150 {m : ℕ} (E' : List X.IdealSheafData) (a : ℕ → Option (Fin m))
    (g : ℕ → ℕ) : ℕ → Option (Fin m) :=
  fun i => if E'[i]? = some ⊤ then none else a (g i)

private theorem schemes_curves_eq_of_ideal_lem_524 {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? = some ⊤) :
    idealDef_150 E' a g i = none := by
  simp [idealDef_150, h]

private theorem schemes_curves_eq_of_ideal_lem_256 {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? ≠ some ⊤) :
    idealDef_150 E' a g i = a (g i) := by
  simp [idealDef_150, h]

private theorem schemes_curves_prop_of_ideal_lem_76 {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (E E' : List X.IdealSheafData) (a : ℕ → Option (Fin m)) (g : ℕ → ℕ)
    (hg1 : ∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?)
    (hg2 : ∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
      g i = g j → i = j)
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → idealSchemeIdealDef_4 E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      idealSchemeIdealDef_4 E[i] U = c.mvpolyPolyIdealDef_54 {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        idealDef_150 E' a g i = some t → idealDef_150 E' a g j = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < E'.length), idealDef_150 E' a g i = none →
        idealSchemeIdealDef_4 E'[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < E'.length) (t : Fin m), idealDef_150 E' a g i = some t →
        idealSchemeIdealDef_4 E'[i] U = c.mvpolyPolyIdealDef_54 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    have hni : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [schemes_curves_eq_of_ideal_lem_524 E' a g i hc] at hti
      simp at hti
    have hnj : E'[j]? ≠ some ⊤ := by
      intro hc
      rw [schemes_curves_eq_of_ideal_lem_524 E' a g j hc] at matrix_linear_eq_lem_4026
      simp at matrix_linear_eq_lem_4026
    rw [schemes_curves_eq_of_ideal_lem_256 E' a g i hni] at hti
    rw [schemes_curves_eq_of_ideal_lem_256 E' a g j hnj] at matrix_linear_eq_lem_4026
    obtain ⟨hgi, -⟩ := hg1 i hi hni
    obtain ⟨h_ne_zero_hyp_298, -⟩ := hg1 j hj hnj
    exact hg2 i j hi hj hni hnj (hinj (g i) hgi (g j) h_ne_zero_hyp_298 t hti matrix_linear_eq_lem_4026)
  · intro i hi hn
    by_cases hc : E'[i]? = some ⊤
    · have he : E'[i] = ⊤ := by
        rw [List.getElem?_eq_getElem hi] at hc
        exact Option.some_inj.mp hc
      rw [he]
      exact Scheme.IdealSheafData.comap_top U.ι
    · rw [schemes_curves_eq_of_ideal_lem_256 E' a g i hc] at hn
      obtain ⟨hgi, hb⟩ := hg1 i hi hc
      have he : E[g i] = E'[i] := by
        rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
        exact Option.some_inj.mp hb
      rw [← he]
      exact hnone (g i) hgi hn
  · intro i hi t hti
    have hc : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [schemes_curves_eq_of_ideal_lem_524 E' a g i hc] at hti
      simp at hti
    rw [schemes_curves_eq_of_ideal_lem_256 E' a g i hc] at hti
    obtain ⟨hgi, hb⟩ := hg1 i hi hc
    have he : E[g i] = E'[i] := by
      rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
      exact Option.some_inj.mp hb
    rw [← he]
    exact hsome (g i) hgi t hti

theorem ideal_prop_lem_8 (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] :
    IsIdealSchemePropPred2 p (⊤ : X.IdealSheafData) := by
  refine schemes_curves_prop_of_ideal_lem_132 (p := p) ⊤ ?_
  intro x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := schemes_curves_exists_of_scheme_lem_12 p x
  exact ⟨U, hxU, m, c, Or.inl (Scheme.IdealSheafData.comap_top U.ι)⟩

theorem schemes_curves_prop_of_ideal_lem_372 (p : X ⟶ Spec (CommRingCat.of k))
    (E E' : List X.IdealSheafData) (h : idealIdealDef_16 E = idealIdealDef_16 E') (x : X)
    (hE : SchemesCurvesNs908 p E x) : SchemesCurvesNs908 p E' x := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hE.convex_measure_exists_lem_112
  obtain ⟨g, hg1, hg2⟩ :=
    schemes_curves_ne_of_ideal_lem_10 (E.length + E'.length) E E' le_rfl h.symm
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := schemes_curves_prop_of_ideal_lem_76 c E E' a g hg1 hg2 hinj hnone hsome
  exact schemes_curves_prop_of_ideal_scheme_lem_246 ⟨U, hxU, m, c, idealDef_150 E' a g, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩

theorem schemes_curves_prop_of_ideal_lem_384 (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E E' : List X.IdealSheafData)
    (h : idealIdealDef_16 E = idealIdealDef_16 E') (hE : SchemesCurvesNs108 p E) :
    SchemesCurvesNs108 p E' := by
  rw [schemes_curves_prop_of_ideal_scheme_lem_582] at hE ⊢
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, hpos⟩ := hE
  refine ⟨?_, fun x => schemes_curves_prop_of_ideal_lem_372 p E E' h x (hpos x)⟩
  intro D hD
  by_cases h_step_hyp_24056 : D = ⊤
  · rw [h_step_hyp_24056]
    exact ideal_prop_lem_8 p
  · have h1 : D ∈ idealIdealDef_16 E' := schemes_curves_mem_of_ideal_lem_30 hD h_step_hyp_24056
    rw [← h] at h1
    exact polynomial_rings_eq_of_mvpoly_poly_lem_560 D (schemes_curves_mem_of_ideal_lem_60 h1)

theorem schemes_curves_prop_of_ideal_lem_388 (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData) (E E' : List X.IdealSheafData)
    (h : idealIdealDef_16 E = idealIdealDef_16 E') (hE : SchemesCurvesBaseNs2 p Z E) :
    SchemesCurvesBaseNs2 p Z E' := by
  obtain ⟨g, hg1, hg2⟩ :=
    schemes_curves_ne_of_ideal_lem_10 (E.length + E'.length) E E' le_rfl h.symm
  refine schemes_curves_prop_of_ideal_supp_lem_106 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, IsConvexMeasureExistsPred82⟩ := hE.convex_measure_exists_lem_112 hx
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := schemes_curves_prop_of_ideal_lem_76 c E E' a g hg1 hg2 hinj hnone hsome
  exact ⟨U, hxU, m, c, idealDef_150 E' a g, S, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, IsConvexMeasureExistsPred82⟩

end SchemesCurvesNs936

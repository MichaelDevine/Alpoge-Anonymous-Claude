import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private def IsSchemesCurvesNePred2 (j i : ℕ) : ℕ := if i < j then i else i + 1

private theorem schemes_curves_ne_lem_18 (j i : ℕ) : IsSchemesCurvesNePred2 j i ≠ j := by
  unfold IsSchemesCurvesNePred2
  split_ifs with h <;> omega

private theorem schemes_curves_lt_lem_160 (j i i' : ℕ) (h : IsSchemesCurvesNePred2 j i = IsSchemesCurvesNePred2 j i') : i = i' := by
  unfold IsSchemesCurvesNePred2 at h
  split_ifs at h <;> omega

private theorem schemes_curves_eq_lem_512 {α : Type u} (l : List α) (j i : ℕ)
    (hi : i < (l.eraseIdx j).length) (hs : IsSchemesCurvesNePred2 j i < l.length) :
    (l.eraseIdx j)[i]'hi = l[IsSchemesCurvesNePred2 j i]'hs := by
  unfold IsSchemesCurvesNePred2 at hs ⊢
  rw [List.getElem_eraseIdx]
  split <;> simp [*]

private def cardDef_56 (m : ℕ) (S : Finset (Fin m)) (s : Fin m) : Option (Fin (m - S.card)) :=
  if hs : s ∈ S then none else some (Classical.choose (card_eq_lem_482 m S hs))

private theorem schemes_curves_mem_lem_62 (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (h : cardDef_56 m S s = none) : s ∈ S := by
  by_contra hs
  unfold cardDef_56 at h
  rw [dif_neg hs] at h
  simp at h

private theorem schemes_curves_eq_of_card_lem_4 (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (u : Fin (m - S.card)) (h : cardDef_56 m S s = some u) : cardDef_80 m S u = s := by
  by_cases hs : s ∈ S
  · exfalso
    unfold cardDef_56 at h
    rw [dif_pos hs] at h
    simp at h
  · unfold cardDef_56 at h
    rw [dif_neg hs] at h
    have hu : Classical.choose (card_eq_lem_482 m S hs) = u := Option.some.inj h
    rw [← hu]
    exact Classical.choose_spec (card_eq_lem_482 m S hs)

private def cardDef_98 {m : ℕ} (S : Finset (Fin m)) (j : ℕ) (a : ℕ → Option (Fin m))
    (i : ℕ) : Option (Fin (m - S.card)) :=
  (a (IsSchemesCurvesNePred2 j i)).bind (cardDef_56 m S)

private theorem schemes_curves_eq_of_card_lem {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (u : Fin (m - S.card))
    (h : cardDef_98 S j a i = some u) : a (IsSchemesCurvesNePred2 j i) = some (cardDef_80 m S u) := by
  rcases hs : a (IsSchemesCurvesNePred2 j i) with _ | s
  · exfalso
    unfold cardDef_98 at h
    rw [hs] at h
    simp at h
  · have h' : cardDef_56 m S s = some u := by
      unfold cardDef_98 at h
      rw [hs] at h
      exact h
    rw [schemes_curves_eq_of_card_lem_4 m S s u h']

private theorem schemes_curves_exists_lem_192 {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (h : cardDef_98 S j a i = none) :
    a (IsSchemesCurvesNePred2 j i) = none ∨ ∃ s, a (IsSchemesCurvesNePred2 j i) = some s ∧ s ∈ S := by
  rcases hs : a (IsSchemesCurvesNePred2 j i) with _ | s
  · exact Or.inl rfl
  · refine Or.inr ⟨s, rfl, ?_⟩
    have h' : cardDef_56 m S s = none := by
      unfold cardDef_98 at h
      rw [hs] at h
      exact h
    exact schemes_curves_mem_lem_62 m S s h'

theorem schemes_curves_prop_of_ideal_scheme_lem_194 {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (L : List Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 q U m)
      (a : ℕ → Option (Fin m)),
      (∀ i < L.length, ∀ i' < L.length, ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < L.length), a i = none → idealSchemeIdealDef_4 L[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < L.length) (t : Fin m),
        a i = some t → idealSchemeIdealDef_4 L[i] U = c.mvpolyPolyIdealDef_54 {t})) :
    SchemesCurvesNs108 q L := by
  refine (schemes_curves_prop_of_ideal_scheme_lem_582 q L).mpr ⟨?_, fun x => schemes_curves_prop_of_ideal_scheme_lem_246 (h x)⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine schemes_curves_prop_of_ideal_lem_132 _ ?_
  intro x
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h x
  refine ⟨U, hxU, m, c, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (h2 i hi hai)
  · exact Or.inr ⟨t, h3 i hi t hai⟩

theorem schemes_curves_exists_of_ideal_scheme_lem_10 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (j : ℕ) (hj : j < E.length) (z : ↥((E[j]'hj).subscheme)) :
    ∃ (U : ((E[j]'hj).subscheme).Opens) (_ : z ∈ U) (m : ℕ)
      (c : SchemesCurvesNs632 ((E[j]'hj).subschemeι ≫ p) U m) (a : ℕ → Option (Fin m)),
      (∀ i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ i' < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        a i = none →
          idealSchemeIdealDef_4 (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length)
        (t : Fin m), a i = some t →
          idealSchemeIdealDef_4 (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U =
            c.mvpolyPolyIdealDef_54 {t}) := by
  classical
  obtain ⟨-, hpos⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 p E).mp hE
  have hx : (E[j]'hj).subschemeι.base z ∈ (E[j]'hj).support := by
    have hmem : (E[j]'hj).subschemeι.base z ∈ Set.range (E[j]'hj).subschemeι.base :=
      Set.mem_range_self z
    simpa using hmem
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos ((E[j]'hj).subschemeι.base z)).convex_measure_exists_lem_112
  obtain ⟨V, h_step_hyp_14024, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := h_step_hyp_14024
  rcases haj : a j with _ | t
  · refine absurd hx ?_
    refine AlgebraicGeometry.Scheme.IdealSheafData.supp_prop_of_ideal_lem_6 _ ?_ hxU
    rw [← schemes_curves_eq_of_ideal_scheme_lem_962]
    exact h2 j hj haj
  · have h_mem_hyp_2268 : z ∈ (E[j]'hj).subschemeι ⁻¹ᵁ V := hxV
    have h_le_hyp_8736 : ∀ (i : ℕ) (hi : i < E.length), a i = none → idealSchemeIdealDef_4 (E[i]'hi) V = ⊤ :=
      fun i hi hn => schemes_curves_eq_of_ideal_scheme_lem_806 _ hVU (h2 i hi hn)
    have h_step_hyp_21762 : ∀ (i : ℕ) (hi : i < E.length) (s : Fin m), a i = some s →
        idealSchemeIdealDef_4 (E[i]'hi) V = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {s} :=
      fun i hi s polynomial_rings_eq_of_mvpoly_poly_lem_560 => schemes_curves_eq_of_ideal_lem_314 hVU c (E[i]'hi) {s} (h3 i hi s polynomial_rings_eq_of_mvpoly_poly_lem_560)
    have h_step_hyp_16490 : idealSchemeIdealDef_4 (E[j]'hj) V = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {t} := h_step_hyp_21762 j hj t haj
    have hlen : ∀ i, i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length →
        IsSchemesCurvesNePred2 j i < E.length := by
      intro i hi
      rw [List.length_map] at hi
      have h0 := List.length_eraseIdx_add_one hj
      unfold IsSchemesCurvesNePred2
      split_ifs with hc <;> omega
    have helem : ∀ (i : ℕ)
        (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]'hi =
          (E[IsSchemesCurvesNePred2 j i]'(hlen i hi)).comap (E[j]'hj).subschemeι := by
      intro i hi
      have hi' : i < (E.eraseIdx j).length := by
        rw [List.length_map] at hi
        exact hi
      have he : (E.eraseIdx j)[i]'hi' = E[IsSchemesCurvesNePred2 j i]'(hlen i hi) :=
        schemes_curves_eq_lem_512 E j i hi' (hlen i hi)
      rw [List.getElem_map]
      exact congrArg (fun D => D.comap (E[j]'hj).subschemeι) he
    refine ⟨(E[j]'hj).subschemeι ⁻¹ᵁ V, h_mem_hyp_2268, m - ({t} : Finset (Fin m)).card,
      (c.core_arithmetic_prop_of_inj_lem hVU).cardIdealDef hV (E[j]'hj) {t} h_step_hyp_16490,
      cardDef_98 {t} j a, ?_, ?_, ?_⟩
    · intro i hi i' hi' u hu hu'
      exact schemes_curves_lt_lem_160 j i i'
        (h1 (IsSchemesCurvesNePred2 j i) (hlen i hi) (IsSchemesCurvesNePred2 j i') (hlen i' hi')
          (cardDef_80 m {t} u) (schemes_curves_eq_of_card_lem {t} j a i u hu)
          (schemes_curves_eq_of_card_lem {t} j a i' u hu'))
    · intro i hi hn
      rw [helem i hi]
      rcases schemes_curves_exists_lem_192 {t} j a i hn with hnone | ⟨s, hsome, h_mem_hyp_3808⟩
      · exact schemes_curves_eq_of_ideal_scheme_lem_526 (E[j]'hj) V _
          (h_le_hyp_8736 (IsSchemesCurvesNePred2 j i) (hlen i hi) hnone)
      · exfalso
        have h0 : a (IsSchemesCurvesNePred2 j i) = some t := by
          rw [hsome, Finset.mem_singleton.mp h_mem_hyp_3808]
        exact schemes_curves_ne_lem_18 j i (h1 (IsSchemesCurvesNePred2 j i) (hlen i hi) j hj t h0 haj)
    · intro i hi u hu
      rw [helem i hi]
      exact (c.core_arithmetic_prop_of_inj_lem hVU).schemes_curves_eq_of_ideal_card_lem_6 hV (E[j]'hj) {t} h_step_hyp_16490 u
        (E[IsSchemesCurvesNePred2 j i]'(hlen i hi))
        (h_step_hyp_21762 (IsSchemesCurvesNePred2 j i) (hlen i hi) (cardDef_80 m {t} u)
          (schemes_curves_eq_of_card_lem {t} j a i u hu))

theorem schemes_curves_eq_of_ideal_scheme_lem_42 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (j : ℕ) (hj : j < E.length) :
    SchemesCurvesNs108 ((E[j]'hj).subschemeι ≫ p)
      ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι) :=
  schemes_curves_prop_of_ideal_scheme_lem_194 ((E[j]'hj).subschemeι ≫ p)
    ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)
    (schemes_curves_exists_of_ideal_scheme_lem_10 p E hE j hj)

theorem schemes_curves_prop_of_ideal_scheme_lem_336 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (n : ℕ) : SchemesCurvesNs108 p (E.take n) := by
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, hpos⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 p E).mp hE
  have hlen : (E.take n).length ≤ E.length := List.length_take_le' ..
  refine (schemes_curves_prop_of_ideal_scheme_lem_582 p (E.take n)).mpr
    ⟨fun D hD => polynomial_rings_eq_of_mvpoly_poly_lem_560 D (List.mem_of_mem_take hD), fun x => ?_⟩
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos x).convex_measure_exists_lem_112
  refine schemes_curves_prop_of_ideal_scheme_lem_246 ⟨U, hxU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi i' hi' t hai h_step_hyp_13180
    exact h1 i (lt_of_lt_of_le hi hlen) i' (lt_of_lt_of_le hi' hlen) t hai h_step_hyp_13180
  · intro i hi hn
    rw [List.getElem_take]
    exact h2 i _ hn
  · intro i hi t hai
    rw [List.getElem_take]
    exact h3 i _ t hai

theorem schemes_curves_eq_of_ideal_scheme_lem_600 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (j : ℕ) (hj : j < E.length) (D : X.IdealSheafData) (hD : E[j]'hj = D) :
    SchemesCurvesNs108 (D.subschemeι ≫ p)
      ((E.eraseIdx j).map fun F => F.comap D.subschemeι) := by
  subst hD
  exact schemes_curves_eq_of_ideal_scheme_lem_42 p E hE j hj

theorem schemes_curves_eq_of_ideal_scheme_lem_706 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (j : ℕ) (hj : j < E.length) (n : ℕ) :
    SchemesCurvesNs108 ((E[j]'hj).subschemeι ≫ p)
      (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).take n) :=
  schemes_curves_prop_of_ideal_scheme_lem_336 _ _ (schemes_curves_eq_of_ideal_scheme_lem_42 p E hE j hj) n

end SchemesCurvesNs936

end

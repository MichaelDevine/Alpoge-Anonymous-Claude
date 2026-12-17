import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private def auxDef_13665 (j i : ℕ) : ℕ := if i < j then i else i + 1

private theorem aux_ne_lem_76 (j i : ℕ) : auxDef_13665 j i ≠ j := by
  unfold auxDef_13665
  split_ifs with h <;> omega

private theorem aux_eq_lem_16551 (j i i' : ℕ) (h : auxDef_13665 j i = auxDef_13665 j i') : i = i' := by
  unfold auxDef_13665 at h
  split_ifs at h <;> omega

private theorem eq_of_list_lem_24 {α : Type u} (l : List α) (j i : ℕ)
    (hi : i < (l.eraseIdx j).length) (hs : auxDef_13665 j i < l.length) :
    (l.eraseIdx j)[i]'hi = l[auxDef_13665 j i]'hs := by
  unfold auxDef_13665 at hs ⊢
  rw [List.getElem_eraseIdx]
  split <;> simp [*]

private def finsetCardOptionDef_2 (m : ℕ) (S : Finset (Fin m)) (s : Fin m) : Option (Fin (m - S.card)) :=
  if hs : s ∈ S then none else some (Classical.choose (card_eq_of_finset_lem_15 m S hs))

private theorem mem_of_finset_lem_22 (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (h : finsetCardOptionDef_2 m S s = none) : s ∈ S := by
  by_contra hs
  unfold finsetCardOptionDef_2 at h
  rw [dif_neg hs] at h
  simp at h

private theorem eq_of_finset_card_lem_4 (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (u : Fin (m - S.card)) (h : finsetCardOptionDef_2 m S s = some u) : finsetCardDef_60 m S u = s := by
  by_cases hs : s ∈ S
  · exfalso
    unfold finsetCardOptionDef_2 at h
    rw [dif_pos hs] at h
    simp at h
  · unfold finsetCardOptionDef_2 at h
    rw [dif_neg hs] at h
    have hu : Classical.choose (card_eq_of_finset_lem_15 m S hs) = u := Option.some.inj h
    rw [← hu]
    exact Classical.choose_spec (card_eq_of_finset_lem_15 m S hs)

private def finsetCardOptionDef_3 {m : ℕ} (S : Finset (Fin m)) (j : ℕ) (a : ℕ → Option (Fin m))
    (i : ℕ) : Option (Fin (m - S.card)) :=
  (a (auxDef_13665 j i)).bind (finsetCardOptionDef_2 m S)

private theorem eq_of_finset_card_lem {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (u : Fin (m - S.card))
    (h : finsetCardOptionDef_3 S j a i = some u) : a (auxDef_13665 j i) = some (finsetCardDef_60 m S u) := by
  rcases hs : a (auxDef_13665 j i) with _ | s
  · exfalso
    unfold finsetCardOptionDef_3 at h
    rw [hs] at h
    simp at h
  · have h' : finsetCardOptionDef_2 m S s = some u := by
      unfold finsetCardOptionDef_3 at h
      rw [hs] at h
      exact h
    rw [eq_of_finset_card_lem_4 m S s u h']

private theorem aux_sym_6616 {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (h : finsetCardOptionDef_3 S j a i = none) :
    a (auxDef_13665 j i) = none ∨ ∃ s, a (auxDef_13665 j i) = some s ∧ s ∈ S := by
  rcases hs : a (auxDef_13665 j i) with _ | s
  · exact Or.inl rfl
  · refine Or.inr ⟨s, rfl, ?_⟩
    have h' : finsetCardOptionDef_2 m S s = none := by
      unfold finsetCardOptionDef_3 at h
      rw [hs] at h
      exact h
    exact mem_of_finset_lem_22 m S s h'

theorem of_scheme_sheaf_lem_99 {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (L : List Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (_ : x ∈ U) (m : ℕ) (c : AuxNs4495 q U m)
      (a : ℕ → Option (Fin m)),
      (∀ i < L.length, ∀ i' < L.length, ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < L.length), a i = none → schemeSheafComapDef_13 L[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < L.length) (t : Fin m),
        a i = some t → schemeSheafComapDef_13 L[i] U = c.finsetDef_119 {t})) :
    AuxNs918 q L := by
  refine (iff_of_scheme_sheaf_lem_39 q L).mpr ⟨?_, fun x => of_scheme_sheaf_lem_128 (h x)⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine of_sheaf_lem_19 _ ?_
  intro x
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h x
  refine ⟨U, hxU, m, c, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (h2 i hi hai)
  · exact Or.inr ⟨t, h3 i hi t hai⟩

theorem option_comap_lt_of_scheme_lem_2 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (j : ℕ) (hj : j < E.length) (z : ↥((E[j]'hj).subscheme)) :
    ∃ (U : ((E[j]'hj).subscheme).Opens) (_ : z ∈ U) (m : ℕ)
      (c : AuxNs4495 ((E[j]'hj).subschemeι ≫ p) U m) (a : ℕ → Option (Fin m)),
      (∀ i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ i' < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        a i = none →
          schemeSheafComapDef_13 (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length)
        (t : Fin m), a i = some t →
          schemeSheafComapDef_13 (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U =
            c.finsetDef_119 {t}) := by
  classical
  obtain ⟨-, hpos⟩ := (iff_of_scheme_sheaf_lem_39 p E).mp hE
  have hx : (E[j]'hj).subschemeι.base z ∈ (E[j]'hj).support := by
    have hmem : (E[j]'hj).subschemeι.base z ∈ Set.range (E[j]'hj).subschemeι.base :=
      Set.mem_range_self z
    simpa using hmem
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos ((E[j]'hj).subschemeι.base z)).aux_lem_7012
  obtain ⟨V, h_step_12375, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := h_step_12375
  rcases haj : a j with _ | t
  · refine absurd hx ?_
    refine AlgebraicGeometry.Scheme.IdealSheafData.of_sheaf_comap_lem_4 _ ?_ hxU
    rw [← comap_eq_of_scheme_sheaf_lem_196]
    exact h2 j hj haj
  · have h_step_29615 : z ∈ (E[j]'hj).subschemeι ⁻¹ᵁ V := hxV
    have h_step_31249 : ∀ (i : ℕ) (hi : i < E.length), a i = none → schemeSheafComapDef_13 (E[i]'hi) V = ⊤ :=
      fun i hi hn => eq_of_scheme_sheaf_lem_278 _ hVU (h2 i hi hn)
    have h_step_19258 : ∀ (i : ℕ) (hi : i < E.length) (s : Fin m), a i = some s →
        schemeSheafComapDef_13 (E[i]'hi) V = (c.aux_decl_105 hVU).finsetDef_119 {s} :=
      fun i hi s aux_sym_4595 => eq_of_sheaf_finset_lem_3 hVU c (E[i]'hi) {s} (h3 i hi s aux_sym_4595)
    have h_step_14523 : schemeSheafComapDef_13 (E[j]'hj) V = (c.aux_decl_105 hVU).finsetDef_119 {t} := h_step_19258 j hj t haj
    have hlen : ∀ i, i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length →
        auxDef_13665 j i < E.length := by
      intro i hi
      rw [List.length_map] at hi
      have h0 := List.length_eraseIdx_add_one hj
      unfold auxDef_13665
      split_ifs with hc <;> omega
    have helem : ∀ (i : ℕ)
        (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]'hi =
          (E[auxDef_13665 j i]'(hlen i hi)).comap (E[j]'hj).subschemeι := by
      intro i hi
      have hi' : i < (E.eraseIdx j).length := by
        rw [List.length_map] at hi
        exact hi
      have he : (E.eraseIdx j)[i]'hi' = E[auxDef_13665 j i]'(hlen i hi) :=
        eq_of_list_lem_24 E j i hi' (hlen i hi)
      rw [List.getElem_map]
      exact congrArg (fun D => D.comap (E[j]'hj).subschemeι) he
    refine ⟨(E[j]'hj).subschemeι ⁻¹ᵁ V, h_step_29615, m - ({t} : Finset (Fin m)).card,
      (c.aux_decl_105 hVU).sheafFinsetCardDef_2 hV (E[j]'hj) {t} h_step_14523,
      finsetCardOptionDef_3 {t} j a, ?_, ?_, ?_⟩
    · intro i hi i' hi' u hu hu'
      exact aux_eq_lem_16551 j i i'
        (h1 (auxDef_13665 j i) (hlen i hi) (auxDef_13665 j i') (hlen i' hi')
          (finsetCardDef_60 m {t} u) (eq_of_finset_card_lem {t} j a i u hu)
          (eq_of_finset_card_lem {t} j a i' u hu'))
    · intro i hi hn
      rw [helem i hi]
      rcases aux_sym_6616 {t} j a i hn with hnone | ⟨s, hsome, h_step_48857⟩
      · exact comap_eq_of_scheme_sheaf_lem_105 (E[j]'hj) V _
          (h_step_31249 (auxDef_13665 j i) (hlen i hi) hnone)
      · exfalso
        have h0 : a (auxDef_13665 j i) = some t := by
          rw [hsome, Finset.mem_singleton.mp h_step_48857]
        exact aux_ne_lem_76 j i (h1 (auxDef_13665 j i) (hlen i hi) j hj t h0 haj)
    · intro i hi u hu
      rw [helem i hi]
      exact (c.aux_decl_105 hVU).comap_of_sheaf_finset_lem_2 hV (E[j]'hj) {t} h_step_14523 u
        (E[auxDef_13665 j i]'(hlen i hi))
        (h_step_19258 (auxDef_13665 j i) (hlen i hi) (finsetCardDef_60 m {t} u)
          (eq_of_finset_card_lem {t} j a i u hu))

theorem comap_of_scheme_sheaf_lem_4 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (j : ℕ) (hj : j < E.length) :
    AuxNs918 ((E[j]'hj).subschemeι ≫ p)
      ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι) :=
  of_scheme_sheaf_lem_99 ((E[j]'hj).subschemeι ≫ p)
    ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)
    (option_comap_lt_of_scheme_lem_2 p E hE j hj)

theorem of_scheme_sheaf_lem_168 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (n : ℕ) : AuxNs918 p (E.take n) := by
  obtain ⟨aux_sym_4595, hpos⟩ := (iff_of_scheme_sheaf_lem_39 p E).mp hE
  have hlen : (E.take n).length ≤ E.length := List.length_take_le' ..
  refine (iff_of_scheme_sheaf_lem_39 p (E.take n)).mpr
    ⟨fun D hD => aux_sym_4595 D (List.mem_of_mem_take hD), fun x => ?_⟩
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos x).aux_lem_7012
  refine of_scheme_sheaf_lem_128 ⟨U, hxU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi i' hi' t hai h_step_11627
    exact h1 i (lt_of_lt_of_le hi hlen) i' (lt_of_lt_of_le hi' hlen) t hai h_step_11627
  · intro i hi hn
    rw [List.getElem_take]
    exact h2 i _ hn
  · intro i hi t hai
    rw [List.getElem_take]
    exact h3 i _ t hai

theorem comap_of_scheme_sheaf_lem_58 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (j : ℕ) (hj : j < E.length) (D : X.IdealSheafData) (hD : E[j]'hj = D) :
    AuxNs918 (D.subschemeι ≫ p)
      ((E.eraseIdx j).map fun F => F.comap D.subschemeι) := by
  subst hD
  exact comap_of_scheme_sheaf_lem_4 p E hE j hj

theorem comap_of_scheme_sheaf_lem_76 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (j : ℕ) (hj : j < E.length) (n : ℕ) :
    AuxNs918 ((E[j]'hj).subschemeι ≫ p)
      (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).take n) :=
  of_scheme_sheaf_lem_168 _ _ (comap_of_scheme_sheaf_lem_4 p E hE j hj) n

end AuxNs6572

end

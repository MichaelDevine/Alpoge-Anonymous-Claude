import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem supp_subset_of_ideal_scheme_lem_38 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) :
    ((D.comap π).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  simp

theorem supp_subset_of_ideal_scheme_lem_30 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    ((idealIdealSchemeDef_4 π Z D).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  refine subset_trans ?_ (supp_subset_of_ideal_scheme_lem_38 π D)
  intro x hx
  have h1 : IsIdealPrimeAbsExistsPred4 (idealIdealSchemeDef_4 π Z D) x ≠ ⊤ :=
    (supp_iff_of_ideal_lem_14 (idealIdealSchemeDef_4 π Z D) x).mp hx
  have h2 : IsIdealPrimeAbsExistsPred4 (D.comap π) x ≤ IsIdealPrimeAbsExistsPred4 (idealIdealSchemeDef_4 π Z D) x :=
    schemes_curves_le_of_ideal_lem_36 (schemes_curves_le_of_ideal_scheme_lem_156 π Z D) x
  have h3 : IsIdealPrimeAbsExistsPred4 (D.comap π) x ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff] at h2
    exact h1 h2
  exact (supp_iff_of_ideal_lem_14 (D.comap π) x).mpr h3

section Base

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

@[simp]
theorem SchemesCurvesNs632.schemes_curves_eq_lem_1094 {U : X.Opens} {n : ℕ} (c : SchemesCurvesNs632 p U n)
    {V : X.Opens} (hVU : V ≤ U) :
    (c.core_arithmetic_prop_of_inj_lem hVU).map = X.homOfLE hVU ≫ c.map :=
  c.matrix_linear_eq_of_submodule_matrix_lem hVU

theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_564 {U : X.Opens} {n : ℕ} (c : SchemesCurvesNs632 p U n)
    {V : X.Opens} (hVU : V ≤ U) (S : Finset (Fin n)) :
    (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 S = (c.mvpolyPolyIdealDef_54 S).comap (X.homOfLE hVU) := by
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, c.matrix_linear_eq_of_submodule_matrix_lem hVU]
  simp only [Scheme.IdealSheafData.comap_comp]

private theorem SchemesCurvesBaseNs8.{v} {α : Type v} (L₂ : List α) :
    ∀ (L₁ : List α) (i : ℕ), (L₁ ++ L₂)[L₁.length + i]? = L₂[i]? := by
  intro L₁
  induction L₁ with
  | nil => intro i; simp
  | cons b L ih =>
      intro i
      have hlen : (b :: L).length + i = (L.length + i) + 1 := by
        simp only [List.length_cons]; omega
      rw [List.cons_append, hlen, List.getElem?_cons_succ]
      exact ih i

private theorem SchemesCurvesBaseNs4.{v} {α : Type v} (L₁ L₂ : List α) (i : ℕ)
    (hi : i < L₂.length) (hi' : L₁.length + i < (L₁ ++ L₂).length) :
    (L₁ ++ L₂)[L₁.length + i]'hi' = L₂[i]'hi := by
  have h1 := SchemesCurvesBaseNs8 L₂ L₁ i
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h1
  exact Option.some.inj h1

theorem SchemesCurvesBaseNs2.schemes_curves_prop_of_ideal_lem_250 {Z : X.IdealSheafData} {L₁ L₂ : List X.IdealSheafData}
    (h : SchemesCurvesBaseNs2 p Z (L₁ ++ L₂)) : SchemesCurvesBaseNs2 p Z L₂ := by
  refine schemes_curves_prop_of_ideal_supp_lem_106 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, IsConvexMeasureExistsPred82⟩ := h.convex_measure_exists_lem_112 hx
  refine ⟨U, hxU, m, c, fun i => a (L₁.length + i), S, ?_, ?_, ?_, IsConvexMeasureExistsPred82⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have hj' : L₁.length + j < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have heq := hinj _ hi' _ hj' t hti matrix_linear_eq_lem_4026
    omega
  · intro i hi hni
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hnone _ hi' hni
    rwa [SchemesCurvesBaseNs4 L₁ L₂ i hi hi'] at h2
  · intro i hi t hti
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hsome _ hi' t hti
    rwa [SchemesCurvesBaseNs4 L₁ L₂ i hi hi'] at h2

private theorem schemes_curves_prop_of_ideal_supp_lem_56 {Z : X.IdealSheafData}
    {M : List X.IdealSheafData} (h : SchemesCurvesBaseNs2 p Z M) {D : X.IdealSheafData}
    (hD : (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    SchemesCurvesBaseNs2 p Z (D :: M) := by
  refine schemes_curves_prop_of_ideal_supp_lem_106 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := h.convex_measure_exists_lem_112 hx
  have hxD : x ∉ (D.support : Set ↥X) := by
    intro hxD
    have hmem : x ∈ (D.support : Set ↥X) ∩ (Z.support : Set ↥X) := ⟨hxD, hx⟩
    rw [hD] at hmem
    exact hmem
  obtain ⟨V, hVU, hxV, h_step_hyp_26468⟩ :
      ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ ∀ y : ↥X, y ∈ V → y ∉ D.support := by
    refine ⟨⟨(U : Set ↥X) ∩ ((D.support : Set ↥X))ᶜ,
        U.2.inter D.support.2.isOpen_compl⟩, ?_, ⟨hxU, hxD⟩, ?_⟩
    · intro y hy
      exact hy.1
    · intro y hy
      exact hy.2
  refine ⟨V, hxV, m, c.core_arithmetic_prop_of_inj_lem hVU, fun i => if i = 0 then none else a (i - 1), S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    cases i with
    | zero => simp at hti
    | succ i' =>
      cases j with
      | zero => simp at matrix_linear_eq_lem_4026
      | succ j' =>
        have hi' : i' < M.length := by
          simp only [List.length_cons] at hi
          omega
        have hj' : j' < M.length := by
          simp only [List.length_cons] at hj
          omega
        have h_le_hyp_12980 : a i' = some t := by simpa using hti
        have h_eq_hyp_568 : a j' = some t := by simpa using matrix_linear_eq_lem_4026
        have heq := hinj i' hi' j' hj' t h_le_hyp_12980 h_eq_hyp_568
        omega
  · intro i hi hni
    cases i with
    | zero =>
      refine (supp_mem_of_ideal_scheme_lem_16 _ V).mpr ?_
      intro y hy
      exact h_step_hyp_26468 y hy
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = none := by simpa using hni
      have key : idealSchemeIdealDef_4 (M[i']'hi') U = ⊤ := hnone i' hi' ha
      show idealSchemeIdealDef_4 (M[i']'hi') V = ⊤
      rw [schemes_curves_eq_of_ideal_scheme_lem_158 _ hVU, key]
      simp
  · intro i hi t hti
    cases i with
    | zero => simp at hti
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = some t := by simpa using hti
      have key : idealSchemeIdealDef_4 (M[i']'hi') U = c.mvpolyPolyIdealDef_54 {t} := hsome i' hi' t ha
      show idealSchemeIdealDef_4 (M[i']'hi') V = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {t}
      rw [schemes_curves_eq_of_ideal_scheme_lem_158 _ hVU, key, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_564]
  · rw [schemes_curves_eq_of_ideal_scheme_lem_158 _ hVU, hZU, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_564]

theorem SchemesCurvesBaseNs2.schemes_curves_prop_of_ideal_supp_lem_8 {Z : X.IdealSheafData} {N : List X.IdealSheafData}
    (h : SchemesCurvesBaseNs2 p Z N) {L : List X.IdealSheafData}
    (hL : ∀ D ∈ L, (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    SchemesCurvesBaseNs2 p Z (L ++ N) := by
  revert hL
  induction L with
  | nil =>
      intro _
      exact h
  | cons D L ih =>
      intro hL
      exact schemes_curves_prop_of_ideal_supp_lem_56
        (ih fun E hE => hL E (List.mem_cons.mpr (Or.inr hE)))
        (hL D (List.mem_cons.mpr (Or.inl rfl)))

end Base

namespace SchemesCurvesDataNs

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem schemes_curves_eq_lem_14 (u : SchemesCurvesDataNs p I m E) (t : ℕ) (ht : t ≤ u.length) :
    (u.boundary t).length = E.length + t := by
  revert ht
  induction t with
  | zero =>
      intro _
      simp [u.boundary_zero]
  | succ j ih =>
      intro ht
      have hj : j < u.length := ht
      rw [u.prop_fld_34 j hj, List.length_append, List.length_map, ih (le_of_lt hj)]
      simp only [List.length_cons, List.length_nil]
      omega

theorem schemes_curves_lt_lem_140 (u : SchemesCurvesDataNs p I m E) {t : ℕ} (ht : t ≤ u.length)
    {i : ℕ} (hi : i < E.length) : i < (u.boundary t).length := by
  rw [u.schemes_curves_eq_lem_14 t ht]
  omega

theorem schemes_curves_eq_lem_486 (u : SchemesCurvesDataNs p I m E) {t : ℕ} (ht : t < u.length)
    (n : ℕ) (hn : n ≤ (u.boundary t).length) :
    (u.boundary (t + 1)).drop n =
      ((u.boundary t).drop n).map (idealIdealSchemeDef_4 (u.map t) (u.center t)) ++
        [idealIdealSchemeDef_24 (u.map t) (u.center t)] := by
  have hlen : n ≤ ((u.boundary t).map (idealIdealSchemeDef_4 (u.map t) (u.center t))).length := by
    rw [List.length_map]
    exact hn
  rw [u.prop_fld_34 t ht, List.drop_append_of_le_length hlen, ← List.map_drop]

theorem supp_mem_lem_46 (u : SchemesCurvesDataNs p I m E)
    (hN : ∀ i ≤ u.length, IsLocallyNoetherian (u.obj i)) {t : ℕ} (ht : t < u.length) :
    ⇑(u.map t) ⁻¹' (⋃ D ∈ u.boundary t, (D.support : Set ↥(u.obj t))) ⊆
      ⋃ D ∈ u.boundary (t + 1), (D.support : Set ↥(u.obj (t + 1))) := by
  have h_step_hyp_54414 : IsLocallyNoetherian (u.obj (t + 1)) := hN (t + 1) ht
  intro x hx
  obtain ⟨D, hD, h_step_hyp_6432⟩ := Set.mem_iUnion₂.mp (Set.mem_preimage.mp hx)
  have hxD : ⇑(u.map t) x ∈ ((D.support : Set ↥(u.obj t))) := h_step_hyp_6432
  by_cases hc : ⇑(u.map t) x ∈ ((u.center t).support : Set ↥(u.obj t))
  · have hmem : idealIdealSchemeDef_24 (u.map t) (u.center t) ∈ u.boundary (t + 1) := by
      rw [u.prop_fld_34 t ht, List.mem_append]
      exact Or.inr (List.mem_singleton_self _)
    have h2 : x ∈ ((idealIdealSchemeDef_24 (u.map t) (u.center t)).support : Set ↥(u.obj (t + 1))) := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_404]
      have h_zmod_eq_hyp_14 : ((((u.center t).comap (u.map t)).support) : Set ↥(u.obj (t + 1)))
          = ⇑(u.map t) ⁻¹' ((u.center t).support : Set ↥(u.obj t)) := by
        simp
      rw [h_zmod_eq_hyp_14]
      exact hc
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩
  · have hmem : idealIdealSchemeDef_4 (u.map t) (u.center t) D ∈ u.boundary (t + 1) := by
      rw [u.prop_fld_34 t ht, List.mem_append]
      refine Or.inl ?_
      rw [List.mem_map]
      exact ⟨D, hD, rfl⟩
    have h2 : x ∈ ((idealIdealSchemeDef_4 (u.map t) (u.center t) D).support : Set ↥(u.obj (t + 1))) := by
      rw [supp_eq_of_ideal_scheme_lem_36 (u.map t) (u.center t) D]
      exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hxD hc))
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_712 {Y Y' : Scheme.{u}} {π : Y' ⟶ Y}
    {Z : Y.IdealSheafData} (h : SchemesCurvesNs742 π Z) (n : ℕ) {A B : Y'.IdealSheafData}
    (e : idealIdealSchemeDef_24 π Z ^ n * A = idealIdealSchemeDef_24 π Z ^ n * B) : A = B := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_404] at e
  exact schemes_curves_eq_of_ideal_scheme_lem_1070 h.1 n e

private theorem schemes_curves_eq_lem_1580 (u : SchemesCurvesDataNs p I m E) (i : ℕ) :
    u.proj i = u.toSchemesCurvesNs430.proj i := by
  induction i with
  | zero => rw [u.proj_zero, SchemesCurvesNs430.schemes_curves_eq_lem_10]
  | succ j ih => rw [u.schemes_curves_eq_lem_1588 j, SchemesCurvesNs430.schemes_curves_eq_lem_1588, ih]

private theorem schemes_curves_le_lem_318 (u : SchemesCurvesDataNs p I m E) :
    ∀ i, i ≤ u.length → u.toSchemesCurvesNs430.idealAbsDef_24 E i = u.boundary i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462, u.boundary_zero]
  | succ j ih =>
      intro hj
      have h_lt_hyp_788 : j < u.length := hj
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144, ih (le_of_lt h_lt_hyp_788), u.prop_fld_34 j h_lt_hyp_788]

private theorem schemes_curves_le_lem_252 (u : SchemesCurvesDataNs p I m E) :
    ∀ i, i ≤ u.length → u.toSchemesCurvesNs430.idealAbsDef_8 I m i = u.ideal i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130, u.matrix_linear_eq_zero_of_mvpoly_poly_lem_48]
  | succ j ih =>
      intro hj
      have h_lt_hyp_788 : j < u.length := hj
      have h_mem_hyp_962 : u.toSchemesCurvesNs430.idealAbsDef_8 I m j = u.ideal j := ih (le_of_lt h_lt_hyp_788)
      have hex : ∃ B : (u.obj (j + 1)).IdealSheafData,
          idealIdealSchemeDef_24 (u.map j) (u.center j) ^ m * B =
            (u.toSchemesCurvesNs430.idealAbsDef_8 I m j).comap (u.map j) := by
        refine ⟨u.ideal (j + 1), ?_⟩
        rw [h_mem_hyp_962]
        exact u.prop_fld_1732 j h_lt_hyp_788
      have key := u.toSchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_278 I m j hex
      refine schemes_curves_eq_of_ideal_scheme_lem_712 (u.prop_fld_1030 j h_lt_hyp_788) m ?_
      rw [key, h_mem_hyp_962]
      exact (u.prop_fld_1732 j h_lt_hyp_788).symm

theorem schemes_curves_eq_lem_3018 (u : SchemesCurvesDataNs p I m E) : u.toSchemesCurvesNs430.SchemesCurvesNs808 p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨u.ideal (i + 1), ?_⟩
    rw [schemes_curves_le_lem_252 u i (le_of_lt hi)]
    exact u.prop_fld_1732 i hi
  · intro i hi
    rw [schemes_curves_le_lem_252 u i (le_of_lt hi)]
    exact u.prop_fld_1038 i hi
  · intro i hi
    have h := u.schemes_curves_subset_lem_8 i hi
    rwa [schemes_curves_eq_lem_1580 u i] at h
  · intro i hi
    have h := u.schemes_curves_subset_lem i hi
    rwa [schemes_curves_eq_lem_1580 u i, ← schemes_curves_le_lem_318 u i (le_of_lt hi)] at h

private theorem SchemesCurvesBaseNs6.{v, w} {α : Type v} {β : Type w} (f : α → β) (T : List β) :
    ∀ (L : List α) (i : ℕ), i < L.length → (List.map f L ++ T)[i]? = Option.map f (L[i]?) := by
  intro L
  induction L with
  | nil =>
      intro i hi
      simp at hi
  | cons a L ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < L.length := by
            simp only [List.length_cons] at hi
            omega
          simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ]
          exact ih j hj

private theorem SchemesCurvesBaseNs.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (L : List α) (T : List β) (i : ℕ) (hi : i < L.length)
    (hi' : i < (List.map f L ++ T).length) :
    (List.map f L ++ T)[i]'hi' = f (L[i]'hi) := by
  have h := SchemesCurvesBaseNs6 f T L i hi
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h
  simpa using h

theorem supp_le_lem_34 (u : SchemesCurvesDataNs p I m E)
    (hdesc : ∀ t < u.length,
      IsIdealAbsIdealIffPred2 (u.ideal (t + 1)) m ⊆ ⇑(u.map t) ⁻¹' IsIdealAbsIdealIffPred2 (u.ideal t) m)
    {i : ℕ} (hi : i < E.length) {r : ℕ} (hr : r ≤ u.length)
    (hsep : IsIdealAbsIdealIffPred2 (u.ideal r) m ∩
        ((((u.boundary r)[i]'(u.schemes_curves_lt_lem_140 hr hi)).support :
          Set ↥(u.obj r))) = ∅) :
    ∀ t, r ≤ t → ∀ ht : t ≤ u.length,
      IsIdealAbsIdealIffPred2 (u.ideal t) m ∩
        ((((u.boundary t)[i]'(u.schemes_curves_lt_lem_140 ht hi)).support :
          Set ↥(u.obj t))) = ∅ := by
  intro t log_height_finrank_eq_zero_of_mvpoly_poly_lem
  induction t, log_height_finrank_eq_zero_of_mvpoly_poly_lem using Nat.le_induction with
  | base =>
      intro ht
      exact hsep
  | succ t log_height_finrank_eq_zero_of_mvpoly_poly_lem ih =>
      intro ht
      have h_lt_hyp_1672 : t < u.length := ht
      have ihy := ih (le_of_lt h_lt_hyp_1672)
      have hxl : i < (u.boundary t).length :=
        u.schemes_curves_lt_lem_140 (le_of_lt h_lt_hyp_1672) hi
      have h_eq_hyp_3682 : i < (List.map (idealIdealSchemeDef_4 (u.map t) (u.center t)) (u.boundary t)
          ++ [idealIdealSchemeDef_24 (u.map t) (u.center t)]).length := by
        rw [List.length_append, List.length_map]
        omega
      have h_step_hyp_9888 : (u.boundary (t + 1))[i]'(u.schemes_curves_lt_lem_140 ht hi)
          = idealIdealSchemeDef_4 (u.map t) (u.center t) ((u.boundary t)[i]'hxl) := by
        refine Eq.trans (List.getElem_of_eq (u.prop_fld_34 t h_lt_hyp_1672)
          (u.schemes_curves_lt_lem_140 ht hi)) ?_
        exact SchemesCurvesBaseNs (idealIdealSchemeDef_4 (u.map t) (u.center t))
          (u.boundary t) [idealIdealSchemeDef_24 (u.map t) (u.center t)] i hxl h_eq_hyp_3682
      refine Set.eq_empty_of_subset_empty ?_
      rintro x ⟨hx1, hx2⟩
      rw [h_step_hyp_9888] at hx2
      have h_step_hyp_8388 : ⇑(u.map t) x ∈ IsIdealAbsIdealIffPred2 (u.ideal t) m :=
        Set.mem_preimage.mp (hdesc t h_lt_hyp_1672 hx1)
      have h_supp_mem_hyp_6 : ⇑(u.map t) x ∈ ((((u.boundary t)[i]'hxl).support : Set ↥(u.obj t))) :=
        Set.mem_preimage.mp
          (supp_subset_of_ideal_scheme_lem_30 (u.map t) (u.center t)
            ((u.boundary t)[i]'hxl) hx2)
      have hfalse : (⇑(u.map t) x) ∈ (∅ : Set ↥(u.obj t)) := by
        rw [← ihy]
        exact Set.mem_inter h_step_hyp_8388 h_supp_mem_hyp_6
      simp at hfalse

end SchemesCurvesDataNs

end SchemesCurvesNs936

end

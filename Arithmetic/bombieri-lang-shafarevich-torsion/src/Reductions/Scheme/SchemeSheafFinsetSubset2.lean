import Mathlib
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem comap_subset_of_scheme_sheaf_lem_9 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) :
    ((D.comap π).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  simp

theorem subset_of_scheme_sheaf_lem_28 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    ((schemeSheafDef_9 π Z D).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  refine subset_trans ?_ (comap_subset_of_scheme_sheaf_lem_9 π D)
  intro x hx
  have h1 : sheafIdealDef (schemeSheafDef_9 π Z D) x ≠ ⊤ :=
    (iff_of_sheaf_lem_13 (schemeSheafDef_9 π Z D) x).mp hx
  have h2 : sheafIdealDef (D.comap π) x ≤ sheafIdealDef (schemeSheafDef_9 π Z D) x :=
    le_of_sheaf_lem_7 (comap_le_of_scheme_sheaf_lem_15 π Z D) x
  have h3 : sheafIdealDef (D.comap π) x ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff] at h2
    exact h1 h2
  exact (iff_of_sheaf_lem_13 (D.comap π) x).mpr h3

section Base

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

@[simp]
theorem AuxNs4495.aux_eq_lem_4568 {U : X.Opens} {n : ℕ} (c : AuxNs4495 p U n)
    {V : X.Opens} (hVU : V ≤ U) :
    (c.aux_decl_105 hVU).map = X.homOfLE hVU ≫ c.map :=
  c.aux_lem_442 hVU

theorem AuxNs4495.comap_eq_of_finset_lem_6 {U : X.Opens} {n : ℕ} (c : AuxNs4495 p U n)
    {V : X.Opens} (hVU : V ≤ U) (S : Finset (Fin n)) :
    (c.aux_decl_105 hVU).finsetDef_119 S = (c.finsetDef_119 S).comap (X.homOfLE hVU) := by
  rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.comap_eq_of_scheme_finset_lem_2, c.aux_lem_442 hVU]
  simp only [Scheme.IdealSheafData.comap_comp]

private theorem SchemeSheafNs27.{v} {α : Type v} (L₂ : List α) :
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

private theorem SchemeSheafNs21.{v} {α : Type v} (L₁ L₂ : List α) (i : ℕ)
    (hi : i < L₂.length) (hi' : L₁.length + i < (L₁ ++ L₂).length) :
    (L₁ ++ L₂)[L₁.length + i]'hi' = L₂[i]'hi := by
  have h1 := SchemeSheafNs27 L₂ L₁ i
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h1
  exact Option.some.inj h1

theorem AuxNs3933.of_sheaf_list_lem_42 {Z : X.IdealSheafData} {L₁ L₂ : List X.IdealSheafData}
    (h : AuxNs3933 p Z (L₁ ++ L₂)) : AuxNs3933 p Z L₂ := by
  refine of_scheme_sheaf_lem_299 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, aux_sym_5944⟩ := h.aux_lem_7012 hx
  refine ⟨U, hxU, m, c, fun i => a (L₁.length + i), S, ?_, ?_, ?_, aux_sym_5944⟩
  · intro i hi j hj t hti aux_sym_3332
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have hj' : L₁.length + j < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have heq := hinj _ hi' _ hj' t hti aux_sym_3332
    omega
  · intro i hi hni
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hnone _ hi' hni
    rwa [SchemeSheafNs21 L₁ L₂ i hi hi'] at h2
  · intro i hi t hti
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hsome _ hi' t hti
    rwa [SchemeSheafNs21 L₁ L₂ i hi hi'] at h2

private theorem of_sheaf_list_lem_33 {Z : X.IdealSheafData}
    {M : List X.IdealSheafData} (h : AuxNs3933 p Z M) {D : X.IdealSheafData}
    (hD : (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    AuxNs3933 p Z (D :: M) := by
  refine of_scheme_sheaf_lem_299 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := h.aux_lem_7012 hx
  have hxD : x ∉ (D.support : Set ↥X) := by
    intro hxD
    have hmem : x ∈ (D.support : Set ↥X) ∩ (Z.support : Set ↥X) := ⟨hxD, hx⟩
    rw [hD] at hmem
    exact hmem
  obtain ⟨V, hVU, hxV, h_step_23407⟩ :
      ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ ∀ y : ↥X, y ∈ V → y ∉ D.support := by
    refine ⟨⟨(U : Set ↥X) ∩ ((D.support : Set ↥X))ᶜ,
        U.2.inter D.support.2.isOpen_compl⟩, ?_, ⟨hxU, hxD⟩, ?_⟩
    · intro y hy
      exact hy.1
    · intro y hy
      exact hy.2
  refine ⟨V, hxV, m, c.aux_decl_105 hVU, fun i => if i = 0 then none else a (i - 1), S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti aux_sym_3332
    cases i with
    | zero => simp at hti
    | succ i' =>
      cases j with
      | zero => simp at aux_sym_3332
      | succ j' =>
        have hi' : i' < M.length := by
          simp only [List.length_cons] at hi
          omega
        have hj' : j' < M.length := by
          simp only [List.length_cons] at hj
          omega
        have h_step_46736 : a i' = some t := by simpa using hti
        have h_step_3482 : a j' = some t := by simpa using aux_sym_3332
        have heq := hinj i' hi' j' hj' t h_step_46736 h_step_3482
        omega
  · intro i hi hni
    cases i with
    | zero =>
      refine (iff_of_scheme_sheaf_lem_37 _ V).mpr ?_
      intro y hy
      exact h_step_23407 y hy
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = none := by simpa using hni
      have key : schemeSheafComapDef_13 (M[i']'hi') U = ⊤ := hnone i' hi' ha
      show schemeSheafComapDef_13 (M[i']'hi') V = ⊤
      rw [comap_eq_of_scheme_sheaf_lem_30 _ hVU, key]
      simp
  · intro i hi t hti
    cases i with
    | zero => simp at hti
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = some t := by simpa using hti
      have key : schemeSheafComapDef_13 (M[i']'hi') U = c.finsetDef_119 {t} := hsome i' hi' t ha
      show schemeSheafComapDef_13 (M[i']'hi') V = (c.aux_decl_105 hVU).finsetDef_119 {t}
      rw [comap_eq_of_scheme_sheaf_lem_30 _ hVU, key, AuxNs4495.comap_eq_of_finset_lem_6]
  · rw [comap_eq_of_scheme_sheaf_lem_30 _ hVU, hZU, AuxNs4495.comap_eq_of_finset_lem_6]

theorem AuxNs3933.of_sheaf_list_lem_6 {Z : X.IdealSheafData} {N : List X.IdealSheafData}
    (h : AuxNs3933 p Z N) {L : List X.IdealSheafData}
    (hL : ∀ D ∈ L, (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    AuxNs3933 p Z (L ++ N) := by
  revert hL
  induction L with
  | nil =>
      intro _
      exact h
  | cons D L ih =>
      intro hL
      exact of_sheaf_list_lem_33
        (ih fun E hE => hL E (List.mem_cons.mpr (Or.inr hE)))
        (hL D (List.mem_cons.mpr (Or.inl rfl)))

end Base

namespace AuxNs3839

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem aux_eq_lem_52 (u : AuxNs3839 p I m E) (t : ℕ) (ht : t ≤ u.length) :
    (u.boundary t).length = E.length + t := by
  revert ht
  induction t with
  | zero =>
      intro _
      simp [u.boundary_zero]
  | succ j ih =>
      intro ht
      have hj : j < u.length := ht
      rw [u.fld_44 j hj, List.length_append, List.length_map, ih (le_of_lt hj)]
      simp only [List.length_cons, List.length_nil]
      omega

theorem aux_lt_lem_1191 (u : AuxNs3839 p I m E) {t : ℕ} (ht : t ≤ u.length)
    {i : ℕ} (hi : i < E.length) : i < (u.boundary t).length := by
  rw [u.aux_eq_lem_52 t ht]
  omega

theorem aux_lem_4124 (u : AuxNs3839 p I m E) {t : ℕ} (ht : t < u.length)
    (n : ℕ) (hn : n ≤ (u.boundary t).length) :
    (u.boundary (t + 1)).drop n =
      ((u.boundary t).drop n).map (schemeSheafDef_9 (u.map t) (u.center t)) ++
        [schemeSheafComapDef_21 (u.map t) (u.center t)] := by
  have hlen : n ≤ ((u.boundary t).map (schemeSheafDef_9 (u.map t) (u.center t))).length := by
    rw [List.length_map]
    exact hn
  rw [u.fld_44 t ht, List.drop_append_of_le_length hlen, ← List.map_drop]

theorem i_union_mem_lem_4 (u : AuxNs3839 p I m E)
    (hN : ∀ i ≤ u.length, IsLocallyNoetherian (u.obj i)) {t : ℕ} (ht : t < u.length) :
    ⇑(u.map t) ⁻¹' (⋃ D ∈ u.boundary t, (D.support : Set ↥(u.obj t))) ⊆
      ⋃ D ∈ u.boundary (t + 1), (D.support : Set ↥(u.obj (t + 1))) := by
  have h_step_48183 : IsLocallyNoetherian (u.obj (t + 1)) := hN (t + 1) ht
  intro x hx
  obtain ⟨D, hD, h_step_5624⟩ := Set.mem_iUnion₂.mp (Set.mem_preimage.mp hx)
  have hxD : ⇑(u.map t) x ∈ ((D.support : Set ↥(u.obj t))) := h_step_5624
  by_cases hc : ⇑(u.map t) x ∈ ((u.center t).support : Set ↥(u.obj t))
  · have hmem : schemeSheafComapDef_21 (u.map t) (u.center t) ∈ u.boundary (t + 1) := by
      rw [u.fld_44 t ht, List.mem_append]
      exact Or.inr (List.mem_singleton_self _)
    have h2 : x ∈ ((schemeSheafComapDef_21 (u.map t) (u.center t)).support : Set ↥(u.obj (t + 1))) := by
      rw [comap_eq_of_scheme_sheaf_lem_77]
      have h_step_12015 : ((((u.center t).comap (u.map t)).support) : Set ↥(u.obj (t + 1)))
          = ⇑(u.map t) ⁻¹' ((u.center t).support : Set ↥(u.obj t)) := by
        simp
      rw [h_step_12015]
      exact hc
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩
  · have hmem : schemeSheafDef_9 (u.map t) (u.center t) D ∈ u.boundary (t + 1) := by
      rw [u.fld_44 t ht, List.mem_append]
      refine Or.inl ?_
      rw [List.mem_map]
      exact ⟨D, hD, rfl⟩
    have h2 : x ∈ ((schemeSheafDef_9 (u.map t) (u.center t) D).support : Set ↥(u.obj (t + 1))) := by
      rw [of_scheme_sheaf_lem_252 (u.map t) (u.center t) D]
      exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hxD hc))
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩

private theorem eq_of_scheme_sheaf_lem_243 {Y Y' : Scheme.{u}} {π : Y' ⟶ Y}
    {Z : Y.IdealSheafData} (h : AuxNs5124 π Z) (n : ℕ) {A B : Y'.IdealSheafData}
    (e : schemeSheafComapDef_21 π Z ^ n * A = schemeSheafComapDef_21 π Z ^ n * B) : A = B := by
  rw [comap_eq_of_scheme_sheaf_lem_77] at e
  exact eq_of_scheme_sheaf_lem_365 h.1 n e

private theorem aux_eq_lem_6397 (u : AuxNs3839 p I m E) (i : ℕ) :
    u.proj i = u.toAuxStruct155.proj i := by
  induction i with
  | zero => rw [u.proj_zero, AuxStruct155.aux_eq_lem_45]
  | succ j ih => rw [u.aux_sym_4439 j, AuxStruct155.aux_sym_4439, ih]

private theorem aux_le_lem_7434 (u : AuxNs3839 p I m E) :
    ∀ i, i ≤ u.length → u.toAuxStruct155.aux_sym_5934 E i = u.boundary i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88, u.boundary_zero]
  | succ j ih =>
      intro hj
      have h_step_19727 : j < u.length := hj
      rw [AuxStruct155.of_scheme_sheaf_lem_39, ih (le_of_lt h_step_19727), u.fld_44 j h_step_19727]

private theorem aux_le_lem_5996 (u : AuxNs3839 p I m E) :
    ∀ i, i ≤ u.length → u.toAuxStruct155.schemeSheafComapDef_4 I m i = u.ideal i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220, u.aux_sym_3230]
  | succ j ih =>
      intro hj
      have h_step_19727 : j < u.length := hj
      have h_step_11902 : u.toAuxStruct155.schemeSheafComapDef_4 I m j = u.ideal j := ih (le_of_lt h_step_19727)
      have hex : ∃ B : (u.obj (j + 1)).IdealSheafData,
          schemeSheafComapDef_21 (u.map j) (u.center j) ^ m * B =
            (u.toAuxStruct155.schemeSheafComapDef_4 I m j).comap (u.map j) := by
        refine ⟨u.ideal (j + 1), ?_⟩
        rw [h_step_11902]
        exact u.fld_2193 j h_step_19727
      have key := u.toAuxStruct155.comap_of_scheme_sheaf_lem_29 I m j hex
      refine eq_of_scheme_sheaf_lem_243 (u.fld_1324 j h_step_19727) m ?_
      rw [key, h_step_11902]
      exact (u.fld_2193 j h_step_19727).symm

theorem aux_sym_8225 (u : AuxNs3839 p I m E) : u.toAuxStruct155.AuxNs5738 p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨u.ideal (i + 1), ?_⟩
    rw [aux_le_lem_5996 u i (le_of_lt hi)]
    exact u.fld_2193 i hi
  · intro i hi
    rw [aux_le_lem_5996 u i (le_of_lt hi)]
    exact u.fld_1330 i hi
  · intro i hi
    have h := u.aux_sym_4760 i hi
    rwa [aux_eq_lem_6397 u i] at h
  · intro i hi
    have h := u.aux_sym_2162 i hi
    rwa [aux_eq_lem_6397 u i, ← aux_le_lem_7434 u i (le_of_lt hi)] at h

private theorem SchemeSheafNs25.{v, w} {α : Type v} {β : Type w} (f : α → β) (T : List β) :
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

private theorem SchemeSheafNs3.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (L : List α) (T : List β) (i : ℕ) (hi : i < L.length)
    (hi' : i < (List.map f L ++ T).length) :
    (List.map f L ++ T)[i]'hi' = f (L[i]'hi) := by
  have h := SchemeSheafNs25 f T L i hi
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h
  simpa using h

theorem aux_le_lem_7158 (u : AuxNs3839 p I m E)
    (hdesc : ∀ t < u.length,
      aux_sym_2398 (u.ideal (t + 1)) m ⊆ ⇑(u.map t) ⁻¹' aux_sym_2398 (u.ideal t) m)
    {i : ℕ} (hi : i < E.length) {r : ℕ} (hr : r ≤ u.length)
    (hsep : aux_sym_2398 (u.ideal r) m ∩
        ((((u.boundary r)[i]'(u.aux_lt_lem_1191 hr hi)).support :
          Set ↥(u.obj r))) = ∅) :
    ∀ t, r ≤ t → ∀ ht : t ≤ u.length,
      aux_sym_2398 (u.ideal t) m ∩
        ((((u.boundary t)[i]'(u.aux_lt_lem_1191 ht hi)).support :
          Set ↥(u.obj t))) = ∅ := by
  intro t aux_sym_1417
  induction t, aux_sym_1417 using Nat.le_induction with
  | base =>
      intro ht
      exact hsep
  | succ t aux_sym_1417 ih =>
      intro ht
      have h_step_40283 : t < u.length := ht
      have ihy := ih (le_of_lt h_step_40283)
      have hxl : i < (u.boundary t).length :=
        u.aux_lt_lem_1191 (le_of_lt h_step_40283) hi
      have h_step_20847 : i < (List.map (schemeSheafDef_9 (u.map t) (u.center t)) (u.boundary t)
          ++ [schemeSheafComapDef_21 (u.map t) (u.center t)]).length := by
        rw [List.length_append, List.length_map]
        omega
      have h_step_8698 : (u.boundary (t + 1))[i]'(u.aux_lt_lem_1191 ht hi)
          = schemeSheafDef_9 (u.map t) (u.center t) ((u.boundary t)[i]'hxl) := by
        refine Eq.trans (List.getElem_of_eq (u.fld_44 t h_step_40283)
          (u.aux_lt_lem_1191 ht hi)) ?_
        exact SchemeSheafNs3 (schemeSheafDef_9 (u.map t) (u.center t))
          (u.boundary t) [schemeSheafComapDef_21 (u.map t) (u.center t)] i hxl h_step_20847
      refine Set.eq_empty_of_subset_empty ?_
      rintro x ⟨hx1, hx2⟩
      rw [h_step_8698] at hx2
      have h_step_7377 : ⇑(u.map t) x ∈ aux_sym_2398 (u.ideal t) m :=
        Set.mem_preimage.mp (hdesc t h_step_40283 hx1)
      have h_step_5980 : ⇑(u.map t) x ∈ ((((u.boundary t)[i]'hxl).support : Set ↥(u.obj t))) :=
        Set.mem_preimage.mp
          (subset_of_scheme_sheaf_lem_28 (u.map t) (u.center t)
            ((u.boundary t)[i]'hxl) hx2)
      have hfalse : (⇑(u.map t) x) ∈ (∅ : Set ↥(u.obj t)) := by
        rw [← ihy]
        exact Set.mem_inter h_step_7377 h_step_5980
      simp at hfalse

end AuxNs3839

end AuxNs6572

end

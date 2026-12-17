import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafIdealEq9
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem comap_eq_of_scheme_sheaf_lem_210 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    Z.comap (V.ι ≫ π) = ⊤ := by
  refine comap_eq_of_scheme_sheaf_lem_177 _ Z fun x => ?_
  show π.base x.1 ∉ Z.support
  exact hV x.2

private theorem comap_eq_of_scheme_sheaf_lem_131 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) (W : X.Opens) :
    schemeSheafComapDef_13 (D.comap π) (π ⁻¹ᵁ W) = (schemeSheafComapDef_13 D W).comap (π ∣_ W) := by
  rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

private theorem aux_eq_lem_52 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length = E.length + 1 := by
  simp

private theorem eq_of_scheme_sheaf_lem_378 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (i : ℕ) (hi : i < E.length)
    {h : i < (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length} :
    (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z])[i]'h
      = schemeSheafDef_9 π Z (E[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi)]
  simp

private theorem eq_of_scheme_sheaf_lem_355 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData)
    {h : E.length < (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length} :
    (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z])[E.length]'h
      = schemeSheafComapDef_21 π Z := by
  rw [List.getElem_append_right (by simp)]
  simp

theorem of_scheme_sheaf_lem_254 {X X₁ : Scheme.{u}} {π : X₁ ⟶ X}
    {Z : X.IdealSheafData} (hπ : AuxNs5124 π Z) (W : X.Opens)
    (hW : ∀ x : X, x ∈ W → x ∉ Z.support) :
    IsIso (π ∣_ W) := by
  have h1 := hπ.aux_decl_105 W
  have h2 : Z.comap (Scheme.Opens.ι W) = ⊤ := by
    refine comap_eq_of_scheme_sheaf_lem_177 _ Z fun x => ?_
    show x.1 ∉ Z.support
    exact hW x.1 x.2
  rw [h2] at h1
  exact h1.of_scheme_sheaf_lem_145

theorem comap_eq_of_scheme_sheaf_lem_162 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) V = schemeSheafComapDef_13 (D.comap π) V := by
  have := of_scheme_sheaf_lem_129 π Z D V
  have aux_sym_5944 : Z.comap (V.ι ≫ π) = ⊤ := comap_eq_of_scheme_sheaf_lem_210 π Z V hV
  rw [eq_of_scheme_sheaf_lem_172 π Z D V, comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp]
  refine Scheme.IdealSheafData.ext ?_
  funext W
  exact comap_eq_of_scheme_sheaf_lem_130 (V.ι ≫ π) Z D W 1 (by simp [aux_sym_5944]) isUnit_one

theorem comap_eq_of_scheme_sheaf_lem_9 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    (V : X₁.Opens) (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) V = schemeSheafComapDef_13 (D.comap π) V := by
  refine comap_eq_of_scheme_sheaf_lem_162 π Z D V ?_
  intro x hx
  exact hV x hx

theorem eq_of_scheme_sheaf_lem_377 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) V = ⊤ := by
  rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_77, ← Scheme.IdealSheafData.comap_comp]
  exact comap_eq_of_scheme_sheaf_lem_210 π Z V hV

theorem eq_of_scheme_sheaf_lem_165 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens)
    (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) V = ⊤ := by
  refine eq_of_scheme_sheaf_lem_377 π Z V ?_
  intro x hx
  exact hV x hx

theorem of_scheme_sheaf_lem_93 {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : AuxNs5124 π Z)
    (h_step_25909 : AuxNs3933 p Z E) (x₁ : X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    AuxNs6368 (π ≫ p) (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]) x₁ := by
  classical
  have h_step_29883 : ∀ D : X.IdealSheafData, QuasiCompact (schemeSheafComapDef_18 π Z D) :=
    fun D => of_scheme_sheaf_lem_53 π Z D
  unfold AuxNs3933 at h_step_25909
  obtain ⟨U, hxU, m, c, a, S, aux_sym_4153, aux_sym_2090, aux_sym_8664, hZU⟩ := h_step_25909 _ hx₁
  have h_step_52958 : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hs, h_step_27773⟩ := mem_of_scheme_sheaf_lem_11 π c S hπ hZU x₁ h_step_52958
  set B := schemeSheafFinsetDef_5 π c S hπ hZU s hs with h_step_18648
  have hlen : (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length = E.length + 1 :=
    aux_eq_lem_52 π Z E
  unfold AuxNs6368
  refine ⟨B.domain, h_step_27773, m, B.aux_sym_7565,
    fun i => if i = E.length then some s else if a i = some s then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti aux_sym_3332
    have h_step_46736 : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have h_step_3482 : (if j = E.length then some s else if a j = some s then none else a j) = some t :=
      aux_sym_3332
    rw [hlen] at hi hj
    by_cases h_step_36107 : i = E.length
    · by_cases h_step_34832 : j = E.length
      · rw [h_step_36107, h_step_34832]
      · exfalso
        rw [if_pos h_step_36107] at h_step_46736
        rw [if_neg h_step_34832] at h_step_3482
        have aux_sym_1270 : s = t := Option.some.inj h_step_46736
        by_cases haj : a j = some s
        · rw [if_pos haj] at h_step_3482
          simp at h_step_3482
        · rw [if_neg haj] at h_step_3482
          exact haj (by rw [h_step_3482, ← aux_sym_1270])
    · by_cases h_step_34832 : j = E.length
      · exfalso
        rw [if_pos h_step_34832] at h_step_3482
        rw [if_neg h_step_36107] at h_step_46736
        have aux_sym_1270 : s = t := Option.some.inj h_step_3482
        by_cases hai : a i = some s
        · rw [if_pos hai] at h_step_46736
          simp at h_step_46736
        · rw [if_neg hai] at h_step_46736
          exact hai (by rw [h_step_46736, ← aux_sym_1270])
      · rw [if_neg h_step_36107] at h_step_46736
        rw [if_neg h_step_34832] at h_step_3482
        by_cases hai : a i = some s
        · rw [if_pos hai] at h_step_46736
          simp at h_step_46736
        · rw [if_neg hai] at h_step_46736
          by_cases haj : a j = some s
          · rw [if_pos haj] at h_step_3482
            simp at h_step_3482
          · rw [if_neg haj] at h_step_3482
            exact aux_sym_4153 i (by omega) j (by omega) t h_step_46736 h_step_3482
  · intro i h hnone
    have h_step_41922 : (if i = E.length then some s else if a i = some s then none else a i) = none :=
      hnone
    have h_step_40890 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_step_36107 : i = E.length
    · rw [if_pos h_step_36107] at h_step_41922
      simp at h_step_41922
    · have hi : i < E.length := by omega
      rw [eq_of_scheme_sheaf_lem_378 π Z E             i hi]
      rw [if_neg h_step_36107] at h_step_41922
      by_cases hai : a i = some s
      · have hD := aux_sym_8664 i hi s hai
        have hres := AuxNs2135.eq_of_sheaf_lem_51 B Z (E[i]'hi) hs hZU s hD
        simpa using hres
      · rw [if_neg hai] at h_step_41922
        exact AuxNs2135.eq_of_sheaf_lem_60       B Z (E[i]'hi) (aux_sym_2090 i hi h_step_41922)
  · intro i h t hti
    have h_step_46736 : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have h_step_40890 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_step_36107 : i = E.length
    · subst h_step_36107
      rw [eq_of_scheme_sheaf_lem_355 π Z E]
      have aux_sym_1270 : s = t := by simpa using h_step_46736
      rw [← aux_sym_1270]
      exact AuxNs2135.eq_of_sheaf_lem_3 B Z hs hZU
    · have hi : i < E.length := by omega
      rw [eq_of_scheme_sheaf_lem_378 π Z E             i hi]
      rw [if_neg h_step_36107] at h_step_46736
      by_cases hai : a i = some s
      · rw [if_pos hai] at h_step_46736
        simp at h_step_46736
      · rw [if_neg hai] at h_step_46736
        have hD := aux_sym_8664 i hi t h_step_46736
        have aux_sym_1270 : t ≠ s := by
          intro hh
          exact hai (by rw [h_step_46736, hh])
        rw [AuxNs2135.eq_of_sheaf_lem_51         B Z (E[i]'hi) hs hZU t hD,
          if_neg aux_sym_1270]

theorem of_scheme_sheaf_lem_291 {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : AuxNs5124 π Z)
    (hE : AuxNs918 p E) (x₁ : X₁) (hx₁ : π.base x₁ ∉ Z.support) :
    AuxNs6368 (π ≫ p) (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]) x₁ := by
  classical
  have h_step_29883 : ∀ D : X.IdealSheafData, QuasiCompact (schemeSheafComapDef_18 π Z D) :=
    fun D => of_scheme_sheaf_lem_53 π Z D
  rw [iff_of_scheme_sheaf_lem_39] at hE
  obtain ⟨h_step_46946, hEpos⟩ := hE
  have hpos := hEpos (π.base x₁)
  unfold AuxNs6368 at hpos
  obtain ⟨U, hxU, m, c, a, aux_sym_4153, aux_sym_2090, aux_sym_8664⟩ := hpos
  have hWU : U ⊓ Z.support.compl ≤ U := inf_le_left
  have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl)) :=
    of_scheme_sheaf_lem_254 hπ (U ⊓ Z.support.compl) (fun x hx => hx.2)
  have hxW : π.base x₁ ∈ U ⊓ Z.support.compl := ⟨hxU, hx₁⟩
  have h_step_29619 : (π ⁻¹ᵁ (U ⊓ Z.support.compl)) ≤ π ⁻¹ᵁ Z.support.compl := fun x hx => hx.2
  have hcs : ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.aux_decl_105 hWU).map) ≫ schemeDef_107 k m
      = (π ⁻¹ᵁ (U ⊓ Z.support.compl)).ι ≫ (π ≫ p) := by
    rw [Category.assoc, (c.aux_decl_105 hWU).fld_2632, ← Category.assoc, morphismRestrict_ι,
      Category.assoc]
  have het : Etale ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.aux_decl_105 hWU).map) := by
    have : IsIso (π ∣_ (U ⊓ Z.support.compl)) := hiso
    have : Etale (c.aux_decl_105 hWU).map := (c.aux_decl_105 hWU).fld_2378
    infer_instance
  have hlen : (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length = E.length + 1 :=
    aux_eq_lem_52 π Z E
  unfold AuxNs6368
  refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl), hxW, m,
    ⟨(π ∣_ (U ⊓ Z.support.compl)) ≫ (c.aux_decl_105 hWU).map, hcs, het⟩,
    fun i => if i = E.length then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti aux_sym_3332
    have h_step_46736 : (if i = E.length then none else a i) = some t := hti
    have h_step_3482 : (if j = E.length then none else a j) = some t := aux_sym_3332
    rw [hlen] at hi hj
    have h_step_36107 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_step_46736
      simp at h_step_46736
    have h_step_34832 : j ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_step_3482
      simp at h_step_3482
    rw [if_neg h_step_36107] at h_step_46736
    rw [if_neg h_step_34832] at h_step_3482
    exact aux_sym_4153 i (by omega) j (by omega) t h_step_46736 h_step_3482
  · intro i h hnone
    have h_step_40890 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_step_36107 : i = E.length
    · subst h_step_36107
      rw [eq_of_scheme_sheaf_lem_355 π Z E]
      exact eq_of_scheme_sheaf_lem_377 π Z _ h_step_29619
    · have hi : i < E.length := by omega
      have h_step_41922 : (if i = E.length then none else a i) = none := hnone
      rw [if_neg h_step_36107] at h_step_41922
      rw [eq_of_scheme_sheaf_lem_378 π Z E             i hi,
        comap_eq_of_scheme_sheaf_lem_162                     π Z (E[i]'hi) _ h_step_29619,
        comap_eq_of_scheme_sheaf_lem_131                     π (E[i]'hi) (U ⊓ Z.support.compl),
        eq_of_scheme_sheaf_lem_278 (E[i]'hi)           hWU (aux_sym_2090 i hi h_step_41922)]
      exact Scheme.IdealSheafData.comap_top _
  · intro i h t hti
    have h_step_46736 : (if i = E.length then none else a i) = some t := hti
    have h_step_40890 : i < E.length + 1 := by rw [hlen] at h; exact h
    have h_step_36107 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_step_46736
      simp at h_step_46736
    have hi : i < E.length := by omega
    rw [if_neg h_step_36107] at h_step_46736
    rw [eq_of_scheme_sheaf_lem_378 π Z E i hi,
      comap_eq_of_scheme_sheaf_lem_162 π Z (E[i]'hi) _ h_step_29619,
      comap_eq_of_scheme_sheaf_lem_131 π (E[i]'hi) (U ⊓ Z.support.compl),
      eq_of_sheaf_finset_lem_3 hWU c (E[i]'hi) {t} (aux_sym_8664 i hi t h_step_46736)]
    simp only [AuxNs4495.comap_eq_of_scheme_finset_lem_2]
    exact (Scheme.IdealSheafData.comap_comp ..).symm

theorem of_scheme_sheaf_lem_56 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (hπ : AuxNs5124 π Z) (hE : AuxNs918 p E)
    (h_step_25909 : AuxNs3933 p Z E) :
    AuxNs918 (π ≫ p) (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]) := by
  classical
  have hat : ∀ x₁ : X₁,
      AuxNs6368 (π ≫ p) (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]) x₁ := by
    intro x₁
    by_cases hx : π.base x₁ ∈ Z.support
    · exact of_scheme_sheaf_lem_93 p π Z E hπ h_step_25909 x₁ hx
    · exact of_scheme_sheaf_lem_291 p π Z E hπ hE x₁ hx
  rw [iff_of_scheme_sheaf_lem_39]
  refine ⟨?_, hat⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine of_sheaf_lem_19 _ fun x₁ => ?_
  have hx := hat x₁
  unfold AuxNs6368 at hx
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hx
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none => exact Or.inl (h2 i hi hai)
  | some t => exact Or.inr ⟨t, h3 i hi t hai⟩

theorem of_scheme_sheaf_lem_159 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (H : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : AuxNs5124 π Z)
    (hE : AuxNs918 p (H :: E)) (h_step_25909 : AuxNs3933 p Z (H :: E)) :
    AuxNs918 (π ≫ p)
      (schemeSheafDef_9 π Z H :: (E.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z])) :=
  of_scheme_sheaf_lem_56 p π Z (H :: E) hπ hE h_step_25909

end AuxNs6572

end

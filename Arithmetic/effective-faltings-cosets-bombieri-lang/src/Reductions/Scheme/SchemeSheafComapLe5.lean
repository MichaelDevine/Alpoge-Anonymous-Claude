import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace AuxStruct71

variable {X Y : Scheme.{u}}

private theorem aux_le_lem_8541 (s : AuxStruct71 X) (t : AuxStruct71 Y)
    (hlen : s.length = t.length)
    (aux_sym_8846 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.aux_sym_316 a ≤ t.aux_sym_316 a := by
  refine s.aux_le_lem_7319 (t.aux_le_lem_6592 a) ?_
  rcases Nat.lt_or_ge (t.aux_sym_316 a) s.length with h | h
  · refine Or.inl ?_
    have hlt : t.aux_sym_316 a < t.length := by rw [← hlen]; exact h
    rcases t.aux_sym_4858 a with hd | hd
    · intro hc
      exact hd ((aux_sym_8846 _ h).1 hc)
    · exact absurd hd (not_le.mpr hlt)
  · exact Or.inr h

theorem aux_eq_lem_9638 (s : AuxStruct71 X) (t : AuxStruct71 Y)
    (hlen : s.length = t.length)
    (aux_sym_8846 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.aux_sym_316 a = t.aux_sym_316 a := by
  refine le_antisymm (aux_le_lem_8541 s t hlen aux_sym_8846 a) ?_
  refine aux_le_lem_8541 t s hlen.symm ?_ a
  intro i hi
  have hi' : i < s.length := by rw [hlen]; exact hi
  exact (aux_sym_8846 i hi').symm

theorem aux_eq_lem_11905 (s : AuxStruct71 X) (t : AuxStruct71 Y)
    (hlen : s.length = t.length)
    (aux_sym_8846 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.auxDef_10513 = t.auxDef_10513 := by
  funext j
  induction j with
  | zero =>
      rw [aux_eq_lem_4528, aux_eq_lem_4528]
      exact aux_eq_lem_9638 s t hlen aux_sym_8846 0
  | succ j ih =>
      rw [aux_eq_lem_7242, aux_eq_lem_7242, ih]
      exact aux_eq_lem_9638 s t hlen aux_sym_8846 _

private theorem aux_le_lem_4550 (s : AuxStruct71 X) (t : AuxStruct71 Y)
    (hlen : s.length = t.length) (h_step_33586 : s.auxDef_10513 = t.auxDef_10513) :
    s.aux_sym_10375 ≤ t.aux_sym_10375 := by
  by_contra hc
  push Not at hc
  have h1 : s.auxDef_10513 t.aux_sym_10375 < s.length := s.aux_lt_lem_726 hc
  have h2 : t.length ≤ t.auxDef_10513 t.aux_sym_10375 := t.aux_le_lem_4497
  rw [← h_step_33586, ← hlen] at h2
  exact absurd h2 (not_le.mpr h1)

theorem aux_eq_lem_13307 (s : AuxStruct71 X) (t : AuxStruct71 Y)
    (hlen : s.length = t.length)
    (aux_sym_8846 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.aux_sym_10375 = t.aux_sym_10375 := by
  have h_step_33586 : s.auxDef_10513 = t.auxDef_10513 := aux_eq_lem_11905 s t hlen aux_sym_8846
  exact le_antisymm (aux_le_lem_4550 s t hlen h_step_33586)
    (aux_le_lem_4550 t s hlen.symm h_step_33586.symm)

end AuxStruct71

private theorem eq_of_scheme_lem_224 {P Q : Scheme.{u}} (m : P ⟶ Q) [IsIso m] {V : Q.Opens}
    {U : P.Opens} (h : m ⁻¹ᵁ V = U) : (inv m) ⁻¹ᵁ U = V := by
  rw [← h, ← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]

private theorem comap_eq_of_scheme_sheaf_lem_24 {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (D : A.IdealSheafData) :
    ∃ m : (D.comap (e ≫ π)).subscheme ⟶ (D.comap π).subscheme,
      IsIso m ∧ m ≫ (D.comap π).subschemeι = (D.comap (e ≫ π)).subschemeι ≫ e := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact Scheme.IdealSheafData.comap_eq_of_scheme_sheaf_lem_62 e (D.comap π)

private theorem eq_of_scheme_sheaf_lem_114 {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (Z D : A.IdealSheafData) :
    ∃ φ : (schemeSheafComapDef_24 (e ≫ π) Z D).toScheme ⟶
        (schemeSheafComapDef_24 π Z D).toScheme,
      IsIso φ ∧ φ ≫ schemeSheafComapDef_18 π Z D
        = schemeSheafComapDef_18 (e ≫ π) Z D ≫ e := by
  obtain ⟨μ, h_step_22677, h_step_11748⟩ := comap_eq_of_scheme_sheaf_lem_24 e π D
  have := h_step_22677
  have hbase : ∀ T : Set B, ⇑μ.base ⁻¹' (⇑(D.comap π).subschemeι.base ⁻¹' T)
      = ⇑(D.comap (e ≫ π)).subschemeι.base ⁻¹' (⇑e.base ⁻¹' T) := by
    intro T
    have h := congrArg (fun m : (D.comap (e ≫ π)).subscheme ⟶ B => ⇑m.base ⁻¹' T) h_step_11748
    simpa [Set.preimage_comp] using h
  have hsupp : (((Z.comap (e ≫ π)).support.compl : C.Opens) : Set C)
      = ⇑e.base ⁻¹' (((Z.comap π).support.compl : B.Opens) : Set B) := by
    have h1 : (((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)
        = ⇑π.base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    have h2 : (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)
        = ⇑(e ≫ π).base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    show (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)ᶜ
        = ⇑e.base ⁻¹' ((((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)ᶜ)
    rw [h1, h2, Set.preimage_compl]
    simp [Set.preimage_comp]
  have h_step_10179 : ⇑μ.base ⁻¹' ((schemeSheafComapDef_24 π Z D :
        ((D.comap π).subscheme).Opens) : Set ((D.comap π).subscheme))
      = ((schemeSheafComapDef_24 (e ≫ π) Z D :
        ((D.comap (e ≫ π)).subscheme).Opens) : Set ((D.comap (e ≫ π)).subscheme)) := by
    rw [comap_of_scheme_sheaf_lem_104, comap_of_scheme_sheaf_lem_104, hbase, hsupp]
  have h_step_1621 : μ ⁻¹ᵁ (schemeSheafComapDef_24 π Z D)
      = schemeSheafComapDef_24 (e ≫ π) Z D := TopologicalSpace.Opens.ext h_step_10179
  have h_step_54907 : (inv μ) ⁻¹ᵁ (schemeSheafComapDef_24 (e ≫ π) Z D)
      = schemeSheafComapDef_24 π Z D := eq_of_scheme_lem_224 μ h_step_1621
  refine ⟨μ.resLE (schemeSheafComapDef_24 π Z D) (schemeSheafComapDef_24 (e ≫ π) Z D)
      h_step_1621.ge, ?_, ?_⟩
  · refine ⟨(inv μ).resLE (schemeSheafComapDef_24 (e ≫ π) Z D)
      (schemeSheafComapDef_24 π Z D) h_step_54907.ge, ?_, ?_⟩
    · rw [← cancel_mono (Scheme.Opens.ι (schemeSheafComapDef_24 (e ≫ π) Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (Scheme.Opens.ι (schemeSheafComapDef_24 π Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [scheme_comap_of_sheaf_lem_3, scheme_comap_of_sheaf_lem_3, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, h_step_11748, ← Category.assoc]

theorem comap_eq_of_scheme_sheaf_lem_33 {A B : Scheme.{u}} (π : B ⟶ A) (D : A.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π ⊤ D)] :
    schemeSheafDef_9 π ⊤ D = D.comap π := by
  have hs : (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) = ∅ := by
    simp
  have hsupp : ((((⊤ : A.IdealSheafData).comap π).support :
        TopologicalSpace.Closeds B) : Set B)
      = ⇑π.base ⁻¹' (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hc : ((((⊤ : A.IdealSheafData).comap π).support.compl : B.Opens) : Set B) = Set.univ := by
    show (((((⊤ : A.IdealSheafData).comap π).support : TopologicalSpace.Closeds B) : Set B))ᶜ
        = Set.univ
    rw [hsupp, hs]
    simp
  have hU : ((schemeSheafComapDef_24 π ⊤ D : ((D.comap π).subscheme).Opens) :
      Set ((D.comap π).subscheme)) = Set.univ := by
    rw [comap_of_scheme_sheaf_lem_104, hc, Set.preimage_univ]
  have hrange : ∀ g : (D.comap π).subscheme ⟶ (D.comap π).subscheme,
      Set.range ⇑g.base
        ⊆ Set.range ⇑(Scheme.Opens.ι (schemeSheafComapDef_24 π ⊤ D)).base := by
    intro g
    rw [Scheme.Opens.range_ι, hU]
    exact Set.subset_univ _
  have : IsIso (Scheme.Opens.ι (schemeSheafComapDef_24 π ⊤ D)) := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (schemeSheafComapDef_24 π ⊤ D)) (𝟙 _)
      (hrange (𝟙 _)), ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rw [← cancel_mono (Scheme.Opens.ι (schemeSheafComapDef_24 π ⊤ D)), Category.assoc,
      IsOpenImmersion.lift_fac, Category.comp_id, Category.id_comp]
  rw [eq_of_scheme_sheaf_lem_222, scheme_comap_of_sheaf_lem_3,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

theorem comap_eq_of_scheme_sheaf_lem_139 {A B C : Scheme.{u}} [IsLocallyNoetherian B]
    [IsLocallyNoetherian C] (e : C ⟶ B) [IsIso e] (π : B ⟶ A) (Z D : A.IdealSheafData)
    (h_step_28436 : AuxNs5124 π Z) :
    schemeSheafDef_9 (e ≫ π) Z D = (schemeSheafDef_9 π Z D).comap e := by
  have : QuasiCompact (schemeSheafComapDef_18 (e ≫ π) Z D) := inferInstance
  have : QuasiCompact (schemeSheafComapDef_18 (e ≫ π) Z D ≫ e) := inferInstance
  obtain ⟨φ, h_step_48137, h_step_35221⟩ := eq_of_scheme_sheaf_lem_114 e π Z D
  have := h_step_48137
  have aux_sym_5181 : (schemeSheafComapDef_18 (e ≫ π) Z D ≫ e).ker
      = (schemeSheafComapDef_18 π Z D).ker :=
    eq_of_scheme_lem_370 _ _ φ h_step_35221
  have h2 := comap_eq_of_scheme_lem_22 (schemeSheafComapDef_18 (e ≫ π) Z D) e
  rw [eq_of_scheme_sheaf_lem_222, eq_of_scheme_sheaf_lem_222, ← h2, aux_sym_5181]

end AuxNs6572

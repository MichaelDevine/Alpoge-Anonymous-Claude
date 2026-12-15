module

public import Proofs.SchemesCurves.AbelianHeightsMatrixDetStruct26

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry Opposite

namespace AbelianVariety

private theorem schemes_curves_le_of_scheme_lem_60 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (hV : ⊤ ≤ P ⁻¹ᵁ V) : ⊤ ≤ P ⁻¹ᵁ U :=
  hV.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hVU)).le

private theorem schemes_curves_eq_of_scheme_lem_370 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (s : Γ(Y, U)) (hV : ⊤ ≤ P ⁻¹ᵁ V) :
    sectionValue P V (Y.presheaf.map (homOfLE hVU).op s) = sectionValue P U s := by
  simp only [sectionValue, hV, schemes_curves_le_of_scheme_lem_60 P hVU hV, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private theorem schemes_curves_eq_of_scheme_lem_460 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (hU : ⊤ ≤ P ⁻¹ᵁ U) (a b : Γ(Y, U)) :
    sectionValue P U (a - b) = sectionValue P U a - sectionValue P U b := by
  simp only [sectionValue, hU, ↓reduceDIte, map_sub]

private theorem schemes_curves_ne_zero_of_scheme_lem_2 {Y : Scheme} (P : Spec (.of ℂ) ⟶ Y) {U : Y.Opens}
    (s : Γ(Y, U)) (hs : ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s) : sectionValue P U s ≠ 0 := by
  rw [← schemes_curves_eq_of_scheme_lem_370 P (Y.basicOpen_le s) s hs]
  simp only [sectionValue, hs, ↓reduceDIte]
  exact (((Y.toRingedSpace.isUnit_res_basicOpen s).map (P.appLE _ ⊤ hs).hom).map
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom).ne_zero

end AbelianVariety

open AbelianVariety in
public theorem schemes_curves_eq_lem_3030 : IsSchemesCurvesEqPred16 := by
  intro hD F _ A σ U t u N M hM matrix_linear_eq_lem_5150 hN f f' h V hV h_nonempty_hyp_18 hf hf'
  obtain ⟨U₁, hU₁, s₁, rfl, hs₁⟩ := hf
  obtain ⟨U₂, hU₂, s₂, rfl, hs₂⟩ := hf'
  have hx₀ := nonempty_preirreducible_inter U₁.isOpen U₂.isOpen ⟨_, hU₁.some.2⟩
    ⟨_, hU₂.some.2⟩
  have hg : genericPoint A.toOver.left ∈ U₁ ⊓ U₂ :=
    ((genericPoint_spec A.toOver.left).mem_open_set_iff (U₁ ⊓ U₂).isOpen).mpr
      (by simpa using hx₀)
  have e₁ := A.toOver.left.presheaf.germ_res_apply (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
    (genericPoint A.toOver.left) hg s₁
  have e₂ := A.toOver.left.presheaf.germ_res_apply (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
    (genericPoint A.toOver.left) hg s₂
  by_contra coeff_ne_zero_of_val_lem
  set r := A.toOver.left.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op s₁ -
    A.toOver.left.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op s₂ with h_step_hyp_7974
  have hr : r ≠ 0 := by
    intro h0
    apply coeff_ne_zero_of_val_lem
    change A.toOver.left.presheaf.germ _ _ _ s₁ = A.toOver.left.presheaf.germ _ _ _ s₂
    rw [← e₁, ← e₂, sub_eq_zero.mp h0]
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.ne_bot_iff_nonempty _ |>.mp
    ((basicOpen_eq_bot_iff r).not.mpr hr)
  obtain ⟨z, hzV, hz⟩ := hD F A σ U t u N M hM matrix_linear_eq_lem_5150 hN _ ⟨⟨x, hx⟩⟩ V hV h_nonempty_hyp_18
  have h_step_hyp_59616 := schemes_curves_le_of_scheme_lem_60 _ (A.toOver.left.basicOpen_le r) hz
  apply schemes_curves_ne_zero_of_scheme_lem_2 _ r hz
  rw [h_step_hyp_7974, schemes_curves_eq_of_scheme_lem_460 _ h_step_hyp_59616, schemes_curves_eq_of_scheme_lem_370 _ _ _ h_step_hyp_59616, schemes_curves_eq_of_scheme_lem_370 _ _ _ h_step_hyp_59616,
    ← (hs₁ z hzV).2, ← (hs₂ z hzV).2, sub_self]

end Arithmetic2.AbelianHeights

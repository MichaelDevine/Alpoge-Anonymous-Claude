module

public import Proofs.MvPolynomial.MvpolyMatrixDet65

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry Opposite

namespace AuxNs6036

private theorem le_of_scheme_lem_38 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (hV : ⊤ ≤ P ⁻¹ᵁ V) : ⊤ ≤ P ⁻¹ᵁ U :=
  hV.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hVU)).le

private theorem eq_of_scheme_lem_174 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (s : Γ(Y, U)) (hV : ⊤ ≤ P ⁻¹ᵁ V) :
    aux_sym_3936 P V (Y.presheaf.map (homOfLE hVU).op s) = aux_sym_3936 P U s := by
  simp only [aux_sym_3936, hV, le_of_scheme_lem_38 P hVU hV, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private theorem eq_of_scheme_lem_212 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (hU : ⊤ ≤ P ⁻¹ᵁ U) (a b : Γ(Y, U)) :
    aux_sym_3936 P U (a - b) = aux_sym_3936 P U a - aux_sym_3936 P U b := by
  simp only [aux_sym_3936, hU, ↓reduceDIte, map_sub]

private theorem ne_zero_of_scheme_complex_lem {Y : Scheme} (P : Spec (.of ℂ) ⟶ Y) {U : Y.Opens}
    (s : Γ(Y, U)) (hs : ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s) : aux_sym_3936 P U s ≠ 0 := by
  rw [← eq_of_scheme_lem_174 P (Y.basicOpen_le s) s hs]
  simp only [aux_sym_3936, hs, ↓reduceDIte]
  exact (((Y.toRingedSpace.isUnit_res_basicOpen s).map (P.appLE _ ⊤ hs).hom).map
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom).ne_zero

end AuxNs6036

open AuxNs6036 in
public theorem aux_lem_24858 : auxDef_554 := by
  intro hD F _ A σ U t u N M hM aux_sym_4200 hN f f' h V hV h_step_30291 hf hf'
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
  by_contra aux_sym_8036
  set r := A.toOver.left.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op s₁ -
    A.toOver.left.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op s₂ with h_step_7004
  have hr : r ≠ 0 := by
    intro h0
    apply aux_sym_8036
    change A.toOver.left.presheaf.germ _ _ _ s₁ = A.toOver.left.presheaf.germ _ _ _ s₂
    rw [← e₁, ← e₂, sub_eq_zero.mp h0]
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.ne_bot_iff_nonempty _ |>.mp
    ((basicOpen_eq_bot_iff r).not.mpr hr)
  obtain ⟨z, hzV, hz⟩ := hD F A σ U t u N M hM aux_sym_4200 hN _ ⟨⟨x, hx⟩⟩ V hV h_step_30291
  have h_step_52757 := le_of_scheme_lem_38 _ (A.toOver.left.basicOpen_le r) hz
  apply ne_zero_of_scheme_complex_lem _ r hz
  rw [h_step_7004, eq_of_scheme_lem_212 _ h_step_52757, eq_of_scheme_lem_174 _ _ _ h_step_52757, eq_of_scheme_lem_174 _ _ _ h_step_52757,
    ← (hs₁ z hzV).2, ← (hs₂ z hzV).2, sub_self]

end aux_sym_5167.aux_sym_6953

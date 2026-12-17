import Proofs.Matrix.MatrixDetSubgroup7

set_option autoImplicit false
noncomputable section
namespace AuxNs383.AuxNs3028
open Matrix aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_sym_94 (l1 : AuxNs382) : AuxNs383.AuxNs3028 := by
  intro g 𝔥 G _ a j w D γ 𝔨 le
  obtain ⟨φ, ψ, h1, h2⟩ := D.rat γ
  have mp : ∀ U V : Set (AuxNs196 g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (submoduleDef_92 U).map ψ = submoduleDef_92 V := fun U V s h => by
    rw [submoduleDef_92, submoduleDef_92, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → submoduleDef_92 (𝔩 : Set (AuxNs196 g ℚ)) ≤ submoduleDef_92 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let h_step_22272 : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : h_step_22272 ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 h_step_22272 le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have aux_sym_1112 := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := submoduleDef_92 𝔥) (q := submoduleDef_92 𝔥) fun Y h => aux_sym_1112.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, aux_sym_5944, e⟩ := aux_sym_1112.ge Y.2
      exact ⟨⟨Z, aux_sym_5944⟩, Subtype.ext e⟩
  refine ⟨h_step_22272, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ aux_sym_108 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, aux_sym_7858⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (aux_sym_7858 γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, aux_sym_5944, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : submoduleDef_92 (𝔥 : Set (AuxNs196 g ℚ))) = ⟨Z, mono _ le aux_sym_5944⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', aux_sym_5944, c'⟩, e⟩

end AuxNs383.AuxNs3028

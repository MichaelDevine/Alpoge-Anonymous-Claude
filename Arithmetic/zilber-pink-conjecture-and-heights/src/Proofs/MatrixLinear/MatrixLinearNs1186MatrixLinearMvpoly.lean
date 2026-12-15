import Proofs.CoreArithmetic.CoreArithmeticNs192MatrixMatrix34

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.MatrixLinearNs1186
open Matrix MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (l1 : coefficientNorm) : CoreArithmeticNs192.MatrixLinearNs1186 := by
  intro g 𝔥 G _ a j w D γ 𝔨 le
  obtain ⟨φ, ψ, h1, h2⟩ := D.rat γ
  have mp : ∀ U V : Set (AbelianHeightsNs14 g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (submoduleDef_216 U).map ψ = submoduleDef_216 V := fun U V s h => by
    rw [submoduleDef_216, submoduleDef_216, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → submoduleDef_216 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) ≤ submoduleDef_216 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let h_step_hyp_25170 : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : h_step_hyp_25170 ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 h_step_hyp_25170 le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have log_sum_prod_exists_lem := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := submoduleDef_216 𝔥) (q := submoduleDef_216 𝔥) fun Y h => log_sum_prod_exists_lem.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, IsConvexMeasureExistsPred82, e⟩ := log_sum_prod_exists_lem.ge Y.2
      exact ⟨⟨Z, IsConvexMeasureExistsPred82⟩, Subtype.ext e⟩
  refine ⟨h_step_hyp_25170, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ IsAbsExistsPred6 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, matrix_linear_eq_lem_9940⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (matrix_linear_eq_lem_9940 γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, IsConvexMeasureExistsPred82, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : submoduleDef_216 (𝔥 : Set (AbelianHeightsNs14 g ℚ))) = ⟨Z, mono _ le IsConvexMeasureExistsPred82⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', IsConvexMeasureExistsPred82, c'⟩, e⟩

end CoreArithmeticNs192.MatrixLinearNs1186

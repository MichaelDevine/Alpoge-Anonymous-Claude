import Proofs.General.AuxDefs10
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealEq
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq7
import Proofs.MvPolynomial.MvpolyPolySubmodule24
set_option autoImplicit false

namespace aux_sym_7646.D
open MvPolynomial aux_sym_7646.B

theorem aux_sym_8878.aux_sym_111 {A Q Z : Type} [CommRing A] [CommRing Q] [CommRing Z] (α : A →+* Q) (β : A →+* Z) (hk : ∀ g, α g = 0 → β g = 0) :
    ∃ (B : Subring Q) (s : B →+* Z), ∀ g, ∃ h : α g ∈ B, s ⟨_, h⟩ = β g :=
  ⟨α.range, α.rangeRestrict.liftOfSurjective α.rangeRestrict_surjective ⟨β, fun g m => hk g (congrArg Subtype.val m)⟩, fun g => ⟨⟨g, rfl⟩,
    α.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv α.rangeRestrict_surjective) _ g⟩⟩

theorem aux_sym_8878.aux_decl_367 {E ι : Type} [Field E] [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤) {T : Set E}
    (aux_sym_3610 : T.Finite) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (y' : ι → K), AuxNs4126 y y' → aeval y' u ≠ 0 →
      ∃ (A : Subring E) (φ : A →+* K), T ⊆ A ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : aeval y P ∈ A, φ ⟨_, h⟩ = aeval y' P := by
  have := aux_sym_3610.fintype
  obtain ⟨u, a, u0, ha⟩ := AuxNs674.den top (Subtype.val : T → E)
  refine ⟨u, u0, fun K _ _ y' s n => ?_⟩
  obtain ⟨Y, aux_sym_3415, rfl⟩ : ∃ Y : Option ι → E, aeval y u * Y none = 1 ∧ Y ∘ some = y :=
    ⟨fun o => o.elim (aeval y u)⁻¹ y, mul_inv_cancel₀ u0, rfl⟩
  obtain ⟨Y', aux_sym_6754, rfl⟩ : ∃ Y : Option ι → K, aeval y' u * Y none = 1 ∧ Y ∘ some = y' :=
    ⟨fun o => o.elim (aeval y' u)⁻¹ y', mul_inv_cancel₀ n, rfl⟩
  obtain ⟨A, φ, h⟩ := aux_sym_8878.aux_sym_111 (aeval Y : _ →ₐ[ℚ] E).toRingHom (aeval Y' : _ →ₐ[ℚ] K).toRingHom (AuxNs674.aux_decl_367 u s aux_sym_3415 aux_sym_6754)
  refine ⟨A, φ, fun z m => ?_, fun P => ?_⟩
  · have : aeval Y (rename some (a ⟨z, m⟩) * X none) ∈ A := (h _).1
    rwa [map_mul, aeval_rename, aeval_X, ← ha, mul_assoc, aux_sym_3415, mul_one] at this
  · rw [← aeval_rename, ← aeval_rename]
    exact h _

theorem aux_sym_8878.aux_sym_1704 {E ι κ : Type} [Field E] [CharZero E] [Finite κ] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤)
    (z : κ → AlgebraicClosure E) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K L : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L]
      (f : K →+* L) (y' : ι → K), AuxNs4126 y y' → aeval y' u ≠ 0 → ∃ (A : Subring (AlgebraicClosure E)) (ψ : A →+* L), (∀ i, z i ∈ A) ∧
        ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap E (AlgebraicClosure E) (aeval y P) ∈ A, ψ ⟨_, h⟩ = f (aeval y' P) := by
  obtain ⟨T, aux_sym_3610, hT⟩ := MvpolyPolyNs18.spec z
  obtain ⟨u, u0, h⟩ := aux_sym_8878.aux_decl_367 top aux_sym_3610
  refine ⟨u, u0, fun K L _ _ _ _ f y' s n => ?_⟩
  obtain ⟨A, φ, a, b⟩ := h K y' s n
  obtain ⟨w, hw⟩ := hT A A.subtype A.subtype_injective (fun t m => ⟨⟨t, a m⟩, rfl⟩) L (f.comp φ)
  obtain ⟨B, ψ, c⟩ := aux_sym_8878.aux_sym_111 (eval₂Hom ((algebraMap E (AlgebraicClosure E)).comp A.subtype) z) (eval₂Hom (f.comp φ) w) hw
  refine ⟨B, ψ, fun i => ?_, fun P => ?_⟩
  · have := (c (X i)).1
    rwa [eval₂Hom_X'] at this
  · obtain ⟨m, e⟩ := b P
    have := c (C ⟨_, m⟩)
    rw [eval₂Hom_C, eval₂Hom_C] at this
    exact this.imp fun _ t => t.trans (congrArg f e)

theorem aux_sym_8878.aux_sym_158 {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L) (v : ι → K) :
    (aeval fun a => f (v a) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom = f.comp (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom :=
  ringHom_ext' (Subsingleton.elim _ _) fun a => by simp

theorem aux_lem_8511 : AuxStruct94 → mvpolyAlgHomAevalDef_24 := by
  intro o N n d E J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw aux_sym_5889 tr aux_sym_3724
  obtain ⟨t, χ, t1, t2, aux_sym_9222⟩ := o.aux_sym_3110 n p _ R' _ tr aux_sym_3724
  obtain ⟨T, aux_sym_3610, hT⟩ := o.fld_11 N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) aux_sym_5889 t1 aux_sym_9222
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := aux_sym_3610.to_subtype
  obtain ⟨v, aux_sym_6589⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, u0, h⟩ := aux_sym_8878.aux_sym_1704 (κ := Fin p ⊕ Option T) top (Sum.elim (fun a => algebraMap E _ (τ a)) fun a => a.elim v Subtype.val)
  refine ⟨u, χ, u0, fun F _ _ y' hy' n0 ⟨_, R, _, _, x₁, g1, aux_sym_6713, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, aux_sym_4469, hP⟩ := h F (AlgebraicClosure F) (algebraMap F _) y' hy' (left_ne_zero_of_mul n0)
  obtain ⟨μ, ν, e1, e2, aux_sym_7858, aux_sym_755⟩ := AuxNs760.aux_lem_28350 (algebraMap E (AlgebraicClosure E)) (algebraMap F (AlgebraicClosure F)) ψ hw
    (right_ne_zero_of_mul n0) (fun a => aux_sym_4469 (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, aux_sym_6083⟩, up⟩ := (o.fld_2073 N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 _ (algebraMap F (AlgebraicClosure F))
  have aux_sym_8244 := (up R₂ j g2 aux_sym_6083).1
  have aux_sym_6595 : aux_sym_10091 ψ (aux_sym_10091 μ G) = aux_sym_10091 (algebraMap F (AlgebraicClosure F)) (aux_sym_347 G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have aux_sym_8197 : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) aux_sym_7858)
  obtain ⟨t', aux_sym_8407, aux_sym_6691⟩ := hT A (aux_sym_10091 μ G) (map ν χ) _ R₂ ψ _ (fun z m => aux_sym_4469 (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) aux_sym_8197 (aux_sym_6595.symm ▸ aux_sym_8244)
  have aux_sym_5404 : map ψ (map ν χ) ≠ 0 := ne_zero_iff.2 ⟨β, by
    rw [← aux_sym_8197, coeff_map] at aux_sym_6589
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, aux_sym_4469 (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext aux_sym_6589)).trans (map_one ψ)))⟩
  rw [map_map, aux_sym_755.trans (aux_sym_8878.aux_sym_158 _ _), ← map_map] at aux_sym_6691 aux_sym_5404
  have aux_sym_5926 : BirationalCaseInternal.auxDef_3164 (aux_decl_279 (gen (aux_sym_10091 (algebraMap F (AlgebraicClosure F)) (aux_sym_347 G y')))) (j ∘ x₁) := ⟨aux_sym_8244.1.2, aux_sym_8244.2⟩
  rw [((o.gen N F _ (aux_sym_347 G y')).2.2.2 _ _).1, (o.field N F _ _).2.1] at aux_sym_5926
  exact ⟨fun z => aux_sym_5404 ((congrArg _ z).trans (map_zero _)), R₂, inferInstance, inferInstance, _, t', aux_sym_5926, aux_sym_6083.2.2.trans aux_sym_6713, aux_sym_8407, aux_sym_6691⟩

end aux_sym_7646.D

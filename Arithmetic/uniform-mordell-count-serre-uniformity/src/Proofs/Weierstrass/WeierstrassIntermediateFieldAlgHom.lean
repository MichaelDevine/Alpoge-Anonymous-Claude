module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField22

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 IntermediateField
open scoped Classical

namespace AuxNs657

variable {F : Type} [Field F] (W : WeierstrassCurve F)

noncomputable def aux_sym_313 : AuxNs3019.auxDef_4766 W → Finset (AlgebraicClosure F)
  | WeierstrassCurve.Affine.Point.zero => ∅
  | WeierstrassCurve.Affine.Point.some x y _ => {x, y}

theorem iff_of_alg_hom_lem_37 (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : AuxNs3019.auxDef_4766 W) : aux_sym_5431 W σ T = T ↔ ∀ a ∈ aux_sym_313 W T, σ a = a := by
  cases T with
  | zero => simp [aux_sym_313]; rfl
  | some x y h =>
    show WeierstrassCurve.Affine.Point.some (σ x) (σ y) _ = _ ↔ _
    simp only [aux_sym_313, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · intro hxy
      injection hxy with h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hx, hy⟩
      simp only [hx, hy]

theorem mem_of_alg_hom_lem_35 (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : AuxNs3019.auxDef_4766 W) (a : AlgebraicClosure F) (ha : a ∈ aux_sym_313 W T) :
    σ a ∈ aux_sym_313 W (aux_sym_5431 W σ T) := by
  cases T with
  | zero => simp [aux_sym_313] at ha
  | some x y h =>
    show σ a ∈ ({σ x, σ y} : Finset _)
    simp only [aux_sym_313, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp

end AuxNs657

open AuxNs657 in
theorem aux_lem_4532 : AuxNs657 := by
  intro hbasis F _ _ W p _ hΔ hp
  obtain ⟨e, ⟨-, he⟩, -⟩ := hbasis F W p hΔ hp
  set S : Finset (AlgebraicClosure F) := Finset.univ.biUnion (fun v => aux_sym_313 W (e v)) with h_step_38171
  have hS : ∀ a, a ∈ S ↔ ∃ T : AuxNs3019.auxDef_4766 W, p • T = 0 ∧ a ∈ aux_sym_313 W T := by
    intro a
    simp only [h_step_38171, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, aux_sym_6589⟩
      refine ⟨e v, ?_, aux_sym_6589⟩
      rw [← map_nsmul]
      convert e.map_zero
      ext i
      simp
    · rintro ⟨T, hT, ha⟩
      obtain ⟨v, rfl⟩ := he T hT
      exact ⟨v, ha⟩
  have hfin : FiniteDimensional F (adjoin F (S : Set (AlgebraicClosure F))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨adjoin F (S : Set (AlgebraicClosure F)), hfin, ?_, fun σ => ?_⟩
  · refine isGalois_iff.2 ⟨inferInstance, normal_iff_forall_map_le'.2 fun σ => ?_⟩
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨T, hT, h_step_22780⟩ := (hS a).1 ha
    refine subset_adjoin F _ (Finset.mem_coe.2 ((hS _).2 ⟨aux_sym_5431 W σ T, ?_, mem_of_alg_hom_lem_35 W σ T a h_step_22780⟩))
    rw [← map_nsmul, hT, map_zero]
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ T hT
      rw [iff_of_alg_hom_lem_37]
      exact fun a ha => hσ a (subset_adjoin F _ (Finset.mem_coe.2 ((hS a).2 ⟨T, hT, ha⟩)))
    · intro hσ x hx
      induction hx using adjoin_induction with
      | mem x hx =>
        obtain ⟨T, hT, ha⟩ := (hS x).1 hx
        exact (iff_of_alg_hom_lem_37 W σ T).1 (hσ T hT) x ha
      | algebraMap x => exact σ.commutes x
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end aux_sym_5167.AuxNs105.aux_sym_66

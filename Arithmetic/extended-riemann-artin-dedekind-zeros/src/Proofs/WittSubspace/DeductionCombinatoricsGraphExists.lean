import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable {Q : Type*} [CommMonoid Q] [Finite Q] [IsCancelMul Q]

private theorem combinatorics_graph_exists_lem (x : Q) : ∃ y, x * y = 1 := by
  have hinj : Function.Injective (fun y : Q => x * y) := fun a b h => mul_left_cancel h
  exact (Finite.injective_iff_surjective.mp hinj) 1

private theorem witt_subspace_eq_lem_1832 (x : Q) : IsUnit x := by
  obtain ⟨y, hy⟩ := combinatorics_graph_exists_lem x
  exact ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩

private noncomputable def schemesCurvesDef_270 (R : Type*) [CommMonoid R] [Finite R] [IsCancelMul R] :
    Rˣ ≃* R :=
  MulEquiv.ofBijective (Units.coeHom R)
    ⟨fun _ _ h => Units.ext h, fun x => ⟨(witt_subspace_eq_lem_1832 x).unit, rfl⟩⟩

omit [IsCancelMul Q] in
private theorem witt_subspace_eq_lem_2184 : Finite Qˣ :=
  Finite.of_injective (fun u : Qˣ => (u : Q)) Units.val_injective

omit [IsCancelMul Q] in
private theorem witt_subspace_eq_lem_2698 : HasEnoughRootsOfUnity ℂ (Monoid.exponent Qˣ) := by
  have := witt_subspace_eq_lem_2184 (Q := Q)
  have : NeZero ((Monoid.exponent Qˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

private theorem card_eq_lem_14 : Nat.card Qˣ = Nat.card Q :=
  Nat.card_congr (schemesCurvesDef_270 Q).toEquiv

theorem core_arithmetic_eq_lem_21582 : Finite (Q →* ℂˣ) := by
  have := witt_subspace_eq_lem_2184 (Q := Q)
  have := witt_subspace_eq_lem_2698 (Q := Q)
  apply Nat.finite_of_card_ne_zero
  rw [Nat.card_congr ((schemesCurvesDef_270 Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, card_eq_lem_14]
  exact Nat.card_pos.ne'

theorem card_eq_lem_150 : Nat.card (Q →* ℂˣ) = Nat.card Q := by
  have := witt_subspace_eq_lem_2184 (Q := Q)
  have := witt_subspace_eq_lem_2698 (Q := Q)
  rw [Nat.card_congr ((schemesCurvesDef_270 Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, card_eq_lem_14]

theorem norm_eq_lem_88 (χ : Q →* ℂˣ) (x : Q) : ‖(χ x : ℂ)‖ = 1 := by
  have := witt_subspace_eq_lem_2184 (Q := Q)
  have hu : (witt_subspace_eq_lem_1832 x).unit ^ Nat.card Qˣ = 1 := pow_card_eq_one'
  have hx : x ^ Nat.card Q = 1 := by
    rw [← card_eq_lem_14 (Q := Q), ← (witt_subspace_eq_lem_1832 x).unit_spec, ← Units.val_pow_eq_pow_val, hu,
      Units.val_one]
  have h2 : (χ x : ℂ) ^ Nat.card Q = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hx, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 Nat.card_pos.ne'

open scoped Classical in
theorem card_eq_of_sum_lem_4 (x : Q) :
    ∑ᶠ χ : Q →* ℂˣ, (χ x : ℂ) = if x = 1 then (Nat.card Q : ℂ) else 0 := by
  have := witt_subspace_eq_lem_2184 (Q := Q)
  have := witt_subspace_eq_lem_2698 (Q := Q)
  have := core_arithmetic_eq_lem_21582 (Q := Q)
  have : Fintype (Q →* ℂˣ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hx
  · subst hx
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, card_eq_lem_150]
  · set u := (witt_subspace_eq_lem_1832 x).unit with h_step_hyp_27284
    have h_step_hyp_61118 : (u : Q) = x := (witt_subspace_eq_lem_1832 x).unit_spec
    have hu : u ≠ 1 := by
      intro h
      apply hx
      rw [← h_step_hyp_61118, h, Units.val_one]
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Qˣ ℂ hu
    set ψ : Q →* ℂˣ := φ.comp (schemesCurvesDef_270 Q).symm.toMonoidHom with h_step_hyp_62774
    have hsymm : (schemesCurvesDef_270 Q).symm x = u := by
      rw [MulEquiv.symm_apply_eq]
      exact h_step_hyp_61118.symm
    have hψ : ψ x ≠ 1 := by
      simp only [h_step_hyp_62774, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, hsymm]
      exact hφ
    have key : (ψ x : ℂ) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = ∑ χ : Q →* ℂˣ, (χ x : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ψ) _ _
        (fun χ => by simp [MonoidHom.mul_apply, Units.val_mul])
    have h0 : ((ψ x : ℂ) - 1) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (Units.val_eq_one.mp (sub_eq_zero.mp h)) hψ
    · exact h

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction

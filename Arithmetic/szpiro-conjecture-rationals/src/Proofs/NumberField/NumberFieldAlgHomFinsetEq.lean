module
public import Proofs.Galois.GaloisNumberFieldMvpoly3

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs6472

theorem aux_eq_lem_13986 {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h := pow_card_eq_one (G := Equiv.Perm (Fin d)) (x := π)
  rwa [Fintype.card_perm, Fintype.card_fin] at h

theorem of_alg_hom_lem_13 {L : Type} [Field L] [NumberField L] (γ : L ≃ₐ[ℚ] L) (c : Fin 3) (z : L) :
    γ (auxDef_3566 c z) = auxDef_3566 c (γ z) := by
  fin_cases c <;> simp [auxDef_3566, map_sub, map_one, map_inv₀]

theorem finset_sum_mem_of_number_field_lem {L : Type} [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (c : Fin 3) (i₀ : Fin d) (k : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : aux_decl_536 ζ x γ π) :
    ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * auxDef_3566 c (x ((π ^ j) i₀))) =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * auxDef_3566 c (x ((π ^ j) i₀)) := by
  set f : ℕ → L := fun j => ζ ^ (j * k) * auxDef_3566 c (x ((π ^ j) i₀)) with hf
  have hp : ∀ j : ℕ, (π ^ (j + 1)) i₀ = π ((π ^ j) i₀) := fun j => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have h_step_10513 : ∀ j, ζ ^ k * γ (f j) = f (j + 1) := by
    intro j
    simp only [hf, map_mul, map_pow, hγ.1, of_alg_hom_lem_13, hγ.2, hp]
    ring
  have hfN : f d.factorial = f 0 := by
    simp only [hf, aux_eq_lem_13986, pow_mul, hζ.pow_eq_one, one_pow, zero_mul, pow_zero,
      Equiv.Perm.one_apply]
  have h1 := Finset.sum_range_succ' f d.factorial
  have h2 := Finset.sum_range_succ f d.factorial
  calc ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, f j)
      = ∑ j ∈ Finset.range d.factorial, ζ ^ k * γ (f j) := by rw [map_sum, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range d.factorial, f (j + 1) := Finset.sum_congr rfl fun j _ => h_step_10513 j
    _ = ∑ j ∈ Finset.range d.factorial, f j := by linear_combination -h1 + h2 + hfN

theorem aux_lem_19205 : numberFieldAlgHomDef_10 := by
  intro L _ _ d ζ x γ b hζ h_step_3829 hγ
  have hsum := finset_sum_mem_of_number_field_lem ζ x γ b.perm b.coord b.start (b.aux_sym_2922 : ℕ) hζ hγ
  have hb : b.aux_sym_363 ζ x = (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.aux_sym_2922 : ℕ)) * auxDef_3566 b.coord (x ((b.perm ^ j) b.start))) +
      (if b.shift then 1 else 0) := rfl
  cases hs : b.shift
  · simp only [AuxNs323.val, hb, hs, Bool.false_eq_true, if_false, add_zero, map_pow]
    conv_rhs => rw [← hsum, mul_pow, ← pow_mul, mul_comm (b.aux_sym_2922 : ℕ), pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  · have hk : (b.aux_sym_2922 : ℕ) = 0 := h_step_3829 hs
    rw [hk, pow_zero, one_mul] at hsum
    simp only [AuxNs323.val, hb, hs, if_true, map_pow, map_add, map_one, hk, hsum]
end aux_sym_5167.aux_sym_10678.AuxNs6472

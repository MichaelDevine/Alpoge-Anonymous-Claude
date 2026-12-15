import Mathlib
import Proofs.AbelianHeights.DeductionAbsPrimeSpectrum

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K : Type} [Field K] [NumberField K]

private theorem witt_subspace_le_lem_608 (r k : ℕ) (hrk : r ≤ k) :
    ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
      ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  omega

private theorem matrix_linear_mem_lem_122 {R : Type*} [Field R] (w : Valuation R (WithZero (Multiplicative ℤ)))
    (c : ℕ → R)
    (hc : ∀ r : ℕ, w (c (r + 1) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (r k : ℕ) :
    w (c (r + k) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : c (r + (k + 1)) - c r = (c (r + k + 1) - c (r + k)) + (c (r + k) - c r) := by
      rw [← add_assoc]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ((hc (r + k)).trans ?_) ih)
    exact witt_subspace_le_lem_608 r (r + k) (by omega)

private theorem closed_abs_le_of_prime_spectrum_lem (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : v.adicCompletion K)
    (g : WithZero (Multiplicative ℤ)) :
    IsClosed {x : v.adicCompletion K | Valued.v (x - a) ≤ g} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
  have coeff_ne_zero_of_val_lem : Valued.v (x - a) ≠ 0 := (lt_of_le_of_lt (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ g) hx).ne'
  have hn := Valued.locally_const coeff_ne_zero_of_val_lem
  have hpre : (fun y => y - a) ⁻¹' {y | Valued.v y = Valued.v (x - a)} ∈ nhds x :=
    (continuous_sub_right a).continuousAt.preimage_mem_nhds hn
  refine Filter.mem_of_superset hpre ?_
  intro y hy
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hy]; exact hx

theorem core_arithmetic_eventually_lem_4 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : ℕ → v.adicCompletion K)
    (hc : ∀ r : ℕ, Valued.v (c (r + 1) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    ∃ s : v.adicCompletion K, ∀ r : ℕ, Valued.v (s - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have matrix_linear_exists_of_deriv_nat_deg_lem := matrix_linear_mem_lem_122 (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))) c hc
  have hcs : CauchySeq c := by
    rw [(Valued.hasBasis_uniformity (v.adicCompletion K) (WithZero (Multiplicative ℤ))).cauchySeq_iff]
    intro γ _
    have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      intro h
      apply γ.ne_zero
      apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
      rw [h, map_zero]
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hγ
    refine ⟨(-(Multiplicative.toAdd a)).toNat + 1, fun m hm n hn => ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [Valuation.restrict_lt_iff_lt_embedding, ← ha]
    set r := (-(Multiplicative.toAdd a)).toNat + 1 with hr
    have h1 : Valued.v (c n - c m) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      have e : c n - c m = (c n - c r) - (c m - c r) := by ring
      rw [e]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact matrix_linear_exists_of_deriv_nat_deg_lem r k
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact matrix_linear_exists_of_deriv_nat_deg_lem r k
    refine lt_of_le_of_lt h1 ?_
    rw [WithZero.coe_lt_coe, ← ofAdd_toAdd a, Multiplicative.ofAdd_lt]
    omega
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨s, fun r => ?_⟩
  have polynomial_rings_eq_lem_148 := closed_abs_le_of_prime_spectrum_lem v (c r) ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
  refine polynomial_rings_eq_lem_148.mem_of_tendsto hs ?_
  rw [Filter.eventually_atTop]
  refine ⟨r, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact matrix_linear_exists_of_deriv_nat_deg_lem r k

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction

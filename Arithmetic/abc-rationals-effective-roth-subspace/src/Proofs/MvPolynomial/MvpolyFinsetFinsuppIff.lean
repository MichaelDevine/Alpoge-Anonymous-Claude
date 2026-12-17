import Mathlib

namespace aux_sym_4781

variable {R σ : Type} [CommRing R]

theorem iff_of_mvpoly_lem_34 (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw (d : σ →₀ ℕ) : Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

theorem of_mvpoly_lem_38 {M : Type} [AddCommMonoid M] {w : σ → M}
    {φ ψ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m)
    (hψ : ψ.IsWeightedHomogeneous w m) : (φ - ψ).IsWeightedHomogeneous w m :=
  hφ.sub hψ

theorem of_mvpoly_lem_134 {M : Type} [AddCommMonoid M] {w : σ → M}
    {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) :
    (-φ).IsWeightedHomogeneous w m :=
  hφ.neg

theorem sum_mem_of_mvpoly_finset_lem_13 {M : Type} [AddCommMonoid M] {w : σ → M} {ι : Type}
    (s : Finset ι) (φ : ι → MvPolynomial σ R) {m : M}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m :=
  MvPolynomial.IsWeightedHomogeneous.sum s φ m h

theorem mvpoly_lem_265 {w : σ → ℤ} {φ : MvPolynomial σ R} {n : ℤ}
    (h : φ.IsWeightedHomogeneous w n) (i : σ) :
    (MvPolynomial.pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have hw := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at hw
  omega

end aux_sym_4781

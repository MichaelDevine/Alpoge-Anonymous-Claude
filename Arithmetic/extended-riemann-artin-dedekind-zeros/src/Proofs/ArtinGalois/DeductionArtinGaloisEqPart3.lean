import Mathlib
import Proofs.ArtinGalois.DeductionArtinGalois718
import Proofs.CoreArithmetic.DeductionMatrixSumEq

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private lemma artin_galois_eq_of_prime_spectrum_lem (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : v.adicCompletion K) (m : M) :
    c ⊗ₜ[K] m = c • ((1 : v.adicCompletion K) ⊗ₜ[K] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma artin_galois_le_lem_2836 (i j : ℤ) (h : i ≤ j) : artinGaloisDef_718 j ≤ artinGaloisDef_718 i := by
  unfold artinGaloisDef_718
  exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (neg_le_neg h))

private lemma artin_galois_eq_zero_lem_594 (i j : ℤ) : artinGaloisDef_718 (i + j) = artinGaloisDef_718 i * artinGaloisDef_718 j := by
  unfold artinGaloisDef_718
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]

private lemma artin_galois_eq_zero_lem_768 (a : WithZero (Multiplicative ℤ)) (h : ∀ j : ℤ, a ≤ artinGaloisDef_718 j) :
    a = 0 := by
  by_contra ha
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  have hb := h (-(Multiplicative.toAdd b) + 1)
  unfold artinGaloisDef_718 at hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_ofAdd] at hb
  omega

theorem artin_galois_iff_of_lin_indep_lem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) :
    ∃ B : Module.Basis Gal(M/K) (v.adicCompletion K) (v.adicCompletion K ⊗[K] M),
      (∀ τ, B τ = 1 ⊗ₜ[K] τ α) ∧ ∀ (j : ℤ) (x : (v.adicCompletion K ⊗[K] M)),
        x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j ↔ ∀ τ, Valued.v (B.repr x τ) ≤ artinGaloisDef_718 j := by
  classical
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b := basisOfLinearIndependentOfCardEqFinrank hα hcard
  let B := Algebra.TensorProduct.basis (v.adicCompletion K) b
  have hB : ∀ τ, B τ = 1 ⊗ₜ[K] τ α := fun τ => by
    simp [B, b, Algebra.TensorProduct.basis_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨B, hB, fun j x => ?_⟩
  have h_step_hyp_27416 : ∀ (c : v.adicCompletion K) τ, B.repr (c ⊗ₜ[K] τ α) = Finsupp.single τ c := by
    intro c τ
    rw [artin_galois_eq_of_prime_spectrum_lem K M v, ← hB, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨c, τ, hc, rfl⟩ := hy
      intro σ
      rw [h_step_hyp_27416, Finsupp.single_apply]
      split_ifs
      · exact hc
      · simp
    | zero => intro σ; simp
    | add y z _ _ hy hz =>
      intro σ
      rw [map_add, Finsupp.add_apply]
      exact (Valuation.map_add _ _ _).trans (max_le (hy σ) (hz σ))
    | neg y _ hy =>
      intro σ
      rw [map_neg, Finsupp.neg_apply, Valuation.map_neg]
      exact hy σ
  · intro hx
    rw [← B.sum_repr x]
    refine AddSubgroup.sum_mem _ fun τ _ => ?_
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, τ, hx τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem artin_galois_mem_lem_742 (α : M) (σ : Gal(M/K)) (j : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j) : arithmeticAction K M (v.adicCompletion K) σ x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j := by
  unfold polynomial_rings_ne_zero_of_matrix_abs_lem at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c, τ, hc, rfl⟩ := hy
    rw [matrix_sum_eq_lem_116]
    exact AddSubgroup.subset_closure ⟨c, σ * τ, hc, by rw [AlgEquiv.mul_apply]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

theorem artin_galois_le_lem_1070 (α : M) {i j : ℤ} (h : i ≤ j) : polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j ≤ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i := by
  unfold polynomial_rings_ne_zero_of_matrix_abs_lem
  refine AddSubgroup.closure_mono ?_
  rintro y ⟨c, τ, hc, rfl⟩
  exact ⟨c, τ, hc.trans (artin_galois_le_lem_2836 i j h), rfl⟩

theorem matrix_linear_mem_lem_158 (α : M) (i j : ℤ) (c : v.adicCompletion K) (hc : Valued.v c ≤ artinGaloisDef_718 i)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j) : c • x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (i + j) := by
  unfold polynomial_rings_ne_zero_of_matrix_abs_lem at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨d, τ, hd, rfl⟩ := hy
    refine AddSubgroup.subset_closure ⟨c * d, τ, ?_, ?_⟩
    · rw [Valuation.map_mul, artin_galois_eq_zero_lem_594]
      exact mul_le_mul' hc hd
    · rw [TensorProduct.smul_tmul', smul_eq_mul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | neg y _ hy => rw [smul_neg]; exact neg_mem hy

theorem artin_galois_eq_zero_of_lin_indep_lem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : ∀ j, x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j) : x = 0 := by
  obtain ⟨B, -, hB⟩ := artin_galois_iff_of_lin_indep_lem (v := v) α hα
  have h : ∀ τ, B.repr x τ = 0 := fun τ =>
    (Valuation.zero_iff _).1 (artin_galois_eq_zero_lem_768 _ fun j => (hB j x).1 (hx j) τ)
  rw [← B.sum_repr x]
  simp [h]

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction

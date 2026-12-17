import Mathlib
import Proofs.NumberField.NumberFieldPlaceValuation23
import Proofs.General.AlgHomEq3

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private lemma eq_of_number_field_lem (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : v.adicCompletion K) (m : M) :
    c ⊗ₜ[K] m = c • ((1 : v.adicCompletion K) ⊗ₜ[K] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma aux_le_lem_7978 (i j : ℤ) (h : i ≤ j) : auxDef_6222 j ≤ auxDef_6222 i := by
  unfold auxDef_6222
  exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (neg_le_neg h))

private lemma aux_eq_lem_10348 (i j : ℤ) : auxDef_6222 (i + j) = auxDef_6222 i * auxDef_6222 j := by
  unfold auxDef_6222
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]

private lemma aux_eq_zero_lem_1669 (a : WithZero (Multiplicative ℤ)) (h : ∀ j : ℤ, a ≤ auxDef_6222 j) :
    a = 0 := by
  by_contra ha
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  have hb := h (-(Multiplicative.toAdd b) + 1)
  unfold auxDef_6222 at hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_ofAdd] at hb
  omega

theorem valuation_iff_of_lin_indep_lem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) :
    ∃ B : Module.Basis Gal(M/K) (v.adicCompletion K) (v.adicCompletion K ⊗[K] M),
      (∀ τ, B τ = 1 ⊗ₜ[K] τ α) ∧ ∀ (j : ℤ) (x : (v.adicCompletion K ⊗[K] M)),
        x ∈ aux_sym_5846 K M v α j ↔ ∀ τ, Valued.v (B.repr x τ) ≤ auxDef_6222 j := by
  classical
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b := basisOfLinearIndependentOfCardEqFinrank hα hcard
  let B := Algebra.TensorProduct.basis (v.adicCompletion K) b
  have hB : ∀ τ, B τ = 1 ⊗ₜ[K] τ α := fun τ => by
    simp [B, b, Algebra.TensorProduct.basis_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨B, hB, fun j x => ?_⟩
  have h_step_24246 : ∀ (c : v.adicCompletion K) τ, B.repr (c ⊗ₜ[K] τ α) = Finsupp.single τ c := by
    intro c τ
    rw [eq_of_number_field_lem K M v, ← hB, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨c, τ, hc, rfl⟩ := hy
      intro σ
      rw [h_step_24246, Finsupp.single_apply]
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

theorem aux_mem_lem_1461 (α : M) (σ : Gal(M/K)) (j : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ aux_sym_5846 K M v α j) : aux_sym_47 K M (v.adicCompletion K) σ x ∈ aux_sym_5846 K M v α j := by
  unfold aux_sym_5846 at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c, τ, hc, rfl⟩ := hy
    rw [aux_eq_lem_9421]
    exact AddSubgroup.subset_closure ⟨c, σ * τ, hc, by rw [AlgEquiv.mul_apply]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

theorem aux_le_lem_3120 (α : M) {i j : ℤ} (h : i ≤ j) : aux_sym_5846 K M v α j ≤ aux_sym_5846 K M v α i := by
  unfold aux_sym_5846
  refine AddSubgroup.closure_mono ?_
  rintro y ⟨c, τ, hc, rfl⟩
  exact ⟨c, τ, hc.trans (aux_le_lem_7978 i j h), rfl⟩

theorem aux_mem_lem_170 (α : M) (i j : ℤ) (c : v.adicCompletion K) (hc : Valued.v c ≤ auxDef_6222 i)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ aux_sym_5846 K M v α j) : c • x ∈ aux_sym_5846 K M v α (i + j) := by
  unfold aux_sym_5846 at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨d, τ, hd, rfl⟩ := hy
    refine AddSubgroup.subset_closure ⟨c * d, τ, ?_, ?_⟩
    · rw [Valuation.map_mul, aux_eq_lem_10348]
      exact mul_le_mul' hc hd
    · rw [TensorProduct.smul_tmul', smul_eq_mul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | neg y _ hy => rw [smul_neg]; exact neg_mem hy

theorem eq_zero_of_lin_indep_lem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : ∀ j, x ∈ aux_sym_5846 K M v α j) : x = 0 := by
  obtain ⟨B, -, hB⟩ := valuation_iff_of_lin_indep_lem (v := v) α hα
  have h : ∀ τ, B.repr x τ = 0 := fun τ =>
    (Valuation.zero_iff _).1 (aux_eq_zero_lem_1669 _ fun j => (hB j x).1 (hx j) τ)
  rw [← B.sum_repr x]
  simp [h]

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288

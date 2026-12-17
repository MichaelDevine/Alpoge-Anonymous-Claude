module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Galois.GaloisNumberFieldPolyLe2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ideal_eq_lem_55 (p : aux_sym_360 L) (a : 𝓞 L) :
    p.1.ι a ^ Ideal.absNorm p.1.aux_decl_50 = p.1.ι a := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  obtain ⟨hN, -, -⟩ := aux_sym_9833.Field.AuxNs305.AuxNs6869.finrank_ideal_le_lem_7 p
  haveI hmax : (RingHom.ker p.1.ι).IsMaximal := (ideal_ring_hom_of_zmod_lem (L := L) (p.1.P : ℕ) p.1.ι).1
  letI : Field (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.field _
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Ideal.absNorm p.1.aux_decl_50 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  have aux_sym_8036 : Ideal.absNorm p.1.aux_decl_50 ≠ 0 := by
    rw [hN]
    exact pow_ne_zero _ p.1.P.2.ne_zero
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (hcard ▸ aux_sym_8036)
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  have h1 := FiniteField.pow_card (Ideal.Quotient.mk (RingHom.ker p.1.ι) a)
  rw [← Nat.card_eq_fintype_card, hcard] at h1
  have h2 := congrArg (RingHom.kerLift p.1.ι) h1
  rwa [map_pow, RingHom.kerLift_mk] at h2

theorem aux_eq_lem_7121 (E : AuxNs3964 L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.aux_sym_2504 ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, E.frob, ih, ← pow_mul, ← pow_succ]

theorem eq_of_alg_hom_lem_111 (E : AuxNs3964 L) (ρ : L ≃ₐ[ℚ] L) (h : ∀ a : 𝓞 L, E.p.1.ι (ρ • a) = E.p.1.ι a) :
    ρ = 1 := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  obtain ⟨σ₀, -, huniq⟩ := eq_of_galois_ring_hom_lem (L := L) (E.p.1.P : ℕ) E.p.2 E.p.1.ι
  have h1 : ∀ x : 𝓞 L, E.p.1.ι ((ρ * E.aux_sym_2504) • x) = E.p.1.ι x ^ (E.p.1.P : ℕ) := fun x => by
    rw [mul_smul, h, E.frob]
  have h2 : ρ * E.aux_sym_2504 = 1 * E.aux_sym_2504 :=
    ((huniq _ h1).trans (huniq _ E.frob).symm).trans (one_mul _).symm
  exact mul_right_cancel h2

theorem card_le_of_ideal_lem_2 (E : AuxNs3964 L) (f : ℕ) (hf : Ideal.absNorm E.p.1.aux_decl_50 = E.P ^ f) :
    E.aux_sym_2504 ^ f = 1 ∧ f ≤ Fintype.card E.w.D := by
  obtain ⟨hN, -, hle⟩ := aux_sym_9833.Field.AuxNs305.AuxNs6869.finrank_ideal_le_lem_7 E.p
  have hfd : aux_sym_504 L E.p.1.P E.p.1.aux_decl_50 = f :=
    Nat.pow_right_injective E.p.1.P.2.two_le (hN.symm.trans hf)
  refine ⟨E.eq_of_alg_hom_lem_111 _ fun a => ?_, ?_⟩
  · rw [aux_eq_lem_7121]
    have h := ideal_eq_lem_55 E.p a
    rwa [hf] at h
  · rw [← Module.finrank_eq_card_basis E.w.b, ← hfd]
    exact hle

theorem eq_of_ring_hom_alg_hom_lem_12 (E : AuxNs3964 L) (τ τ' : L ≃ₐ[ℚ] L)
    (h : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :
    ∃ c : ℕ, τ' = E.aux_sym_2504 ^ c * τ := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  have hm := (Set.ext_iff.mp (place_ring_hom_eq_lem_8 (L := L) (E.p.1.P : ℕ)
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)))
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).mp h.symm
  obtain ⟨i, hi⟩ := hm
  have aux_sym_2202 : ∀ a : 𝓞 L, E.p.1.ι (τ' • a) = E.p.1.ι ((E.aux_sym_2504 ^ (i : ℕ) * τ) • a) := fun a => by
    have hx := RingHom.congr_fun hi a
    simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, iterateFrobenius_def] at hx
    rw [mul_smul, aux_eq_lem_7121, ← hx]
  refine ⟨i, ?_⟩
  have hρ := E.eq_of_alg_hom_lem_111 (τ' * (E.aux_sym_2504 ^ (i : ℕ) * τ)⁻¹) fun b => by
    rw [mul_smul, aux_sym_2202, smul_inv_smul]
  exact mul_inv_eq_one.mp hρ

end aux_sym_10207.AuxNs3964

end


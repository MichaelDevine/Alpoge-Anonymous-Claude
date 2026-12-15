module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.PolynomialRingsNs2332IdealNormIdeal

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ideal_norm_ideal_eq_lem_28 (p : CoreArithmeticNs226 L) (a : 𝓞 L) :
    p.1.ι a ^ Ideal.absNorm p.1.prime_eventually_lem = p.1.ι a := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  obtain ⟨hN, -, -⟩ := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ideal_norm_ideal_finrank_le_lem_8 p
  haveI hmax : (RingHom.ker p.1.ι).IsMaximal := (ideal_prop_of_zmod_lem (L := L) (p.1.P : ℕ) p.1.ι).1
  letI : Field (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.field _
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Ideal.absNorm p.1.prime_eventually_lem := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  have coeff_ne_zero_of_val_lem : Ideal.absNorm p.1.prime_eventually_lem ≠ 0 := by
    rw [hN]
    exact pow_ne_zero _ p.1.P.2.ne_zero
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (hcard ▸ coeff_ne_zero_of_val_lem)
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  have h1 := FiniteField.pow_card (Ideal.Quotient.mk (RingHom.ker p.1.ι) a)
  rw [← Nat.card_eq_fintype_card, hcard] at h1
  have h2 := congrArg (RingHom.kerLift p.1.ι) h1
  rwa [map_pow, RingHom.kerLift_mk] at h2

theorem artin_galois_eq_lem_4426 (E : SchemesCurvesNs564 L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.MatrixLinearNs718 ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, E.frob, ih, ← pow_mul, ← pow_succ]

theorem artin_galois_eq_lem_3902 (E : SchemesCurvesNs564 L) (ρ : L ≃ₐ[ℚ] L) (h : ∀ a : 𝓞 L, E.p.1.ι (ρ • a) = E.p.1.ι a) :
    ρ = 1 := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  obtain ⟨σ₀, -, huniq⟩ := artin_galois_eq_of_galois_discr_lem (L := L) (E.p.1.P : ℕ) E.p.2 E.p.1.ι
  have h1 : ∀ x : 𝓞 L, E.p.1.ι ((ρ * E.MatrixLinearNs718) • x) = E.p.1.ι x ^ (E.p.1.P : ℕ) := fun x => by
    rw [mul_smul, h, E.frob]
  have h2 : ρ * E.MatrixLinearNs718 = 1 * E.MatrixLinearNs718 :=
    ((huniq _ h1).trans (huniq _ E.frob).symm).trans (one_mul _).symm
  exact mul_right_cancel h2

theorem card_le_of_ideal_norm_ideal_lem (E : SchemesCurvesNs564 L) (f : ℕ) (hf : Ideal.absNorm E.p.1.prime_eventually_lem = E.P ^ f) :
    E.MatrixLinearNs718 ^ f = 1 ∧ f ≤ Fintype.card E.w.D := by
  obtain ⟨hN, -, hle⟩ := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ideal_norm_ideal_finrank_le_lem_8 E.p
  have hfd : idealNormIdealIdealDef L E.p.1.P E.p.1.prime_eventually_lem = f :=
    Nat.pow_right_injective E.p.1.P.2.two_le (hN.symm.trans hf)
  refine ⟨E.artin_galois_eq_lem_3902 _ fun a => ?_, ?_⟩
  · rw [artin_galois_eq_lem_4426]
    have h := ideal_norm_ideal_eq_lem_28 E.p a
    rwa [hf] at h
  · rw [← Module.finrank_eq_card_basis E.w.b, ← hfd]
    exact hle

theorem artin_galois_eq_lem_2482 (E : SchemesCurvesNs564 L) (τ τ' : L ≃ₐ[ℚ] L)
    (h : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :
    ∃ c : ℕ, τ' = E.MatrixLinearNs718 ^ c * τ := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  have hm := (Set.ext_iff.mp (abs_zmod_eq_lem_16 (L := L) (E.p.1.P : ℕ)
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)))
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).mp h.symm
  obtain ⟨i, hi⟩ := hm
  have matrix_linear_exists_lem_288 : ∀ a : 𝓞 L, E.p.1.ι (τ' • a) = E.p.1.ι ((E.MatrixLinearNs718 ^ (i : ℕ) * τ) • a) := fun a => by
    have hx := RingHom.congr_fun hi a
    simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, iterateFrobenius_def] at hx
    rw [mul_smul, artin_galois_eq_lem_4426, ← hx]
  refine ⟨i, ?_⟩
  have hρ := E.artin_galois_eq_lem_3902 (τ' * (E.MatrixLinearNs718 ^ (i : ℕ) * τ)⁻¹) fun b => by
    rw [mul_smul, matrix_linear_exists_lem_288, smul_inv_smul]
  exact mul_inv_eq_one.mp hρ

end ArtinDedekindLSeries.SchemesCurvesNs564

end


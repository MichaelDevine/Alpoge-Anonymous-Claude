import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart8

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem artin_galois_prop_of_galois_ideal_lem_4 (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K)) : ArtinGaloisNs2962 K F m 1 :=
  ⟨one_ne_zero, by simp, fun v _ => by simp⟩

private theorem ideal_coprime_ne_of_galois_lem {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K))
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧
      IsCoprime P (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) P = p)
    (I : Ideal (𝓞 K)) : I ≠ ⊥ → IsCoprime I m → ∃ A : Ideal (𝓞 F), A ≠ ⊥ ∧
      IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) A = I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h0; exact absurd Ideal.zero_eq_bot h0
  | h₂ x hx =>
    intro _ _
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨⊤, top_ne_bot, ?_, Ideal.relNorm_top (𝓞 K)⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  | h₃ a p ha hp ih =>
    intro coeff_ne_zero_of_val_lem hcop
    have hp0 : p ≠ ⊥ := fun e => coeff_ne_zero_of_val_lem (by rw [e, Ideal.bot_mul])
    have ha0 : a ≠ ⊥ := fun e => coeff_ne_zero_of_val_lem (by rw [e, Ideal.mul_bot])
    have matrix_linear_eq_lem_7668 : IsCoprime p m := hcop.of_mul_left_left
    have ham : IsCoprime a m := hcop.of_mul_left_right
    have h_step_hyp_17222 : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
    obtain ⟨P, hP0, hPc, h_mem_hyp_3346⟩ := h p h_step_hyp_17222 matrix_linear_eq_lem_7668
    obtain ⟨A, h_ne_zero_hyp_1368, h_step_hyp_34548, hAn⟩ := ih ha0 ham
    refine ⟨P * A, fun e => (Ideal.mul_eq_bot.mp e).elim hP0 h_ne_zero_hyp_1368, hPc.mul_left h_step_hyp_34548, ?_⟩
    rw [map_mul, h_mem_hyp_3346, hAn]

theorem artin_galois_le_of_galois_ideal_lem {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K))
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧
      IsCoprime P (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) P = p) :
    cardIdealDef_2 K F m ≤ 1 := by
  have htop : IsCoprime (⊤ : Ideal (𝓞 F)) (m.map (algebraMap (𝓞 K) (𝓞 F))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have h_step_hyp_7366 : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  let T : SchemesCurvesStruct150 K m := ⟨⊤, top_ne_bot, h_step_hyp_7366⟩
  have key : ∀ I : SchemesCurvesStruct150 K m,
      Quot.mk (fun I J : SchemesCurvesStruct150 K m => IsIdealCoprimeIdealExistsPred K F m I.1 J.1) I = Quot.mk _ T := by
    intro I
    apply Quot.sound
    obtain ⟨A, h_ne_zero_hyp_1368, h_step_hyp_34548, hAn⟩ := ideal_coprime_ne_of_galois_lem m h I.1 I.2.1 I.2.2
    refine ⟨1, 1, ⊤, A, artin_galois_prop_of_galois_ideal_lem_4 K F m, artin_galois_prop_of_galois_ideal_lem_4 K F m, top_ne_bot, h_ne_zero_hyp_1368, htop,
      h_step_hyp_34548, ?_⟩
    simp [Ideal.relNorm_top (𝓞 K), hAn, T]
  have hsub : Subsingleton (Quot fun I J : SchemesCurvesStruct150 K m => IsIdealCoprimeIdealExistsPred K F m I.1 J.1) := by
    refine ⟨fun x y => ?_⟩
    induction x using Quot.ind with
    | mk a =>
      induction y using Quot.ind with
      | mk b => exact (key a).trans (key b).symm
  have : Finite (Quot fun I J : SchemesCurvesStruct150 K m => IsIdealCoprimeIdealExistsPred K F m I.1 J.1) := Finite.of_subsingleton
  exact Finite.card_le_one_iff_subsingleton.2 hsub

theorem ideal_eq_of_galois_lem_10 {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (hab : ∀ a b : Gal(F/K), a * b = b * a)
    {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (h_sum_eq_zero_hyp : ¬ IsInfPlaceIdealIdealExistsPred K F p) (h1 : convexMeasureDef_12 K F p = 1) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ P.under (𝓞 K) = p ∧ Ideal.relNorm (𝓞 K) P = p := by
  obtain ⟨Q, h_eq_hyp_5318, h_le_hyp_1082⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p
  have h_step_hyp_42156 : Q.under (𝓞 K) = p := h_le_hyp_1082.1.symm
  have := h_eq_hyp_5318
  have := h_le_hyp_1082
  have := hp
  have hfr := artin_galois_prop_of_galois_ideal_lem hab hp h_sum_eq_zero_hyp Q h_step_hyp_42156
  rw [h1] at hfr
  have hfin : Finite (𝓞 K ⧸ Q.under (𝓞 K)) := AlgHom.IsArithFrobAt.finite_quotient hfr
  have hx : ∀ x : 𝓞 F ⧸ Q, x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = x := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy := hfr y
    simp only [MulSemiringAction.toAlgHom_apply, one_smul] at hy
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    exact hy
  rw [h_step_hyp_42156] at hx hfin
  set q := Nat.card (𝓞 K ⧸ p) with hq
  have matrix_linear_exists_lem_288 : p ≠ ⊤ := hp.ne_top
  have polynomial_rings_eq_lem_774 : 1 < q := Finite.one_lt_card
  let : Field (𝓞 F ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 F ⧸ Q) := Module.finite_of_finite (𝓞 K ⧸ p)
  let : Fintype (𝓞 F ⧸ Q) := Fintype.ofFinite _
  have hcard : Nat.card (𝓞 F ⧸ Q) ≤ q := by
    have coeff_ne_zero_of_val_lem := FiniteField.X_pow_card_sub_X_ne_zero (K' := 𝓞 F ⧸ Q) polynomial_rings_eq_lem_774
    have hsub : (Finset.univ : Finset (𝓞 F ⧸ Q)).val ⊆ (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F ⧸ Q)).roots := by
      intro a _
      rw [Polynomial.mem_roots coeff_ne_zero_of_val_lem]
      simp [hx a]
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ polynomial_rings_eq_lem_774, Finset.card_univ] at this
    rw [Nat.card_eq_fintype_card]
    exact this
  have deriv_coeff_nat_deg_le_lem_6 : q ^ Q.inertiaDeg (𝓞 K) = Nat.card (𝓞 F ⧸ Q) := by
    have := Ideal.cardQuot_pow_inertiaDeg p Q (R := 𝓞 K)
    simpa [Submodule.cardQuot_apply, hq] using this
  have hf : Q.inertiaDeg (𝓞 K) = 1 := by
    have hpos := Ideal.inertiaDeg_pos Q (𝓞 K)
    by_contra coeff_ne_zero_of_val_lem
    have h2 : 2 ≤ Q.inertiaDeg (𝓞 K) := by omega
    have : q ^ 2 ≤ q ^ Q.inertiaDeg (𝓞 K) := Nat.pow_le_pow_right (by omega) h2
    have : q < q ^ 2 := by nlinarith
    omega
  refine ⟨Q, h_eq_hyp_5318, h_step_hyp_42156, ?_⟩
  rw [Ideal.relNorm_eq_pow_of_isMaximal Q p, hf, pow_one]

end

end ArtinGaloisNs1706

end Deduction

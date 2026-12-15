import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.WittSubspace.DeductionWittSubspaceNePart2
import Proofs.ArtinGalois.DeductionArtinGaloisGaloisPart4

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


private theorem ideal_ne_of_galois_lem [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (h_sum_eq_zero_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K L p)
    (S : Finset (Ideal (𝓞 K)))
    (h_coeff_sum_eq_hyp_2 : ∀ p ∈ S, ArtinGaloisNs1706.convexMeasureDef_12 K L p = 1) (J : Ideal (𝓞 K)) :
    J ≠ ⊥ → (∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S) →
      ∃ B : Ideal (𝓞 L), B ≠ ⊥ ∧ Ideal.relNorm (𝓞 K) B = J := by
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    have := hcyc
    exact (IsCyclic.commGroup (α := Gal(L/K))).mul_comm a b
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ _
    refine ⟨⊤, top_ne_bot, ?_⟩
    rw [Ideal.relNorm_top, Ideal.isUnit_iff.mp hx]
  | h₃ a p ha hp ih =>
    intro hpa hsupp
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have h_step_hyp_17222 : p.IsMaximal :=
      ((Ideal.prime_iff_isPrime hp0).mp hp).isMaximal hp0
    have hpS : p ∈ S := hsupp p h_step_hyp_17222 Ideal.mul_le_left
    obtain ⟨P, _, _, hP⟩ := ArtinGaloisNs1706.ideal_eq_of_galois_lem_10 hab h_step_hyp_17222 (h_sum_eq_zero_hyp p h_step_hyp_17222)
      (h_coeff_sum_eq_hyp_2 p hpS)
    obtain ⟨MatrixLinearNs1932, h_step_hyp_9340, h_step_hyp_42998⟩ := ih ha (fun Q hQ hle => hsupp Q hQ (le_trans Ideal.mul_le_right hle))
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      rw [Ideal.relNorm_bot] at hP
      exact hp0 hP.symm
    refine ⟨P * MatrixLinearNs1932, mul_ne_zero hP0 h_step_hyp_9340, ?_⟩
    rw [map_mul, hP, h_step_hyp_42998]

theorem finrank_eq_of_bij_lem [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (hK : ∀ v : InfinitePlace K, v.IsComplex)
    (h_sum_eq_zero_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K L p)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (polynomial_rings_eq_lem_148 : ArtinGaloisNs1706.WittSubspaceNs1036.IsIdealIdealExistsPred12 K (· ∈ S)) (h_coeff_sum_eq_hyp_2 : ∀ p ∈ S, ArtinGaloisNs1706.convexMeasureDef_12 K L p = 1) :
    Module.finrank K L = 1 := by
  obtain ⟨m₀, hm₀, log_height_le_lem_26, hle⟩ := ArtinGaloisNs1706.witt_subspace_eq_lem_1018 K L hcyc
  have h_step_hyp_48292 : m₀ = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle'⟩ := Ideal.exists_le_maximal m₀ h
    exact h_sum_eq_zero_hyp p hp ((log_height_le_lem_26 p hp).mp hle')
  have h1 := hle ⊤ top_ne_bot (le_of_eq h_step_hyp_48292.symm)
  have h_mem_hyp_3566 : ∀ a : 𝓞 K, a ≠ 0 → ArtinGaloisNs1706.ArtinGaloisNs2962 K L ⊤ a := by
    intro a ha
    refine ⟨ha, Submodule.mem_top, ?_⟩
    intro v _
    exact absurd v.2 (not_isReal_iff_isComplex.mpr (hK v.1))
  have hcop : ∀ B : Ideal (𝓞 L), IsCoprime B ((⊤ : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L))) := by
    intro B
    rw [Ideal.map_top, ← Ideal.one_eq_top]
    exact isCoprime_one_right
  have htop : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) ⊤ := by
    refine ⟨top_ne_bot, ?_⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_right
  have h2 : ArtinGaloisNs1706.cardIdealDef_2 K L ⊤ ≤ 1 := by
    unfold ArtinGaloisNs1706.cardIdealDef_2
    have key : ∀ I : ArtinGaloisNs1706.SchemesCurvesStruct150 K ⊤, ArtinGaloisNs1706.IsIdealCoprimeIdealExistsPred K L ⊤ I.1 ⊤ := by
      intro I
      obtain ⟨J, a, b, ha, hb, matrix_eq_zero_lem_168, heq, hsupp⟩ := polynomial_rings_eq_lem_148 I.1 I.2.1
      obtain ⟨B, hB0, hB⟩ := ideal_ne_of_galois_lem hcyc h_sum_eq_zero_hyp S h_coeff_sum_eq_hyp_2 J matrix_eq_zero_lem_168 hsupp
      refine ⟨a, b, ⊤, B, h_mem_hyp_3566 a ha, h_mem_hyp_3566 b hb, top_ne_bot, hB0, hcop ⊤, hcop B, ?_⟩
      rw [Ideal.relNorm_top, hB, Ideal.mul_top (Ideal.span {a}), Ideal.mul_top (Ideal.span {b} * J), heq]
    have hsub : Subsingleton
        (Quot fun I J : ArtinGaloisNs1706.SchemesCurvesStruct150 K ⊤ => ArtinGaloisNs1706.IsIdealCoprimeIdealExistsPred K L ⊤ I.1 J.1) := by
      constructor
      intro x y
      induction x using Quot.ind with
      | mk I =>
        induction y using Quot.ind with
        | mk J =>
          have e1 : Quot.mk _ I = Quot.mk (fun I J : ArtinGaloisNs1706.SchemesCurvesStruct150 K ⊤ => ArtinGaloisNs1706.IsIdealCoprimeIdealExistsPred K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key I)
          have e2 : Quot.mk _ J = Quot.mk (fun I J : ArtinGaloisNs1706.SchemesCurvesStruct150 K ⊤ => ArtinGaloisNs1706.IsIdealCoprimeIdealExistsPred K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key J)
          rw [e1, e2]
    have : Finite
        (Quot fun I J : ArtinGaloisNs1706.SchemesCurvesStruct150 K ⊤ => ArtinGaloisNs1706.IsIdealCoprimeIdealExistsPred K L ⊤ I.1 J.1) :=
      Finite.of_subsingleton
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  have h3 := Module.finrank_pos (R := K) (M := L)
  omega

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640

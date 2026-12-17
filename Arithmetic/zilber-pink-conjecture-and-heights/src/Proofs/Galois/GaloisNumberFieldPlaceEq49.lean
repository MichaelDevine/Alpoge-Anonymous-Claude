import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.NumberField.NumberFieldPlaceFinrankLe96
import Proofs.NumberField.NumberFieldPlaceFinrankEq45
import Proofs.NumberField.NumberFieldPlaceComplex12
import Proofs.NumberField.NumberFieldPlaceComplexEq5
import Proofs.Galois.GaloisNumberFieldPlaceEq36
import Proofs.Galois.GaloisIntermediateFieldNumberField42
import Proofs.NumberField.NumberFieldPlaceComplex13
import Proofs.NumberField.NumberFieldPlaceComplexLe6
import Proofs.NumberField.NumberFieldPlaceComplex9
import Proofs.Galois.GaloisNumberFieldPlaceEq52

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

open scoped Classical in
theorem finrank_complex_eq_lem (hFE : numberFieldComplexDerivDef) (h_step_37933 : numberFieldComplexDerivDef_5) (hhk : numberFieldComplexDerivDef_4)
    (h_step_26621 : CompletedCharacterGrowth) (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∃ (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ) (a b : (Gal(L/K) →* ℂˣ) → ℕ),
      (∀ ψ ∈ aux_decl_572 K L, Core.complexDerivNormDef_18 (F ψ) (aux_sym_857 hr ψ).aux_sym_184
        (if ψ = 1 then 1 else 0) (a ψ) (b ψ) (if ψ = 1 then |(discr L : ℝ)| else 1)) ∧
      (∀ ψ, a ψ + b ψ = Module.finrank ℚ K) ∧
      Core.auxDef_214 (fun s => ∏ ψ ∈ aux_decl_572 K L, F ψ s) := by
  classical
  have hex : ∀ ψ : Gal(L/K) →* ℂˣ, ψ ≠ 1 → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
      ∀ s : ℂ, 1 < s.re → F s = (aux_sym_857 hr ψ).aux_sym_146 s * (aux_sym_857 hr ψ).complexCoeffDef s :=
    fun ψ hψ => complex_deriv_le_of_number_field_lem hhk h_step_26621 _ (of_complex_lem_582 hr hab hψ)
  let aux_sym_5369 : ℂ → ℂ := fun s =>
    aux_sym_193.aux_sym_7919 hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2)
  let G : (Gal(L/K) →* ℂˣ) → ℂ → ℂ := fun ψ => if h : ψ = 1 then aux_sym_5369 else (hex ψ h).choose
  have aux_sym_4939 : G 1 = aux_sym_5369 := by simp [G]
  have h_step_53658 : ∀ ψ (h : ψ ≠ 1), G ψ = (hex ψ h).choose := fun ψ h => by simp [G, h]
  have aux_sym_8200 : ∀ s, ∏ ψ ∈ aux_decl_572 K L, G ψ s = aux_sym_193.aux_sym_7919 hFE L s :=
    prod_eq_of_complex_deriv_lem hFE hr hab G aux_sym_4939 (fun ψ h => by
      rw [h_step_53658 ψ h]; exact ⟨(hex ψ h).choose_spec.1, (hex ψ h).choose_spec.2.2⟩)
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcard : ∀ c : aux_sym_851 K, c.aux_sym_4017.card ≤ nrRealPlaces K := fun c =>
    (Finset.card_le_univ _).trans_eq rfl
  refine ⟨G, fun ψ => if ψ = 1 then nrRealPlaces K + nrComplexPlaces K else
      nrRealPlaces K - (aux_sym_857 hr ψ).aux_sym_4017.card + nrComplexPlaces K,
    fun ψ => if ψ = 1 then nrComplexPlaces K else
      (aux_sym_857 hr ψ).aux_sym_4017.card + nrComplexPlaces K, ?_, ?_, ?_⟩
  · intro ψ hψ
    by_cases h : ψ = 1
    · subst h
      simp only [ite_true]
      rw [aux_sym_4939]
      have hc : (aux_sym_857 hr (1 : Gal(L/K) →* ℂˣ)).aux_sym_184 =
          fun n => (aux_sym_193.aux_sym_3132 K n : ℂ) := funext (complex_eq_lem_198 hr)
      rw [hc]
      exact complex_of_number_field_lem_2 h_step_37933 hFE h_step_26621 K L
    · simp only [h, ite_false]
      rw [h_step_53658 ψ h]
      obtain ⟨hd, h_step_53778, heq⟩ := (hex ψ h).choose_spec
      refine ⟨hd, h_step_53778, ?_, le_refl 1, ?_, ?_⟩
      · intro s hs
        have h0 : aux_sym_193.aux_sym_7919 hFE L s = 0 := by
          rw [← aux_sym_8200 s]
          exact Finset.prod_eq_zero hψ (by rw [h_step_53658 ψ h]; exact hs)
        exact aux_sym_193.aux_sym_4701 h_step_37933 hFE L h0
      · intro n
        have h1 := aux_sym_851.norm_le_lem_197 (aux_sym_857 hr ψ) n
        have h2 := aux_sym_193.finrank_le_lem_47 (K := K) n
        have hsum : nrRealPlaces K - (aux_sym_857 hr ψ).aux_sym_4017.card + nrComplexPlaces K +
            ((aux_sym_857 hr ψ).aux_sym_4017.card + nrComplexPlaces K) = Module.finrank ℚ K := by
          have := hcard (aux_sym_857 hr ψ); omega
        rw [hsum]
        exact h1.trans h2
      · intro s hs
        have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have aux_sym_398 : (hex ψ h).choose =ᶠ[nhds s]
            fun z => (aux_sym_857 hr ψ).aux_sym_146 z * (aux_sym_857 hr ψ).complexCoeffDef z :=
          Filter.eventually_of_mem (hopen.mem_nhds hs) (fun z hz => heq z hz)
        have hl : logDeriv (hex ψ h).choose s =
            logDeriv (fun z => (aux_sym_857 hr ψ).aux_sym_146 z * (aux_sym_857 hr ψ).complexCoeffDef z) s := by
          simp only [logDeriv_apply, aux_sym_398.deriv_eq, aux_sym_398.eq_of_nhds]
        rw [hl]
        exact card_of_number_field_complex_lem (aux_sym_857 hr ψ) hs
  · intro ψ
    by_cases h : ψ = 1
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]
      have := hcard (aux_sym_857 hr ψ); omega
  · intro s
    simp only [aux_sym_8200]
    exact aux_sym_193.of_number_field_lem_75 hFE L s

end

end AuxNs4586
end AuxNs288

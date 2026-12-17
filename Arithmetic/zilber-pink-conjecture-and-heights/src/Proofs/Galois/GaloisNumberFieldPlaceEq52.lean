import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldPlaceEq36
import Proofs.Galois.GaloisNumberFieldPlaceEq19
import Proofs.Galois.GaloisNumberFieldPlace36
import Proofs.Galois.GaloisNumberFieldPlaceEq50

namespace AuxNs288
namespace AuxNs4586

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem prod_eq_of_complex_deriv_lem (hFE : numberFieldComplexDerivDef) (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ)
    (aux_sym_2568 : F 1 = fun s =>
      aux_sym_193.aux_sym_7919 hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
    (hF : ∀ ψ, ψ ≠ 1 → Differentiable ℂ (F ψ) ∧
      ∀ s : ℂ, 1 < s.re → F ψ s = (aux_sym_857 hr ψ).aux_sym_146 s * (aux_sym_857 hr ψ).complexCoeffDef s)
    (s : ℂ) : ∏ ψ ∈ aux_decl_572 K L, F ψ s = aux_sym_193.aux_sym_7919 hFE L s := by
  classical
  have hK0 : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
  have h_step_14704 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero L)
  have aux_sym_5406 : ∀ z : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
      (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (z / 2) =
      ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) := by
    intro z
    rw [← Complex.mul_cpow_ofReal_nonneg (abs_nonneg _)
      (div_nonneg (abs_nonneg _) (abs_nonneg _)), ← Complex.ofReal_mul, mul_div_cancel₀ _ hK0]
  have key : ∀ z : ℂ, 1 < z.re → ∏ ψ ∈ aux_decl_572 K L, F ψ z = aux_sym_193.aux_sym_7919 hFE L z := by
    intro z hz
    have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ aux_decl_572 K L := by simp [aux_decl_572]
    have h_step_12352 : ∏ ψ ∈ (aux_decl_572 K L).erase 1, F ψ z = ∏ ψ ∈ (aux_decl_572 K L).erase 1,
        (aux_sym_857 hr ψ).aux_sym_146 z * (aux_sym_857 hr ψ).complexCoeffDef z :=
      Finset.prod_congr rfl (fun ψ hψ => (hF ψ (Finset.ne_of_mem_erase hψ)).2 z hz)
    have aux_sym_3753 : F 1 z = z * (z - 1) * ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
        ((aux_sym_857 (K := K) (L := L) hr 1).aux_sym_146 z *
          (aux_sym_857 (K := K) (L := L) hr 1).complexCoeffDef z) := by
      rw [aux_sym_2568]
      simp only
      rw [aux_sym_193.complex_eq_lem_151 hFE K hz, eq_of_complex_lem_264 hr hz, aux_sym_851.aux_sym_146,
        aux_eq_lem_440 hr, ← aux_sym_5406 z]
      simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]
      ring
    rw [← Finset.mul_prod_erase _ _ h1, h_step_12352, aux_sym_3753, mul_assoc,
      Finset.mul_prod_erase _ (fun ψ => (aux_sym_857 hr ψ).aux_sym_146 z * (aux_sym_857 hr ψ).complexCoeffDef z) h1,
      Finset.prod_mul_distrib, complex_prod_mem_lem hr hab z, ← prod_eq_of_complex_lem_8 hr hab hz,
      aux_sym_193.complex_eq_lem_151 hFE L hz]
    ring
  have hdiff : ∀ ψ, Differentiable ℂ (F ψ) := by
    intro ψ
    by_cases h : ψ = 1
    · subst h
      rw [aux_sym_2568]
      refine (aux_sym_193.complex_deriv_lem_117 hFE K).mul (fun z => ?_)
      refine DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero h_step_14704 hK0)
    · exact (hF ψ h).1
  have h_step_30822 : Differentiable ℂ (fun z => ∏ ψ ∈ aux_decl_572 K L, F ψ z) :=
    Differentiable.fun_finsetProd (fun ψ _ => hdiff ψ)
  have h_step_29834 := aux_sym_193.complex_deriv_lem_117 hFE L
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
  have heq : (fun z => ∏ ψ ∈ aux_decl_572 K L, F ψ z) =ᶠ[nhds (2 : ℂ)] aux_sym_193.aux_sym_7919 hFE L :=
    Filter.eventually_of_mem (hopen.mem_nhds h2) (fun z hz => key z hz)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun z _ => h_step_30822.analyticAt z) (fun z _ => h_step_29834.analyticAt z) isPreconnected_univ
    (Set.mem_univ 2) heq (Set.mem_univ s)

end

end AuxNs4586
end AuxNs288

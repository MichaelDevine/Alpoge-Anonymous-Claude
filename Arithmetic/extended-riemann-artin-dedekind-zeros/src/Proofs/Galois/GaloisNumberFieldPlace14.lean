import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceComplex6
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldPlaceEq36
import Proofs.Galois.GaloisIntermediateFieldNumberField42
import Proofs.Galois.GaloisNumberFieldPlace36
import Proofs.NumberField.NumberFieldPlaceComplex5

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem of_galois_number_field_lem_9 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (hr : galoisNumberFieldPlaceDef)
    (hhk : numberFieldComplexDerivDef_4) (ψ : Gal(L/K) →* ℂˣ) : numberFieldComplexDerivDef_2 (AuxNs4586.aux_sym_857 hr ψ) L := by
  classical
  have aux_sym_3753 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (AuxNs4586.aux_sym_857 hr (1 : Gal(L/K) →* ℂˣ)).toFun I = 1 := by
    intro I hI
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ x hx =>
      rw [Ideal.isUnit_iff.mp hx]
      exact (AuxNs4586.aux_sym_857 hr (1 : Gal(L/K) →* ℂˣ)).map_top
    | h₃ a p ha hp ih =>
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have hpp : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
      rw [(AuxNs4586.aux_sym_857 hr (1 : Gal(L/K) →* ℂˣ)).map_mul, ih ha]
      rw [mul_one]
      exact AuxNs4586.aux_eq_lem_5838 (K := K) (L := L) hr ⟨p, hpp, hp0⟩
  have h_step_21024 : (AuxNs4586.aux_sym_857 hr (1 : Gal(L/K) →* ℂˣ)).aux_sym_72 :=
    fun I hI _ => aux_sym_3753 I hI
  have hprinc : ∀ χ : Gal(L/K) →* ℂˣ, (AuxNs4586.aux_sym_857 hr χ).aux_sym_72 ↔ χ = 1 := by
    intro χ
    constructor
    · intro h
      by_contra aux_sym_8036
      exact AuxNs4586.of_complex_lem_582 hr hab aux_sym_8036 h
    · rintro rfl
      exact h_step_21024
  have hmem : ∀ χ : Gal(L/K) →* ℂˣ, χ ∈ AuxNs4586.aux_decl_572 K L := by
    intro χ
    simp [AuxNs4586.aux_decl_572]
  choose F h_step_55963 hF using fun χ : Gal(L/K) →* ℂˣ => complex_deriv_lem_106 hhk (AuxNs4586.aux_sym_857 hr χ)
  refine ⟨F ψ, fun _ => 1, fun s => ∏ χ ∈ (AuxNs4586.aux_decl_572 K L).erase ψ, F χ s, h_step_55963 ψ,
    differentiable_const 1, ?_, hF ψ, fun _ _ => one_ne_zero, ?_⟩
  · exact Differentiable.fun_finsetProd (fun χ _ => h_step_55963 χ)
  · intro s hs
    rw [one_mul, Finset.mul_prod_erase (AuxNs4586.aux_decl_572 K L) (fun χ => F χ s) (hmem ψ),
      Finset.prod_congr rfl (fun χ _ => hF χ s hs), Finset.prod_mul_distrib,
      ← AuxNs4586.prod_eq_of_complex_lem_8 hr hab hs]
    congr 1
    rw [Finset.prod_congr rfl (fun χ _ => if_congr (hprinc χ) rfl rfl)]
    rw [Finset.prod_ite_eq' (AuxNs4586.aux_decl_572 K L) 1 (fun _ => s - 1)]
    simp [hmem 1]

end

end AuxNs288.AuxNs3937

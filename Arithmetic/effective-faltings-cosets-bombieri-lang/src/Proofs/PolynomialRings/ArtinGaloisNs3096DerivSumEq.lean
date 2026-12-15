module

public import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

variable {A R : Type} [CommRing A] [CommRing R]

private theorem deriv_sum_eq_of_mvpoly_poly_lem_70 (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    g (abelianHeightsDef_36 c x f) = abelianHeightsDef_36 (g ∘ c) (g ∘ x) f := by
  unfold abelianHeightsDef_36
  rw [MvPolynomial.map_eval₂Hom, show g.comp (Int.castRingHom A) = Int.castRingHom R from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom R) y f) (funext fun i => by cases i <;> rfl)

private theorem poly_deriv_eq_of_mvpoly_lem_32 (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (Θ : A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : g (mvpolyPolyDef_1352 c x Θ a) = mvpolyPolyDef_1352 (g ∘ c) (g ∘ x) (g Θ) a := by
  unfold mvpolyPolyDef_1352
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (deriv_sum_eq_of_mvpoly_poly_lem_70 g c x)

private theorem polynomial_rings_eq_lem_6802 {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (g : A → R) (v : Φ → A) (β : B) :
    𝓜.arg (g ∘ v) β = g ∘ 𝓜.arg v β := by
  funext o
  cases o <;> rfl

private theorem polynomial_rings_prop_lem_1726 {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (e : Φ) (g : A →+* R) {c : γ → A}
    {T : Fin s → A} {Θ : A} {v : Φ → A} (h : ArtinGaloisHelpersNs 𝓜 e c T Θ v) :
    ArtinGaloisHelpersNs 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, fun f => ?_, fun i => ?_, ?_, fun β hβ => ?_⟩
  · simpa [poly_deriv_eq_of_mvpoly_lem_32] using congrArg g h₁
  · simpa using congrArg g (h₂ f)
  · simpa using congrArg g (h₃ i)
  · simpa using congrArg g h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [polynomial_rings_eq_lem_6802, deriv_sum_eq_of_mvpoly_poly_lem_70] using congrArg g k₁
    · simpa [polynomial_rings_eq_lem_6802, deriv_sum_eq_of_mvpoly_poly_lem_70] using congrArg g k₂
    · simpa [polynomial_rings_eq_lem_6802, deriv_sum_eq_of_mvpoly_poly_lem_70] using congrArg g k₃
    · simpa using congrArg g k₄

private theorem polynomial_rings_prop_of_inj_lem_36 {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (e : Φ) (g : A →+* R)
    (hg : Function.Injective g) {c : γ → A} {T : Fin s → A} {Θ : A} {v : Φ → A}
    (h : ArtinGaloisHelpersNs 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v)) : ArtinGaloisHelpersNs 𝓜 e c T Θ v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hg ?_, fun f => hg ?_, fun i => hg ?_, hg ?_, fun β hβ => ?_⟩
  · simpa [poly_deriv_eq_of_mvpoly_lem_32] using h₁
  · simpa using h₂ f
  · simpa using h₃ i
  · simpa [map_prod] using h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨hg ?_, hg ?_, hg ?_, hg ?_⟩
    · simpa [polynomial_rings_eq_lem_6802, deriv_sum_eq_of_mvpoly_poly_lem_70] using k₁
    · simpa [polynomial_rings_eq_lem_6802, deriv_sum_eq_of_mvpoly_poly_lem_70] using k₂
    · simpa [polynomial_rings_eq_lem_6802, deriv_sum_eq_of_mvpoly_poly_lem_70] using k₃
    · simpa using k₄

theorem mvpoly_poly_eq_lem_420 : IsArtinGaloisEqPred1004 := by
  intro K S γ Φ B _ _ s 𝓜 e c T ϑ v c' T' Θ v' h_exists_hyp_278 coreArithmeticDef_2274
  let φ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* K := (aeval (mvpolyPolyDef_278 c T ϑ v)).toRingHom
  let ψ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* S := (aeval (mvpolyPolyDef_278 c' T' Θ v')).toRingHom
  let φ' := RingHom.kerLift φ
  let ψ' := Ideal.Quotient.lift (RingHom.ker φ) ψ fun p hp => h_exists_hyp_278 p hp
  let q := Ideal.Quotient.mk (RingHom.ker φ)
  let IsZmodLePred10 : γ → _ := fun g => q (X (.inl (.inl g)))
  let normSumDef_14 : Fin s → _ := fun i => q (X (.inl (.inr i)))
  let h_eq_hyp_4428 := q (X (.inr none))
  let h_step_hyp_5248 : Φ → _ := fun f => q (X (.inr (some f)))
  have h_mem_hyp_576 : ∀ p, φ' (q p) = φ p := fun p => RingHom.kerLift_mk φ p
  have h_step_hyp_13780 : ∀ p, ψ' (q p) = ψ p := fun p => Ideal.Quotient.lift_mk _ _ _
  have hQ : ArtinGaloisHelpersNs 𝓜 e IsZmodLePred10 normSumDef_14 h_eq_hyp_4428 h_step_hyp_5248 := by
    refine polynomial_rings_prop_of_inj_lem_36 𝓜 e φ' (RingHom.kerLift_injective φ) ?_
    have hc : φ' ∘ IsZmodLePred10 = c := funext fun g => by
      show φ' (q (X (.inl (.inl g)))) = c g
      rw [h_mem_hyp_576]
      exact aeval_X _ _
    have hT : φ' ∘ normSumDef_14 = T := funext fun i => by
      show φ' (q (X (.inl (.inr i)))) = T i
      rw [h_mem_hyp_576]
      exact aeval_X _ _
    have hΘ : φ' h_eq_hyp_4428 = ϑ := by
      show φ' (q (X (.inr none))) = ϑ
      rw [h_mem_hyp_576]
      exact aeval_X _ _
    have core_arithmetic_eq_lem_15176 : φ' ∘ h_step_hyp_5248 = v := funext fun f => by
      show φ' (q (X (.inr (some f)))) = v f
      rw [h_mem_hyp_576]
      exact aeval_X _ _
    rw [hc, hT, hΘ, core_arithmetic_eq_lem_15176]
    exact coreArithmeticDef_2274
  have hc : ψ' ∘ IsZmodLePred10 = c' := funext fun g => by
    show ψ' (q (X (.inl (.inl g)))) = c' g
    rw [h_step_hyp_13780]
    exact aeval_X _ _
  have hT : ψ' ∘ normSumDef_14 = T' := funext fun i => by
    show ψ' (q (X (.inl (.inr i)))) = T' i
    rw [h_step_hyp_13780]
    exact aeval_X _ _
  have hΘ : ψ' h_eq_hyp_4428 = Θ := by
    show ψ' (q (X (.inr none))) = Θ
    rw [h_step_hyp_13780]
    exact aeval_X _ _
  have core_arithmetic_eq_lem_15176 : ψ' ∘ h_step_hyp_5248 = v' := funext fun f => by
    show ψ' (q (X (.inr (some f)))) = v' f
    rw [h_step_hyp_13780]
    exact aeval_X _ _
  have := polynomial_rings_prop_lem_1726 𝓜 e ψ' hQ
  rwa [hc, hT, hΘ, core_arithmetic_eq_lem_15176] at this

end Arithmetic2.V.ArtinGaloisNs3096

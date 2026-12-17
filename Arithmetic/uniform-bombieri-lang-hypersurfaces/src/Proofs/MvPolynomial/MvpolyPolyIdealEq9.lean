module

public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly63

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6735
open MvPolynomial
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

variable {A R : Type} [CommRing A] [CommRing R]

private theorem of_mvpoly_lem_168 (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    g (aux_sym_636 c x f) = aux_sym_636 (g ∘ c) (g ∘ x) f := by
  unfold aux_sym_636
  rw [MvPolynomial.map_eval₂Hom, show g.comp (Int.castRingHom A) = Int.castRingHom R from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom R) y f) (funext fun i => by cases i <;> rfl)

private theorem eq_of_mvpoly_poly_lem_26 (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (Θ : A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : g (mvpolyPolyEvalDef_14 c x Θ a) = mvpolyPolyEvalDef_14 (g ∘ c) (g ∘ x) (g Θ) a := by
  unfold mvpolyPolyEvalDef_14
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (of_mvpoly_lem_168 g c x)

private theorem aux_eq_lem_15285 {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (g : A → R) (v : Φ → A) (β : B) :
    𝓜.arg (g ∘ v) β = g ∘ 𝓜.arg v β := by
  funext o
  cases o <;> rfl

private theorem of_ring_hom_lem_193 {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (e : Φ) (g : A →+* R) {c : γ → A}
    {T : Fin s → A} {Θ : A} {v : Φ → A} (h : AuxNs145 𝓜 e c T Θ v) :
    AuxNs145 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, fun f => ?_, fun i => ?_, ?_, fun β hβ => ?_⟩
  · simpa [eq_of_mvpoly_poly_lem_26] using congrArg g h₁
  · simpa using congrArg g (h₂ f)
  · simpa using congrArg g (h₃ i)
  · simpa using congrArg g h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [aux_eq_lem_15285, of_mvpoly_lem_168] using congrArg g k₁
    · simpa [aux_eq_lem_15285, of_mvpoly_lem_168] using congrArg g k₂
    · simpa [aux_eq_lem_15285, of_mvpoly_lem_168] using congrArg g k₃
    · simpa using congrArg g k₄

private theorem of_ring_hom_lem_154 {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (e : Φ) (g : A →+* R)
    (hg : Function.Injective g) {c : γ → A} {T : Fin s → A} {Θ : A} {v : Φ → A}
    (h : AuxNs145 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v)) : AuxNs145 𝓜 e c T Θ v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hg ?_, fun f => hg ?_, fun i => hg ?_, hg ?_, fun β hβ => ?_⟩
  · simpa [eq_of_mvpoly_poly_lem_26] using h₁
  · simpa using h₂ f
  · simpa using h₃ i
  · simpa [map_prod] using h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨hg ?_, hg ?_, hg ?_, hg ?_⟩
    · simpa [aux_eq_lem_15285, of_mvpoly_lem_168] using k₁
    · simpa [aux_eq_lem_15285, of_mvpoly_lem_168] using k₂
    · simpa [aux_eq_lem_15285, of_mvpoly_lem_168] using k₃
    · simpa using k₄

theorem aux_lem_5423 : auxDef_6305 := by
  intro K S γ Φ B _ _ s 𝓜 e c T ϑ v c' T' Θ v' h_step_32556 aux_sym_8526
  let φ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* K := (aeval (optionDef_25 c T ϑ v)).toRingHom
  let ψ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* S := (aeval (optionDef_25 c' T' Θ v')).toRingHom
  let φ' := RingHom.kerLift φ
  let ψ' := Ideal.Quotient.lift (RingHom.ker φ) ψ fun p hp => h_step_32556 p hp
  let q := Ideal.Quotient.mk (RingHom.ker φ)
  let aux_sym_5078 : γ → _ := fun g => q (X (.inl (.inl g)))
  let aux_sym_8900 : Fin s → _ := fun i => q (X (.inl (.inr i)))
  let h_step_25323 := q (X (.inr none))
  let h_step_4605 : Φ → _ := fun f => q (X (.inr (some f)))
  have h_step_7002 : ∀ p, φ' (q p) = φ p := fun p => RingHom.kerLift_mk φ p
  have h_step_12147 : ∀ p, ψ' (q p) = ψ p := fun p => Ideal.Quotient.lift_mk _ _ _
  have hQ : AuxNs145 𝓜 e aux_sym_5078 aux_sym_8900 h_step_25323 h_step_4605 := by
    refine of_ring_hom_lem_154 𝓜 e φ' (RingHom.kerLift_injective φ) ?_
    have hc : φ' ∘ aux_sym_5078 = c := funext fun g => by
      show φ' (q (X (.inl (.inl g)))) = c g
      rw [h_step_7002]
      exact aeval_X _ _
    have hT : φ' ∘ aux_sym_8900 = T := funext fun i => by
      show φ' (q (X (.inl (.inr i)))) = T i
      rw [h_step_7002]
      exact aeval_X _ _
    have hΘ : φ' h_step_25323 = ϑ := by
      show φ' (q (X (.inr none))) = ϑ
      rw [h_step_7002]
      exact aeval_X _ _
    have aux_sym_6589 : φ' ∘ h_step_4605 = v := funext fun f => by
      show φ' (q (X (.inr (some f)))) = v f
      rw [h_step_7002]
      exact aeval_X _ _
    rw [hc, hT, hΘ, aux_sym_6589]
    exact aux_sym_8526
  have hc : ψ' ∘ aux_sym_5078 = c' := funext fun g => by
    show ψ' (q (X (.inl (.inl g)))) = c' g
    rw [h_step_12147]
    exact aeval_X _ _
  have hT : ψ' ∘ aux_sym_8900 = T' := funext fun i => by
    show ψ' (q (X (.inl (.inr i)))) = T' i
    rw [h_step_12147]
    exact aeval_X _ _
  have hΘ : ψ' h_step_25323 = Θ := by
    show ψ' (q (X (.inr none))) = Θ
    rw [h_step_12147]
    exact aeval_X _ _
  have aux_sym_6589 : ψ' ∘ h_step_4605 = v' := funext fun f => by
    show ψ' (q (X (.inr (some f)))) = v' f
    rw [h_step_12147]
    exact aeval_X _ _
  have := of_ring_hom_lem_193 𝓜 e ψ' hQ
  rwa [hc, hT, hΘ, aux_sym_6589] at this

end aux_sym_5167.V.AuxNs6735

import Proofs.PolynomialRings.EffectiveFormPolynomialRingsLePart3

noncomputable section

namespace Arithmetic2.EffectiveForm.CoreArithmeticNs2914

open scoped Classical

variable {P P' : Type} [PolynomialRingsNs10 P] [PolynomialRingsNs10 P'] {V : P → Type} {V' : P' → Type}

def core_arithmetic_eq_lem_22754 {ρ : P' → P} (h : ArtinGaloisNs2378 ρ) (e : ∀ π, V (ρ π) → V' π) : Hom ((ComplexAnalyticNs64.ArtinGaloisStruct12 P').abelian_heights_le_lem_14 V') ((ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 V) :=
  ⟨ρ, h, fun {π} x => (x.1, x.2 ∘ e π), fun π => Sum.map id (e π), fun π x y r => ⟨trivial, by
    have := r.2
    show x.2 ∘ e π = _
    rw [this]
    rfl⟩⟩

theorem core_arithmetic_eq_of_computable_lem_28 {R} (d : IsPolynomialRingsEqPred78 V R) {ρ : P' → P} (h : ArtinGaloisNs2378 ρ) (e : ∀ π, V (ρ π) → V' π) :
    IsPolynomialRingsEqPred78 V' fun π y => R (ρ π) (y ∘ e π) := PolynomialRingsNs30.pull d (core_arithmetic_eq_lem_22754 h e)

theorem core_arithmetic_eq_lem_16418 (D : ArtinGaloisStruct68) (T : ArtinGaloisStruct208) {V' : P → Type} {φ} (h : WittSubspaceNs1056 V φ) (e : ∀ π, V π → V' π)
    (c : ∀ π, V' π) : IsPolynomialRingsEqPred78 V' fun π y => y (c π) = φ π ⟨ℂ, y ∘ e π, .trivial⟩ :=
  T.eq ((D.var (Γ := ComplexAnalyticNs64.ArtinGaloisStruct12 P) V').core_arithmetic_exists_lem_24 (.core_arithmetic_eq_lem_114 _) c) (h.core_arithmetic_eq_lem_20320.pull (core_arithmetic_eq_lem_22754 .id' e))

theorem core_arithmetic_eq_lem_11212 (D : ArtinGaloisStruct68) {R} (d : IsPolynomialRingsEqPred78 V R) {Γ : ComplexAnalyticNs64} {ρ : Γ.P → P} (h : ArtinGaloisNs2378 ρ) {a}
    (ha : PolynomialRingsNs1110 Γ (fun π => V (ρ π)) a) : PolynomialRingsNs30 Γ fun π x => R (ρ π) (a π x) :=
  D.subst (R := fun π _ y => R (ρ π) y) (PolynomialRingsNs30.pull d (Hom.abelian_heights_le_lem_14 (Γ := ComplexAnalyticNs64.ArtinGaloisStruct12 P)
    ⟨ρ, h, fun _ => PUnit.unit, fun _ e => e.elim, fun _ _ _ _ => trivial⟩ V)) ha

theorem core_arithmetic_exists_lem_72 (D : ArtinGaloisStruct68) (T : ArtinGaloisStruct208) {R} (d : IsPolynomialRingsEqPred78 V R) {I S} (h : IsArtinGaloisEqPred1292 V I S) :
    IsPolynomialRingsEqPred78 I fun π s => ∃ x, R π x ∧ ∀ i, s i = S π ⟨ℂ, x, .trivial⟩ i := by
  have g : IsPolynomialRingsEqPred78 (fun p : Σ π, I π => V p.1 ⊕ I p.1) fun p y =>
      y (.inr p.2) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    core_arithmetic_eq_lem_16418 D T (V' := fun p : Σ π, I π => V p.1 ⊕ I p.1) h.2 (fun _ => Sum.inl) fun p => Sum.inr p.2
  have g' : IsPolynomialRingsEqPred78 (fun π => V π ⊕ I π) fun π y => ∀ i, y (.inr i) = S π ⟨ℂ, y ∘ .inl, .trivial⟩ i :=
    D.prop_fld_812 (Γ := (ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 fun π => V π ⊕ I π) h.1 fun Γ' ρ j =>
      PolynomialRingsNs30.pull (Γ := ((ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 fun π => V π ⊕ I π).IsArtinGaloisLtPred2 I) g (ρ.toCoreArithmeticNs30 j)
  refine D.prop_fld_2224 (Γ := (ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 I) fun Γ' ρ a ha => D.and (core_arithmetic_eq_lem_11212 D d ρ.core_arithmetic_prop_of_prime_lem_8 ha) ?_
  exact core_arithmetic_eq_lem_11212 D g' ρ.core_arithmetic_prop_of_prime_lem_8 (T.elim ha ((D.var (Γ := ComplexAnalyticNs64.ArtinGaloisStruct12 P) I).pull ρ))

theorem map {I S} (h : IsArtinGaloisEqPred1292 V I S) (π : P) {k k' : Type} [Field k] [Field k'] (σ : k →+* k') (y : V π → k) (v v')
    (i : I π) : S π ⟨k', σ ∘ y, v'⟩ i = σ (S π ⟨k, y, v⟩ i) := h.2.map ⟨π, i⟩ ⟨k, y, v⟩ ⟨k', σ ∘ y, v'⟩ σ rfl

theorem mvpoly_poly_val_le_lem {I S} (h : IsArtinGaloisEqPred1292 V I S) (π : P) {k : Type} [Field k] (y : V π → k) (v v') (i : I π) :
    (show k from S π ⟨k, y, v'⟩ i) = S π ⟨k, y, v⟩ i := map h π (RingHom.id k) y v v' i

end Arithmetic2.EffectiveForm.CoreArithmeticNs2914

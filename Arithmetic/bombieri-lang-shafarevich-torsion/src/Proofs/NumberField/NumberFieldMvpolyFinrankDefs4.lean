import Proofs.NumberField.NumberFieldMvpolyFinrank53

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033.AuxNs954

namespace aux_sym_7646.SmoothCaseInternal

variable {N : ℕ} {A : Type} [CommRing A]

structure aux_decl_873 (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop where
  integral : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ aux_sym_305 (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0
  smooth : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = aux_decl_207 I φ x

def mvpolyIdealComapDef (n : ℕ) {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ g : GL (Fin N) K, aux_decl_873 n ((move g I).comap (map O.subtype))

def AuxNs381 (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * aux_decl_449 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ aux_sym_305 (Ideal.span G) f) ∧ ∀ f ∈ G,
      f.totalDegree ≤ c N d (finrank ℚ K) ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * aux_decl_449 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), AuxNs6188 n d a b I → mvpolyIdealDef_45 I →
      (∀ v ∉ S, mvpolyIdealComapDef n (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def AuxNs219 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → AuxNs381 a 0 fun N d r => (2 * r) ^ G (N + d + a)

def auxDef_10070 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → AuxNs381 a b fun N d r => G (N + d + a + b + r)

end aux_sym_7646.SmoothCaseInternal

import Proofs.Scheme.SchemeIntermediateFieldDerivation
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly25
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly5

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033 IntermediateField

namespace aux_sym_7646.B

def derivationSumDef_4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (p q s : ℕ) (τ : Fin p → K)
  (z : Fin q → K) (c : Fin s → Fin q → K) (M : Fin s → Fin p → K), Over ℚ O → (∀ i, z i ≠ 0 ∧ ∀ j, c j i ∈ O) →
  (∀ (D : Derivation ℚ K K) j, ∑ a, M j a * D (τ a) = ∑ i, c j i * (D (z i) / z i)) →
    ∃ (q' : ℕ) (u : Fin q' → K) (Ξ : Fin s → Fin q' → K), (∀ i, u i ≠ 0 ∧ u i ∈ adjoin ℚ (Set.range τ) ∧ ∀ j, Ξ j i ∈ O ∧
      ((∀ l, O.valuation (z l) = 1) → O.valuation (u i) = 1 ∨ O.valuation (Ξ j i) < 1)) ∧
      ∀ (D : Derivation ℚ K K) j, ∑ a, M j a * D (τ a) = ∑ i, Ξ j i * (D (u i) / u i)

def derivationSumDef_14 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K) (g : Prop), Over ℚ O → AlgebraicIndependent ℚ τ →
  derivationSumDef_8 ℚ O {z | g → O.valuation z = 1} τ π → ∃ (q : ℕ) (u : Fin q → K) (Ξ : Fin p → Fin q → K) (t : Fin p → Fin p → K),
    (∀ i, u i ≠ 0 ∧ u i ∈ adjoin ℚ (Set.range τ) ∧ ∀ j, Ξ j i ∈ O ∧
      (g → O.valuation (u i) = 1 ∨ O.valuation (Ξ j i) < 1)) ∧
    (∀ (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t j a * ∑ i, Ξ j i * (D (u i) / u i)) ∧
      ∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 π (t ∘ I) ∈ O

def derivationRingHomSubalgebraDef_2 : Prop := intermediateFieldMvpolyAevalDef_11 fun K _ _ _ _ _ p m x ψ τ π => ∀ δ : Fin p → Derivation ℚ K K,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (q M₀ : ℕ) (z : Fin q → K) (T : Finset K), 0 < M₀ ∧
    (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧ ∀ (B : Subalgebra ℚ K) (F : Type) [Field F] [CharZero F] (φ : B →+* F)
    (ev : K → F) (v : AbsoluteValue F ℝ) (t : Fin m → Fin p → F) (a) (Λ : ℝ), (T : Set K) ⊆ B → (∀ u : B, ev u = φ u) →
    1 ≤ Λ → (∀ i l, v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ Λ) →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → v (ev (aux_sym_62 τ a) * aux_decl_828 (ev ∘ π) t) ≤ M₀ * Λ ^ m) ∧ (IsNonarchimedean v →
        v (M₀ * (ev (aux_sym_62 τ a) * aux_decl_828 (ev ∘ π) t)) ≤ Λ ^ m ∧ (v M₀ = 1 → (∀ i, v (ev (x i)) ≤ 1) →
        (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → (∀ b, v b < 1 → v b * Λ ≤ 1) →
        (∀ i l, v (ev (z l)) = 1 → v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ 1) →
          v (ev (aux_sym_62 τ a) * aux_decl_828 (ev ∘ π) t) ≤ 1))

def numberFieldPlaceMvpolyDef_28 : Prop := (∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (τ : Fin p → K) (z : K), z ∈ adjoin ℚ (Set.range τ) →
    ∃ (R : MvPolynomial (Option (Fin p)) ℤ) (c : ℕ), aeval (fun o => o.elim z τ) R = 0 ∧
      aeval (fun o => o.elim z τ) (pderiv none R) ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : Option (Fin p) → F),
        aeval y R = 0 → aeval y (pderiv none R) ≠ 0 →
          Height.logHeight₁ (y none) ≤ c * (finrank ℚ F + ∑ a, Height.logHeight₁ (y (some a)))) ∧
  ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F) (b : F), w b < 1 →
    w b * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ 1

def numberFieldMvpolyFinrankDef_20 : Prop := intermediateFieldMvpolyAevalDef_11 fun _ ι _ _ _ _ p _ x ψ τ _ => ∀ (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (r : ℕ), (∀ a, aeval x (w a) = aeval x u₀ * τ a) → ∃ (u : MvPolynomial ι ℚ) (c : ℝ),
    aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (M : ℕ), finrank ℚ F = r → 0 < M →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        ∀ a, Height.logHeight₁ (aeval y (w a) / aeval y u₀) ≤ c * (1 + Real.log M + Real.log |(discr F : ℝ)|)

section Defs
variable {N : ℕ} {K J : Type} [Field K]

def auxDef_704 (G : J → aux_sym_123 N K) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  AuxNs4317 G x ∧ adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def auxDef_5538 (n d : ℕ) (G : J → aux_sym_123 N K) : Prop := auxDef_2101 n d 0 0 G ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x : Fin N → R), auxDef_704 G x ∧ Algebra.trdeg K R = n ∧ aux_sym_9017.AuxNs360 K R ∧ GT.auxDef_13048 K R

def numberFieldFinrankDef_93 (n c : ℕ) (H : ℝ) [NumberField K] (G : J → aux_sym_123 N K) : Prop :=
  ∃ (L R : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R)
    (t : Fin (n + 1) → R) (χ : aux_sym_123 (n + 1) L), finrank ℚ L ≤ c ∧ auxDef_704 (aux_sym_10091 (algebraMap K L) G) x ∧
    adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t χ = 0 ∧ χ.totalDegree ≤ c ∧ ∀ α, AuxNs32 H (χ.coeff α)

end Defs

def auxDef_10629 : Prop := ∀ (N d : ℕ) (K R J : Type) [Field K] [CharZero K] [Field R] [Algebra K R] [Fintype J]
  (G : J → aux_sym_123 N K) (x : Fin N → R), (∀ j, (G j).IsHomogeneous d) → auxDef_704 G x → AuxNs744 G x ∧ aux_sym_9017.AuxNs15 K R ∧
    (∀ (R₂ : Type) [Field R₂] [Algebra K R₂] (x₂ : Fin N → R₂), auxDef_704 G x₂ → Nonempty (R ≃ₐ[K] R₂)) ∧
    ∀ (Ω : Type) [Field Ω] (φ : K →+* Ω), (∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (j : R →+* R'), algHomDef_30 φ j) ∧
      ∀ (R' : Type) [Field R'] [Algebra Ω R'] (j : R →+* R'), aux_sym_9017.AuxNs360 K R → algHomDef_30 φ j → auxDef_704 (aux_sym_10091 φ G) (j ∘ x) ∧
        aux_sym_9017.AuxNs360 Ω R' ∧ (GT.auxDef_13048 Ω R' ↔ GT.auxDef_13048 K R)

def algHomDef_204 : Prop := ∀ (N n d : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (G : J → aux_sym_123 N K), auxDef_2101 n d 0 0 G →
  (aux_decl_279 (gen (aux_sym_10091 (algebraMap K (AlgebraicClosure K)) G))).IsPrime → ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
    (x : Fin N → R), auxDef_704 G x ∧ Algebra.trdeg K R = n ∧ aux_sym_9017.AuxNs360 K R

def algHomDef_28 : Prop := ∀ (N n d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → aux_sym_123 N A), (∀ j, (G j).IsHomogeneous d) → ringHomDef_177 A fun L _ φ => CharZero L →
    auxDef_5538 n d (aux_sym_10091 φ G) → auxDef_2101 n d 0 0 (aux_sym_10091 (algebraMap A E) G) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra E R)
      (x : Fin N → R), auxDef_704 (aux_sym_10091 (algebraMap A E) G) x ∧ Algebra.trdeg E R = n ∧ aux_sym_9017.AuxNs360 E R

def mvpolyDef_141 (Q : ∀ (N _n _d : ℕ) (K J ι : Type) [Field K] [CharZero K] (_ : ι → K)
    (_ : J → aux_sym_123 N (MvPolynomial ι ℚ)), Prop) : Prop := ∀ (N n d : ℕ) (K J ι : Type) [Field K] [CharZero K] [Fintype J]
  [Fintype ι] (y : ι → K) (G : J → aux_sym_123 N (MvPolynomial ι ℚ)), adjoin ℚ (Set.range y) = ⊤ →
    (∀ j, (G j).IsHomogeneous d) → Q N n d K J ι y G

abbrev aux_sym_347 {N : ℕ} {K J ι : Type} [Field K] [CharZero K] (G : J → aux_sym_123 N (MvPolynomial ι ℚ)) (y : ι → K) : J → aux_sym_123 N K :=
  aux_sym_10091 (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom G

def mvpolyAevalDef_40 : Prop := mvpolyDef_141 fun _ n d _ _ ι _ _ y G => ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧
  ∀ (F : Type) [Field F] [CharZero F] (y' : ι → F), (∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval y' P = 0) →
    aeval y' u ≠ 0 → auxDef_5538 n d (aux_sym_347 G y') → auxDef_5538 n d (aux_sym_347 G y)

def AuxNs1254 : Prop := ∀ (n p : ℕ) (Ω R : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] (τ : Fin p → Ω),
  Algebra.trdeg Ω R = n → algHomSubringDef_8 n R τ → ∃ (t : Fin (n + 1) → R) (χ : aux_sym_123 (n + 1) (MvPolynomial (Fin p) ℚ)),
    adjoin Ω (Set.range t) = ⊤ ∧ map (aeval τ : _ →ₐ[ℚ] Ω).toRingHom χ ≠ 0 ∧
      aeval t (map (aeval τ : _ →ₐ[ℚ] Ω).toRingHom χ) = 0

def ringHomSubringAevalDef : Prop := ∀ (N n d : ℕ) (Ω R J : Type) [Field Ω] [IsAlgClosed Ω] [Field R] [Algebra Ω R] [Fintype J]
  (G : J → aux_sym_123 N Ω) (x : Fin N → R) (t : Fin (n + 1) → R) (χ : aux_sym_123 (n + 1) Ω), (∀ j, (G j).IsHomogeneous d) → auxDef_704 G x →
  adjoin Ω (Set.range t) = ⊤ → aeval t χ = 0 → ∃ T : Set Ω, T.Finite ∧ ∀ (A : Subring Ω) (G₀ : J → aux_sym_123 N A)
    (χ₀ : aux_sym_123 (n + 1) A) (L R' : Type) [Field L] [Field R'] [Algebra L R'] (ψ : A →+* L) (x' : Fin N → R'), T ⊆ A →
    aux_sym_10091 A.subtype G₀ = G → map A.subtype χ₀ = χ → auxDef_704 (aux_sym_10091 ψ G₀) x' →
      ∃ t' : Fin (n + 1) → R', adjoin L (Set.range t') = ⊤ ∧ aeval t' (map ψ χ₀) = 0

def numberFieldMvpolyFinrankDef_116 : Prop := mvpolyDef_141 fun N n d K _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → K) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure K) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → auxDef_704 (aux_sym_10091 (algebraMap K (AlgebraicClosure K)) (aux_sym_347 G y)) x →
  Algebra.trdeg (AlgebraicClosure K) R' = n → algHomSubringDef_8 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) →
  ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y' : ι → F) (H : ℝ),
    finrank ℚ F = r → 1 ≤ H → (∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval y' P = 0) → aeval y' (u * u₀) ≠ 0 →
    (∀ a, AuxNs32 H (aeval y' (w a) / aeval y' u₀)) → auxDef_5538 n d (aux_sym_347 G y') → numberFieldFinrankDef_93 n c (c * H ^ c) (aux_sym_347 G y')

def numberFieldFinrankDef_83 : Prop := ∀ N n d q r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (M : ℕ) (G : Fin q → aux_sym_123 N K), 0 < M → auxDef_5538 n d G → (E.aux_sym_10349 M fun O => auxDef_3249 (N - (n + 1)) O G) →
    numberFieldFinrankDef_93 n c (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) G

def numberFieldFinrankSubmoduleDef_3 : Prop := ∀ N d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ I : Ideal (aux_sym_123 N K), ∃ (t : ℕ) (G : Fin c → aux_sym_123 N K), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ E.aux_sym_10349 t fun O =>
    ∃ G₀ : Fin c → aux_sym_123 N O, aux_sym_10091 O.subtype G₀ = G ∧
      ∀ f, f ∈ Submodule.span O (Set.range G₀) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous d

def numberFieldFinrankIdealDef_40 : Prop := ∀ N n d r : ℕ, ∃ c D : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (aux_sym_123 N K)), BirationalCaseInternal.AuxNs168 n d S I →
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin c → aux_sym_123 N K), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧
      aux_decl_279 (gen G) = move g I ∧ auxDef_5538 n D G ∧
        E.aux_sym_10349 (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => auxDef_3249 (N - (n + 1)) O G

end aux_sym_7646.B

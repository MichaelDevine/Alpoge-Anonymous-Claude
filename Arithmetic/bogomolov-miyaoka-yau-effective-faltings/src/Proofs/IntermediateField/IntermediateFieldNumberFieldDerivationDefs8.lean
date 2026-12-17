module
public import Proofs.NumberField.NumberFieldMvpolyMatrix88

@[expose] public section

noncomputable section
namespace AuxNs3019
namespace AuxNs4389
open NumberField Height Module MvPolynomial IsDedekindDomain aux_sym_5167.AuxNs3151
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure AuxNs2798 (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), AuxNs332 ρ x y → ∀ a b b',
    x b' ^ (M + 1) * ∑ l, aeval x (c a b l) * y l = x b ^ (M + 1) * ∑ l, aeval x (c a b' l) * y l
  aux_sym_6958 : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), AuxNs332 ρ x y →
    ((∀ a b, ∑ l, aeval x (c a b l) * y l = 0) ↔ ∃ t : L, y = t • x)

def AuxNs2798.aux_sym_223 {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (x y y' : Fin (r + 1) → L), AuxNs332 ρ x y → AuxNs332 ρ x y' → ∀ a b,
    x b = 1 → y b = 0 → y' b = 0 →
      ∑ j, ∑ l, aeval x (pderiv j (ω.c a b l)) * (y j * y' l - y l * y' j) = 0

def AuxNs2798.AuxNs5216 {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) {E : Type} [Field E] [Algebra k E]
    (z : Fin (r + 1) → E) : Prop :=
  ∃ (b : Fin (r + 1)) (K : Type) (_ : Field K) (_ : Algebra E K) (ξ : Fin (r + 1) → K), z b ≠ 0 ∧ ξ b = 1 ∧
    IntermediateField.adjoin E (Set.range ξ) = ⊤ ∧ (∀ i, aeval ξ (map (algebraMap k E) (ρ i)) = 0) ∧
    (∀ G : MvPolynomial (Fin (r + 1)) E, aeval ξ G = 0 → eval (fun l => z l / z b) G = 0) ∧
    0 < finrank K (KaehlerDifferential E K) ∧
    finrank E (Submodule.span E (Set.range fun a =>
      ∑ l, aeval ξ (map (algebraMap k E) (ω.c a b l)) • KaehlerDifferential.D E K (ξ l))) =
      finrank K (KaehlerDifferential E K)

def sumDef_48 {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) (t : F) (e : ℕ) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ b, v.valuation F t < v.valuation F (z b) ^ e),
    Real.log (Ideal.absNorm v.asIdeal)

def numberFieldMvpolyFinrankDef_73 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → Nonempty (AuxNs2798 ρ) →
  ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), 0 < e → s.IsHomogeneous e → ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ z : Fin (r + 1) → F,
      (∀ i, aeval z (ρ i) = 0) → aeval z s ≠ 0 →
      logHeight z ≤ C * (sumDef_48 z (aeval z s) e + 1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_85 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ ω : AuxNs2798 ρ, ω.aux_sym_223 → ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ z : Fin (r + 1) → F, z ≠ 0 →
      (∀ i, aeval z (ρ i) = 0) → ¬ ω.AuxNs5216 (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ C * (1 + Real.log |(discr F : ℝ)|)

def derivationSumDef_7 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n j : ℕ) (D : Fin n → Derivation ℚ K K) (a : Fin j → Fin n → K),
    (∀ p q x, D p (D q x) = D q (D p x)) → (∀ t p q, D p (a t q) = D q (a t p)) →
    ∀ v u : Fin n → K, (∀ t q, ∑ p, v p * D p (a t q) = 0) → (∀ t q, ∑ p, u p * D p (a t q) = 0) →
      ∀ t q, ∑ p, (∑ l, v l * D l (u p)) * D p (a t q) = 0

def derivationMatrixDetDef_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n g : ℕ) (D : Basis (Fin (n + 1)) K (Derivation ℚ K K))
    (A : Subalgebra ℚ K), A.FG → (∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) →
    ∀ (w : Fin g → Fin (n + 1) → K) (s f : K),
    (∀ a, w a ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => D i u}) → s ∈ A → s ≠ 0 → f ≠ 0 →
    (∀ I : Fin (n + 1) → Fin g, (Matrix.of fun i => w (I i)).det / f ∈ A) →
    (∀ J : Fin n → Fin g, (Matrix.of (Fin.cons (fun i => D i s / s) fun i => w (J i) :
      Fin (n + 1) → Fin (n + 1) → K)).det / f ∈ A) →
    ∃ N : ℕ, 0 < N ∧ ∀ I : Fin (n + 1) → Fin g, IsIntegral A (((Matrix.of fun i => w (I i)).det / f) ^ N / s)

def auxDef_9666 : Prop := aux_sym_4157.auxDef_7018 → derivationMatrixDetDef_3 → numberFieldMvpolyFinrankDef_73

def auxDef_9391 : Prop := aux_sym_4157.auxDef_7018 → derivationSumDef_7 → numberFieldMvpolyFinrankDef_85

end AuxNs4389
end AuxNs3019

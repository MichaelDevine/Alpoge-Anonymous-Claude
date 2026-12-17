module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation35
public import Proofs.Galois.GaloisIntermediateFieldNumberField31

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial AuxNs4389 aux_sym_5167.V

structure AuxNs3590.AuxNs1344 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : AuxNs3590 ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) where
  aux_sym_9201 : ω.auxDef_5983 o ξ
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation k K K)
  e : Fin n → Fin ω.g → k
  independent : LinearIndependent k e
  aux_sym_2154 : ∀ i a, ω.aux_sym_42 a o ξ (D i) = algebraMap k K (e i a)
  regular : ∀ b, ω.Λ b = ∅ → ∀ i l, D i (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def AuxNs3590.aux_sym_270 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs3590 ρ)
    {K : Type} [Field K] [Algebra k K] (ξ : Fin (r + 1) → K)
    (Q : ∀ (F : Type) [Field F] [NumberField F], aux_sym_5167.V.AuxStruct13 K F → ℝ → Prop) : Prop :=
  ∃ A : ℝ, ∀ ε > (0 : ℝ), ∃ 𝒢 : Finset K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ z : aux_sym_5167.V.AuxStruct13 K F, (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q F z t →
      t ≤ ε * logHeight (fun l => z.val (ξ l)) + A * ω.aux_sym_2182 (fun l => z.val (ξ l)) +
        C * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyDef_15 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (_ : ω.AuxNs4382), ω.aux_decl_392 → ω.aux_sym_223 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ξ →
      Nonempty (ω.AuxNs1344 o ξ)

def AuxNs5671 : Prop := AuxNs2887 → AuxNs4208 → numberFieldMvpolyDef_15

def AuxNs5420 : Prop := numberFieldFinrankFinsetDef_17 Set.univ fun C L => C * (1 + L)

def auxDef_9075 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
    ∀ (ω : AuxNs3590 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.AuxNs1344 o ξ), ∀ (B : Type) [Finite B] (u : B → K) (i : B → Fin Φ.n), (∀ β, Φ.D (i β) (u β) ≠ 0) →
    ω.aux_sym_270 ξ fun F _ _ z t => ∃ a b, t = aux_sym_5267 (fun β : Option B => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β))
      (fun β (_ : Unit) => β.elim 1 fun β => z.val (u β)) a b

def AuxNs5603 : Prop := AuxNs5420 → auxDef_9075

def numberFieldPlaceMvpolyDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
    ∀ (ω : AuxNs3590 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.AuxNs1344 o ξ), ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → ω.derivationMvpolyAlgHomDef_4 o ξ σ → ∃ N : ℕ, ω.aux_sym_270 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      t = ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) +
        ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
          N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def AuxNs6053 : Prop := auxDef_9075 → numberFieldPlaceMvpolyDef

def intermediateFieldNumberFieldPlaceDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
    ∀ (ω : AuxNs3590 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.AuxNs1344 o ξ), ω.aux_decl_392 → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ (ι' : Type) [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k),
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), AuxNs2546 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ω.aux_sym_270 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

def AuxNs6073 : Prop := auxDef_9075 → intermediateFieldNumberFieldPlaceDef

def numberFieldPlaceMvpolyDef_40 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
    ∀ (ω : AuxNs3590 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.AuxNs1344 o ξ), ω.aux_decl_392 → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ s : MvPolynomial (Fin (r + 1)) k,
    aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ω.aux_sym_270 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def AuxNs5698 : Prop := auxDef_9075 → intermediateFieldNumberFieldPlaceDef → numberFieldPlaceMvpolyDef_40

def AuxNs5287 : Prop := numberFieldMvpolyDef_15 → numberFieldPlaceMvpolyDef → numberFieldPlaceMvpolyDef_40 → auxDef_8294 → numberFieldMvpolyFinrankDef_107

def AuxNs3691 : Prop := numberFieldMvpolyDef_15 → numberFieldPlaceMvpolyDef → intermediateFieldNumberFieldPlaceDef → auxDef_8294 → numberFieldMvpolyFinrankDef_75

def AuxNs4353 : Prop := numberFieldMvpolyDef_15 → numberFieldMvpolyAevalDef_6

end AuxNs3019.AuxNs3294

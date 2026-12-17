module
public import Proofs.NumberField.NumberFieldMvpolyFinrank62

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

def mvpolyIdealAevalDef_10 {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S) : Prop := ∀ g ∈ I, aeval x g = 0

def numberFieldPlaceLogDef_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

def aux_sym_530 {ι ζ φ : Type} (p : ℕ) [Fact p.Prime] (z : φ → ζ → ι) (β : φ → ι)
    (R : φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ζ => 2) (x : aux_sym_3628 p ι (aux_sym_1256.aux_sym_7932 p)) (f : φ) : aux_sym_1256.aux_sym_7932 p :=
  (x (β f)).coeff 0 ^ p * ev (aux_sym_1256.aux_sym_7932 p) _ (fun i => x (z f i)) (R f)

def mvpolyIdealPrimeDef_2 {ι ζ φ : Type} (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : aux_sym_3628 p ι (aux_sym_1256.aux_sym_7932 p), mvpolyIdealAevalDef_10 I x₀ → (∀ f, (x₀ (β f)).coeff 0 ≠ 0) →
    ∃ R : φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ζ => 2, (∀ f, R f ∈ submoduleDef_45 p _ _ 1 k) ∧ (∀ f, aux_sym_530 p z β R x₀ f ≠ 0) ∧
      ∀ x : aux_sym_3628 p ι (aux_sym_1256.aux_sym_7932 p), mvpolyIdealAevalDef_10 I x → (∀ f, (x (β f)).coeff 0 ≠ 0) → ∀ f f', aux_sym_530 p z β R x f = aux_sym_530 p z β R x f'

def numberFieldPlaceMvpolyDef_12 : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (k : ℕ), mvpolyIdealPrimeDef_2 I z β k → ∀ (d : ℕ), ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ ρ > (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), aux_sym_7133 F ≤ ρ * J → mvpolyIdealAevalDef_10 I t →
        (∀ l, ht (t l) ≤ C * J) → (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (ρ * J)) →
        numberFieldPlaceLogDef_2 (fun f => t (β f)) a b < δ * J

def mvpolyIdealSubfieldDef {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) : Prop :=
  ∀ (K : Type) [Field K] (x : ι ⊕ ι' → K), mvpolyIdealAevalDef_10 I x →
    ∀ l, x (.inr l) ∈ Subfield.closure (Set.range fun i => x (.inl i))

def mvpolyIdealPrimeDef_7 {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k : ℕ) (τ : ι → ℝ) (γ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : aux_sym_3628 p (ι ⊕ ι') (aux_sym_1256.aux_sym_7932 p), mvpolyIdealAevalDef_10 I x₀ →
    ∃ P R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => 2, P ∈ submoduleDef_45 p _ _ τ γ ∧ P ∈ submoduleDef_45 p _ _ 1 k ∧ R ∈ submoduleDef_45 p _ _ 1 k ∧
      ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x₀ (.inl l)) P ≠ 0 ∧
      ∀ x : aux_sym_3628 p (ι ⊕ ι') (aux_sym_1256.aux_sym_7932 p), mvpolyIdealAevalDef_10 I x →
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) P =
          (x (.inl u)).coeff 0 ^ p * ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) R

def numberFieldMvpolyFinrankDef_25 : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k d : ℕ), 0 < k →
    mvpolyIdealSubfieldDef I → ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ), aux_sym_7133 F ≤ ρ * J →
        mvpolyIdealAevalDef_10 I (Sum.elim (fun l => (x l : F)) t) → (∀ l, aux_sym_2211 (x l) ≤ τ l * J ∧ τ l ≤ k) → 0 ≤ γ →
        mvpolyIdealPrimeDef_7 I u k τ γ → aux_sym_17 (Algebra.norm ℤ (x u)) < (d * γ + 1 / k) * J

end aux_sym_5167.aux_sym_3096

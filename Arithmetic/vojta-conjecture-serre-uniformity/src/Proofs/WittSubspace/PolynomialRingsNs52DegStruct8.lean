module
public import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084
public import Proofs.PolynomialRings.PolynomialRingsSubstitutSubstitutionPolynomialRingsE
public import Proofs.WittSubspace.WittSubspaceNs444FinrankAbsExists

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

abbrev DegStruct8 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (DegStruct8 σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (DegStruct8 σ κ) := Fintype.ofFinite _

def CoeffTotDegMvpolyStruct (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (N : ℕ) : Prop :=
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, logHeightFinrankDef_2 (c g) ≤ L) →
    (∀ a, logHeightFinrankDef_2 ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, logHeightFinrankDef_2 (x l) ≤ L) → logHeightFinrankDef_2 (abelianHeightsDef_36 c x f) ≤ N * L

def FinrankMatrixDetStruct2 (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, logHeightFinrankDef_2 (y i) ≤ Y) → L + Y + C * discrLogAbsDef_6 F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, logHeightFinrankDef_2 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      logHeightFinrankDef_2 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * discrLogAbsDef_6 F ∧
      logHeightFinrankDef_2 (t b) ≤ 2 * Real.log w ∧ logHeightFinrankDef_2 (v b i) ≤ 2 * Real.log w

def IsWittMvpolyPolyLePred40 (d N n k a a' κ E c₀ : ℕ) (Γ : ℕ → ℕ) (k₀ : ℕ) : Prop :=
  ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : MvpolyPolyAbsStruct α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, WittSubspaceNs468 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : ArtinGaloisNs1088 p (MvpolyPolyAbsStruct α β μ × Fin d) K,
      (∀ Q ∈ null (ι := MvpolyPolyAbsStruct α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct α β μ × Fin d => n) K (l, q.2))
          (mvpolyPolyAbsDef_8 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def MvpolyPolyFinrankStruct42 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    discrLogAbsDef_6 F ≤ ρ * J → (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHeightFinrankDef_2 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (artinGaloisDef (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → artinGaloisDef M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (u j, i))) ^ g j) s,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def IsMvpolyPolyPropPred8 {γ α β σ : Type} [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (n k d a a' κ E : ℕ) (r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    PolynomialRingsNs2298 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * artinGaloisDef (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      coeffDef_64 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      WittSubspaceNs468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def IsMvpolyPolyLtPred34 : Prop := InfPlaceFinrankLogStruct4 → WittSubspaceNs124 →
  ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ) (r : ℝ), 0 < n → 0 < r →
  ∀ (N₀ c₀ k₀ k' : ℕ) (C ρ' ρ : ℝ) (h_matrix_hyp_74 : β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ → ℕ) (Γ : ℕ → ℕ),
    CoeffTotDegMvpolyStruct γ α den N₀ →
    (∀ q, CoeffTotDegMvpolyStruct γ (MvpolyPolyAbsStruct α β (DegStruct8 σ κ)) (mvpolyPolyAbsDef_70 den num e u a E Subtype.val q) (h_matrix_hyp_74 q)) →
    FinrankMatrixDetStruct2 d (DegStruct8 σ κ) C →
    IsWittMvpolyPolyLePred40 d N₀ n k a a' κ E c₀ Γ k₀ →
    (let W₀ : ℝ := r + κ * k + |C| + 1
     let MatrixLinearNs1132 : ℝ := N₀ * (k + 1) + 2 * d
     let T : ℝ := k + a * k + (d + 1 + E) * MatrixLinearNs1132 + 2 * W₀
     let K₁ : ℝ := k + d * (2 * MatrixLinearNs1132 + W₀ + card (DegStruct8 σ κ) * W₀ + (card (DegStruct8 σ κ)).factorial)
     (∀ j, c₀ * T + 1 + a' * W₀ + d * a' * W₀ + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j) ∧
     k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j + ∑ q, h_matrix_hyp_74 q + ⌈K₁⌉₊ ≤ k') →
    0 < ρ' → MvpolyPolyFinrankStruct42 d (MvpolyPolyAbsStruct α β (DegStruct8 σ κ))
      (β ⊕ Bool ⊕ DegStruct8 σ κ × DegStruct8 σ κ) n (d + 1) k' ρ' →
    0 < ρ → ρ ≤ 1 → ρ ≤ r / (4 * (|C| + 1)) → ρ ≤ 1 / (8 * E * d ^ 2 + 1) → ρ ≤ ρ' / (∑ q, h_matrix_hyp_74 q + 1) →
    IsMvpolyPolyPropPred8 den num e u n k d a a' κ E r ρ

def IsMvpolyPolyLePred36 : Prop :=
  ∀ (γ α β σ : Type) (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E κ g : ℕ), Bounded2 g den → (∀ l, Bounded2 g (num l)) → a + E + κ ≤ g →
    ∀ q, Bounded2 (g + 2) (mvpolyPolyAbsDef_70 den num e u a E (Subtype.val : DegStruct8 σ κ → σ →₀ ℕ) q)

def WittSubspaceStruct42 : Prop :=
  ∀ (σ : Type) [Fintype σ] (κ : ℕ), card (DegStruct8 σ κ) ≤ (κ + 1) ^ card σ

def IsSumExistsPred24 : Prop :=
  ∀ (A W r : ℝ) (d b : ℕ), 0 ≤ A → 0 ≤ W → 0 < r → A ≤ b → W ≤ b → d ≤ b → 1 ≤ b * r →
    ∃ Γ : ℕ → ℕ, (∀ j, A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j) ∧
      ∀ j, Γ j ≤ (6 * b ^ 3 + 2) ^ (j + 1)

def PolynomialRingsNs316 : Prop := IsMvpolyPolyLtPred34 → IsMvpolyPolyLePred36 → WittSubspaceStruct42 → IsSumExistsPred24 →
  Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.IsWittSubspaceEqPred898

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs52

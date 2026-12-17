import Proofs.NumberField.NumberFieldPlaceMvpolyMem5

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def aux_sym_280.aux_decl_869 {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : aux_sym_280 F n k ι κ Φ Ψ)
    (x : Fin 2 → ι) : Prop := (∀ i, c.w (x i) = 1) ∧ 8 * numberFieldFinrankLogDef_47 n F ≤ c.θ ∧
  (∀ v : InfinitePlace F, Real.exp (c.θ - 5) ≤ max (v (c.z (x 0))) (v (c.z (x 1)))) ∧
  4 * Real.log (Ideal.absNorm (Ideal.span {c.z (x 0), c.z (x 1)})) ≤ finrank ℚ F * c.θ
def numberFieldMvpolyFinrankDef_119 (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : aux_sym_280 F n k ι κ Φ Ψ) (x : Fin 2 → ι), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card Φ * (Fintype.card Ψ + 1) ≤ a → a ≤ k → c.aux_decl_869 x →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ∃ (h : MvPolynomial (Fin 2) (aux_sym_7932 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ k ∧
      aux_sym_2528 p (fun _ : ι => n) (aux_sym_7932 p) (rename x h) ∈ Submodule.span (aux_sym_7932 p) {P | c.auxDef_11207 p P} * submoduleDef_45 p _ (aux_sym_7932 p) 1 k) →
    c.θ < C k * (1 + Real.log (finrank ℚ F)) ^ E
def auxDef_2888 : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < E → 0 < n → 3 ≤ a → numberFieldFinrankLogDef_99 E n (7 * a) B →
  numberFieldMvpolyFinrankDef_119 E n a (auxDef_13794 B)

def numberFieldPlaceFinrankDef_38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b Δ : 𝓞 F) (θ : ℝ), Δ ≠ 0 → aux_sym_2211 a ≤ θ → aux_sym_2211 b ≤ θ →
  32 * (aux_sym_2211 Δ + Real.log (3 * finrankExpDef F)) ≤ θ → 320 ≤ θ → (∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)) →
  4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ → ∃ (j : ℕ) (M : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ M ≠ 0 ∧
    Δ ∣ M ∧ 3 * aux_sym_2211 M ≤ θ ∧ (∀ v : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * v ((a + j * b : 𝓞 F) : F)) ∧
    ∀ N : ℕ, Real.exp (3 * θ) ≤ N → ∃ s t : 𝓞 F, Δ ∣ s ∧ Δ ∣ t ∧ N * M = s * (a + j * b) + t * b ∧
      aux_sym_2211 s ≤ Real.log N - θ / 2 ∧ aux_sym_2211 t ≤ Real.log N - θ / 2
def AuxNs6042 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι ι' κ κ' : Type) (f : ι → ι') (g : κ → κ')
  (ρ : κ → MvPolynomial ι ℤ) (ρ' : κ' → MvPolynomial ι' ℤ) (u : ι) (u' : ℕ → ι') (e : ℕ → ℕ) (τ' : ι' → ℝ) (γ : ℕ → ℝ),
  (∀ i, ρ' (g i) = rename f (ρ i)) → u' 0 = f u → e 0 = 1 →
  let φ := ev (aux_sym_7932 p) (fun _ : ι => n) fun l => aux_sym_3790 p (fun _ : ι' => n) (aux_sym_7932 p) (f l)
  (∀ P ∈ submoduleDef_112 p n k ρ, φ P ∈ submoduleDef_112 p n k ρ') ∧ (∀ x, φ (aux_sym_9980 p n x) = aux_sym_9980 p n (rename f x)) ∧
  (∀ (D : ℝ), ∀ P ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_7932 p) 1 D, φ P ∈ submoduleDef_45 p (fun _ : ι' => n) (aux_sym_7932 p) 1 D) ∧
  ∀ P ∈ wittMvpolySubmoduleDef_24 p n k (fun i => map (Int.castRingHom (AuxNs265 p)) (ρ i)) (fun _ => u) (fun _ => 1) (τ' ∘ f) (fun _ => γ 0) 1,
    φ P ∈ wittMvpolySubmoduleDef_24 p n k (fun i => map (Int.castRingHom (AuxNs265 p)) (ρ' i)) u' e τ' γ 1
def AuxNs5137 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k₁ k' G j δ : ℕ) (ι κ : Type) (x : Fin 6 → ι) (i₀ i₁ : κ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → ι) (e : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (Ω : MvPolynomial ι ℤ) (W : ℝ)
  (h : MvPolynomial (Fin 2) (aux_sym_7932 p)), 0 < n → h ≠ 0 → h.IsHomogeneous δ → δ ≤ k → k₁ + 3 * (G + 2 * k + 1) ≤ k' →
  ρ i₀ = X (x 2) - X (x 0) - (j : MvPolynomial ι ℤ) * X (x 1) → ρ i₁ = X (x 5) - X (x 3) * X (x 2) - X (x 4) * X (x 1) → u 1 = x 2 → e 1 = G →
  aux_sym_9980 p n Ω ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k₁ ⊓ submoduleDef_45 p _ (aux_sym_7932 p) τ W → W + k * τ (x 2) + (G + k) * τ (x 5) ≤ γ 1 →
  aux_sym_9980 p n Ω * aux_sym_2528 p (fun _ : ι => n) (aux_sym_7932 p) (rename ![x 0, x 1] h) ∈
    (aux_sym_8787 p (aux_sym_7932 p) n k' (fun i => symbol p n (ρ i)) ⊔
      wittMvpolySubmoduleDef_24 p n k' (fun i => map (Int.castRingHom (AuxNs265 p)) (ρ i)) u e τ γ 1) * submoduleDef_45 p _ (aux_sym_7932 p) 1 k₁ →
  aux_sym_9980 p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) ∈ wittMvpolySubmoduleDef_24 p n k' (fun i => map (Int.castRingHom (AuxNs265 p)) (ρ i)) u e τ γ 2

abbrev auxDef_3233 (ι Φ Ψ : Type) : Type := Ext ι Φ Ψ ⊕ Fin 5 ⊕ Φ
open Classical in
def mvpolyFinsetDef_4 {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (j : ℕ) :
    (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ → MvPolynomial (auxDef_3233 ι Φ Ψ) ℤ
  | .inl i => rename .inl (mvpolyFinsetSumDef_13 ρ Λ μ use i)
  | .inr (.inl false) => X (.inr (.inl 0)) - X (.inl (.inl (x 0))) - (j : MvPolynomial _ ℤ) * X (.inl (.inl (x 1)))
  | .inr (.inl true) => X (.inr (.inl 3)) - X (.inr (.inl 1)) * X (.inr (.inl 0)) - X (.inr (.inl 2)) * X (.inl (.inl (x 1)))
  | .inr (.inr (f, ψ)) => if ψ ∈ use f then X (.inr (.inl 4)) * X (.inl (.inr (.inr (.inr (f, ψ, false))))) -
      X (.inr (.inr f)) * rename (.inl ∘ .inl) (μ f ψ) else 0
def omega {ι Φ Ψ : Type} [Fintype Φ] (Λ : Φ → MvPolynomial ι ℤ) : MvPolynomial (auxDef_3233 ι Φ Ψ) ℤ :=
  X (.inl (.inr (.inl 1))) * ∑ f, X (.inr (.inr f)) * rename (.inl ∘ .inl) (Λ f)

def AuxNs5802 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (p : ℕ) [Fact p.Prime]
  (n k k' G W j : ℕ) (c : aux_sym_280 F n k ι κ Φ Ψ) (x : Fin 2 → ι) (u : ℕ → auxDef_3233 ι Φ Ψ) (e : ℕ → ℕ) (τ : auxDef_3233 ι Φ Ψ → ℝ)
  (γ : ℕ → ℝ) (t : ℝ) (h : MvPolynomial (Fin 2) (aux_sym_7932 p)), 0 < n → k + 3 ≤ k' → 0 ≤ t → u 0 = .inl (.inr (.inl 0)) → e 0 = 1 →
  γ 0 = (G + 1) * t → (∀ l, τ (.inl (.inl l)) = c.w l * t) → τ (.inl (.inr (.inl 1))) = t →
  (∀ f ψ, τ (.inl (.inr (.inr (.inr (f, ψ, false))))) ≤ ((G : ℝ) - c.E - c.lam f + c.mu f ψ) * t) →
  (∀ f, τ (.inr (.inr f)) ≤ ((W : ℝ) - c.lam f) * t) →
  aux_sym_2528 p (fun _ : ι => n) (aux_sym_7932 p) (rename x h) ∈ Submodule.span (aux_sym_7932 p) {P | c.auxDef_11207 p P} * submoduleDef_45 p _ (aux_sym_7932 p) 1 k →
  aux_sym_9980 p n (omega c.Λ) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (2 * k + 2 : ℕ) ⊓ submoduleDef_45 p _ (aux_sym_7932 p) τ ((W + 1) * t) ∧
    aux_sym_9980 p n (omega c.Λ) * aux_sym_2528 p (fun _ : auxDef_3233 ι Φ Ψ => n) (aux_sym_7932 p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) ∈
      (aux_sym_8787 p (aux_sym_7932 p) n k' (fun i => symbol p n (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j i)) ⊔ wittMvpolySubmoduleDef_24 p n k'
        (fun i => map (Int.castRingHom (AuxNs265 p)) (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1) *
        submoduleDef_45 p _ (aux_sym_7932 p) 1 (2 * k + 2 : ℕ)

def numberFieldFinrankLogDef_80 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : aux_sym_280 F n k ι κ Φ Ψ) (H : NumberFieldPlaceFinrankStruct c) (x : Fin 2 → ι), 0 < n → 3 ≤ k → Fintype.card Φ ≤ k → c.aux_decl_869 x →
  ∃ (j : ℕ) (a M β : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ a ≠ 0 ∧ M ≠ 0 ∧ β ≠ 0 ∧ 15 * c.θ ≤ 16 * aux_sym_4393 a ∧ aux_sym_2211 a ≤ 2 * c.θ ∧
    aux_sym_2211 M ≤ c.θ ∧ aux_sym_2211 β ≤ 13 * k ^ 4 * c.θ ∧ ∀ q i : ℕ, 2 ≤ q → i * Real.log q ≤ c.θ → c.θ ≤ (i + 1) * Real.log q → 0 < i →
    ∃ (Y : auxDef_3233 ι Φ Ψ → 𝓞 F) (e : auxDef_3233 ι Φ Ψ → ℕ), (∀ l, Y (.inl (.inl l)) = c.z l ∧ e (.inl (.inl l)) = c.w l * i) ∧
      Y (.inl (.inr (.inl 0))) = H.U ∧ (Y (.inl (.inr (.inl 1))) = H.M ∧ e (.inl (.inr (.inl 1))) = i) ∧
      (∀ f ψ, e (.inl (.inr (.inr (.inr (f, ψ, false))))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i) ∧
      (Y (.inr (.inl 0)) = a ∧ e (.inr (.inl 0)) = i) ∧ (Y (.inr (.inl 3)) = M ∧ e (.inr (.inl 3)) = i / 2) ∧
      (∀ f, Y (.inr (.inr f)) = β * H.y f ∧ e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) ∧
      (∀ l, auxDef_11231 n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        aux_sym_2211 (Y l) - e l * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) ∧
      ∀ r, aeval (fun l => (Y l : F) / (q : F) ^ e l) (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j r) = 0

def auxDef_3376 : Prop := AuxNs6042 → AuxNs5802
def AuxNs6216 : Prop := auxDef_5163 → numberFieldLogCardDef_2 → AuxNs2269 → numberFieldPlaceFinrankDef_38 → numberFieldFinrankLogDef_80
def AuxNs1050 : Prop := numberFieldPlaceProdDef_3 → numberFieldPlaceDef_8 → numberFieldPlaceFinrankDef_38
def AuxNs3911 : Prop := numberFieldCardDef_6 → AuxNs1159 → numberFieldFinrankLogDef_80 → AuxNs5802 → AuxNs5137 → auxDef_2888

end aux_sym_5167.Flat

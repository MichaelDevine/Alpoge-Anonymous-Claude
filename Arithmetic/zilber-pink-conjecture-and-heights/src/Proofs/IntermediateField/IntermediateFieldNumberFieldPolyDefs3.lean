import Proofs.Matrix.MatrixDetFinrank24
import Proofs.NumberField.NumberFieldMvpolyPoly133

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix NumberField
open L (aux_sym_10576)
open aux_sym_7836 (aux_sym_10647)
open E (AuxStruct297 AuxNs5436)
open aux_sym_2639 (aux_sym_10136 aux_sym_11009 aux_sym_1505 AuxNs104 AuxNs21 AuxNs3239 aux_sym_251 aux_sym_6077)
open aux_sym_10278 (aux_sym_9701)
open W (auxDef_194)

section
variable {n n' : ℕ} (L : MatrixSumStruct n) (L' : MatrixSumStruct n') {K : Type} [Field K]
structure AuxNs2394 (T : Submodule K (aux_sym_3583 n K)) where
  m : ℕ
  z : Fin m → aux_sym_3583 n K
  π : Fin m → aux_sym_5046 n K
  α : Fin m → aux_sym_3583 n K →ₗ[K] K
  aux_sym_6568 : Fin m → Fin m
  A : Fin m → Fin m → ℤ
  dec : ∀ y, y - ∑ i, π i *ᵥ y ∈ T ∧ ∀ i, π i *ᵥ y ∈ Submodule.span K {z i}
  aux_sym_3763 : ∀ i, z i ≠ 0 ∧ π i *ᵥ z i = z i ∧ (∀ j, j ≠ i → π j *ᵥ z i = 0) ∧ ∀ s ∈ T, π i *ᵥ s = 0
  aux_sym_7358 : ∀ s ∈ T, (∀ s' ∈ T, ad L K s *ᵥ s' = 0) ∧ ∀ i, ad L K s *ᵥ z i = α i s • z i ∧ α (aux_sym_6568 i) s = -α i s
  inj : ∀ i j, (∀ s ∈ T, α i s = α j s) → i = j
  co : ∀ i, ad L K (z i) *ᵥ z (aux_sym_6568 i) ∈ T ∧ A i i = 2 ∧ ∀ j, α j (ad L K (z i) *ᵥ z (aux_sym_6568 i)) = A i j ∧ |A i j| ≤ n
def aux_sym_10453 (e : aux_sym_5046 n K) : Prop := e * e = e ∧ eᵀ * aux_sym_9261 L K = aux_sym_9261 L K * e ∧ (∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) ∧
  (∃ a, ad L K (e *ᵥ a) * e ≠ 0) ∧ ∀ V ≤ LinearMap.range e.mulVecLin, (∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V) →
    V = ⊥ ∨ V = LinearMap.range e.mulVecLin
def AuxNs30 (e : aux_sym_5046 n K) (e' : aux_sym_5046 n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop := aux_sym_10453 L e ∧ aux_sym_10453 L' e' ∧ ψ * e = ψ ∧
  LinearMap.range ψ.mulVecLin = LinearMap.range e'.mulVecLin ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
variable {L} {T T' : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) (v : Val K)
def AuxNs2394.c (i : Fin R.m) : aux_sym_3583 n K := ad L K (R.z i) *ᵥ R.z (R.aux_sym_6568 i)
def AuxNs2394.aux_sym_9112 (e : aux_sym_5046 n K) : Prop := (∀ s ∈ T, ad L K s * e = e * ad L K s) ∧ (∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.aux_sym_6568 i →
  ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0) ∧ 2 ≤ Module.finrank K ↥(LinearMap.range e.mulVecLin ⊓ T)
def AuxNs2394.AuxStruct77 (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := ∀ i y s, 0 ≤ s → AuxNs34 v s (φ *ᵥ y) → AuxNs34 v (b * s) (φ *ᵥ R.π i *ᵥ y)
def AuxNs2394.aux_sym_9917 (e : aux_sym_5046 n K) (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := (∀ i, e *ᵥ R.z i = R.z i → ∀ j k,
  v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k) ≤ b) ∧
  ∀ s ∈ T, ∀ r, 0 ≤ r → (∀ i, e *ᵥ R.z i = R.z i → v.ν (R.α i s) ≤ r) → AuxNs34 v (b * r) (φ *ᵥ e *ᵥ s)
variable (L)
def Is (e : aux_sym_5046 n K) (ψ : Matrix (Fin n') (Fin n) K) (𝒜 : Subgroup (GL (Fin n) K)) : Prop := 𝒜 ≤ aux_sym_10459 L v 1 ⊓ aux_decl_411 {e} ∧
  ∀ g ∈ 𝒜, ∀ y s, AuxNs34 v s (ψ *ᵥ y) → AuxNs34 v s (ψ *ᵥ g.1 *ᵥ y)
def AuxNs4126 (c : ℕ) (e : aux_sym_5046 n K) (ψ : Matrix (Fin n') (Fin n) K) (T : Submodule K (aux_sym_3583 n K)) (a : aux_sym_3583 n K) : Prop :=
  a ∈ T ∧ a ≠ 0 ∧ e *ᵥ a = a ∧ aux_sym_9732 L c a ∧ ∀ σ : K ≃+* K, (∀ x, v.ν (σ x) = v.ν x) → e.map σ = e → ψ.map σ = ψ →
    (∀ s, σ ∘ s ∈ T ↔ s ∈ T) → σ ∘ a = a
variable {L} [CharZero K] (R' : AuxNs2394 L T')
structure aux_sym_6279 (c : ℕ) (b : ℝ) (e : aux_sym_5046 n K) (e' : aux_sym_5046 n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop where
  ok : AuxNs149 L v c b ∧ AuxNs149 L' v c b
  aux_sym_6886 : AuxNs30 L L' e e' ψ ∧ R.aux_sym_9112 e ∧ R'.aux_sym_9112 e
  aux_sym_2926 : aux_sym_8736 v b e ∧ aux_sym_8736 v b e' ∧ (∀ i, aux_sym_8736 v b (R.π i)) ∧ (∀ i, aux_sym_8736 v b (R'.π i)) ∧ R.AuxStruct77 v ψ b ∧ R'.AuxStruct77 v ψ b
structure aux_sym_4952 (T' : Submodule K (aux_sym_3583 n K)) (c : ℕ) (e : aux_sym_5046 n K) (μ h x E F hw : aux_sym_3583 n K) (B : Prop) : Prop where
  ty : aux_sym_6522 L c e h x E F B
  mem : h ∈ T ∧ x ∈ T ∧ E ∈ Set.range R.z ∧ F ∈ Set.range R.z ∧ (x - e *ᵥ x = μ - e *ᵥ μ ∨ e *ᵥ x = x)
  w : hw ∈ T' ∧ e *ᵥ hw = hw ∧ hw ≠ 0 ∧ aux_sym_9732 L c hw
variable (L) in
def aux_sym_6738 (T : Submodule K (aux_sym_3583 n K)) (c : ℕ) (e : aux_sym_5046 n K) (ψ : Matrix (Fin n') (Fin n) K) (h hw : aux_sym_3583 n K) (r : ℝ) : Prop :=
  (∀ i, aux_sym_7087 v r (lo L hw i) (lo L h i) ∧ aux_sym_7087 v r (lo L h i) (lo L hw i)) ∧ (∃ a, AuxNs4126 L v c e ψ T a) ∧
  ∀ 𝒜, Is L v e ψ 𝒜 → (aux_sym_7328 L v h r).relIndex 𝒜 ≠ 0 ∧ (aux_sym_7328 L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n
end

def aux_sym_4436 : Prop := ∀ n n' (L : MatrixSumStruct n) (L' : MatrixSumStruct n') (K : Type) [Field K] [CharZero K] T (R : AuxNs2394 L T) (e : aux_sym_5046 n K) e' ψ,
  (aux_sym_9261 L K).det ≠ 0 → (aux_sym_9261 L' K).det ≠ 0 → AuxNs30 L L' e e' ψ → R.aux_sym_9112 e → (∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0) ∧
  (∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ aux_sym_9261 L' K *ᵥ ψ *ᵥ b =
    q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace) ∧ (∀ s ∈ T, e *ᵥ s ∈ T) ∧ ∀ i, (e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0) ∧
    ((∀ s ∈ T, R.α i (e *ᵥ s) = 0) → ad L K (R.z i) * e = 0) ∧ (e *ᵥ R.z i = R.z i → e *ᵥ R.z (R.aux_sym_6568 i) = R.z (R.aux_sym_6568 i) ∧
      aux_sym_9732 L 2 (R.c i) ∧ ∀ j, j ≠ i → j ≠ R.aux_sym_6568 i → |R.A i j| ≤ 1)
def auxDef_5044 (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : MatrixSumStruct n} (_ : MatrixSumStruct n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (aux_sym_3583 n K)},
    AuxNs2394 L T → AuxNs2394 L T' → Val K → ℝ → aux_sym_5046 n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (L : MatrixSumStruct n) (L' : MatrixSumStruct n') (K : Type) [Field K] [CharZero K] T T' (R : AuxNs2394 L T) (R' : AuxNs2394 L T') (v : Val K) b e e' ψ,
    aux_sym_6279 L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def aux_sym_7279 : Prop := auxDef_5044 fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.aux_sym_9917 v e ψ (b ^ C) ∧ R.aux_sym_9917 v e e (b ^ C) ∧
  ∀ a ∈ T, aux_sym_9732 L c a → AuxNs34 v (b ^ C) a
def linearMapDef_97 : Prop := auxDef_5044 fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, AuxNs4126 L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', aux_sym_3254 L v c V a r u ∧ aux_sym_3254 L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def AuxNs3028 : Prop := ∀ n, ∃ c₀, ∀ c, c₀ ≤ c → ∀ (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K] T (R : AuxNs2394 L T) (e : aux_sym_5046 n K) μ a,
  (aux_sym_9261 L K).det ≠ 0 → aux_sym_10453 L e → R.aux_sym_9112 e → μ ∈ T → aux_sym_9732 L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → aux_sym_9732 L c a →
  ∃ h x E F B, aux_sym_4952 R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def auxDef_4762 : Prop := auxDef_5044 fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, aux_sym_9732 L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, aux_sym_4952 R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ aux_sym_6738 L v T c e ψ h hw r

structure aux_sym_360 (l : ℕ) [Fact l.Prime] extends Val ℂ where
  κ : ℚ_[l] →+* ℂ
  nm : ∀ a, ν (κ a) = ‖a‖
  iso : ∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → ∀ z, ν (σ z) = ν z
  fix : ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → σ z = z) → z ∈ κ.range
  aux_sym_4629 : ∀ (σ : ℂ ≃+* ℂ) (F : AuxStruct297), FiniteDimensional ℚ F → (∀ z ∈ F, ν (σ z) < 1 ↔ ν z < 1) →
    ∃ ρ : ℂ ≃+* ℂ, (∀ a, ρ (κ a) = κ a) ∧ ∀ z ∈ F, ρ z = σ z
def aux_sym_360.AuxNs399 {l : ℕ} [Fact l.Prime] (v : aux_sym_360 l) (σ : ℂ ≃+* ℂ) : Prop := ∀ a, σ (v.κ a) = v.κ a
def aux_sym_9214 (F : AuxStruct297) (σ τ : ℂ ≃+* ℂ) : Prop := ∀ z ∈ F, σ z = τ z
def auxDef_3310 : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (aux_sym_360 l) ∧ (∀ (v : Val ℂ) z, IsIntegral ℤ z → v.ν z ≤ 1) ∧
  ∀ (d a : ℕ) (z : ℂ), (minpoly ℚ z).natDegree ≤ d → IsIntegral ℤ ((l : ℂ) ^ (a + 1) * z) → ¬ IsIntegral ℤ ((l : ℂ) ^ a * z) →
    ∃ v : aux_sym_360 l, (l : ℝ) ^ (a + 1) ≤ v.ν z ^ (2 * d)
def numberFieldFinrankRingHomDef_21 : Prop := ∀ (F : AuxStruct297) [NumberField F] (ξ : F) (s : ℚ) (R : ℝ), ξ ≠ 0 → s ≠ 0 → (∀ τ : F →+* ℂ, ‖τ ξ‖ ≤ R) →
  (∀ (l : ℕ) [Fact l.Prime], ∃ v : aux_sym_360 l, ∏ τ : F →+* ℂ, v.ν (τ ξ) ≤ ‖(s : ℚ_[l])‖) → |(s : ℝ)| ≤ R ^ Module.finrank ℚ F
def numberFieldFinrankRingHomDef_42 : Prop := ∀ d, ∃ c : ℕ, ∀ (F : AuxStruct297) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def aux_sym_10200 : Prop := ∃ c : ℕ, ∀ f, ∃ F : AuxStruct297, FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : aux_sym_360 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.AuxNs399 σ → ∃ τ ∈ s, aux_sym_9214 F σ τ
def auxDef_2625 : Prop := ∀ d, ∃ c : ℕ, ∀ (F K : AuxStruct297) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def auxDef_6581 : Prop := ∀ d, ∃ c : ℕ, ∀ (F : AuxStruct297) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, aux_sym_360 l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).AuxNs399 ρ ∧ aux_sym_9214 F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).AuxNs399 ρ ∧ aux_sym_9214 F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def cardDef_110 : Prop := ∀ k : ℕ, ∃ c : ℕ, ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card

def AuxNs5577 {a b : Type} (q : ℕ) (A : Matrix a b ℂ) : Prop := ∀ i, aux_sym_10136 (((q : ℂ) • A) i)
def matrixComplexDef_135 {a b : Type} (F : AuxStruct297) (A : Matrix a b ℂ) : Prop := ∀ i j, A i j ∈ F
structure aux_sym_9152 {D : AuxStruct54} (x : aux_sym_3583 D.n ℝ) {𝔱 : aux_sym_5898 D.n} (δ : aux_sym_5046 D.n ℚ) (R : AuxNs2394 D.L (aux_sym_13 𝔱)) (F : AuxStruct297) (q : ℕ) : Prop where
  pt : D.aux_sym_7570 𝔱 x ∧ 0 < q ∧ Lie.aux_sym_3590 F
  pr : ∀ i, R.π i ∈ Algebra.adjoin ℂ {aux_sym_9701 δ} ∧ AuxNs5577 q (R.π i) ∧ matrixComplexDef_135 F (R.π i) ∧ (∀ j, R.z i j ∈ F) ∧
    (R.π i).map star = R.π (R.aux_sym_6568 i) ∧ ∀ σ : ℂ ≃+* ℂ, ∃ j, (R.π i).map σ = R.π j
  aux_sym_8744 : ∀ c, ∀ a ∈ aux_sym_13 𝔱, aux_sym_9732 D.L c a → star a = -a ∧ ∀ j, a j ∈ F
def polyComplexDef_4 : Prop := ∀ D : AuxStruct54, auxDef_194 D → ∃ c : ℕ, ∀ y U t (E : ℕ) x 𝔱 δ, AuxNs104 D y U t E x 𝔱 δ → ∃ (R : AuxNs2394 D.L (aux_sym_13 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ aux_sym_9152 x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
structure aux_sym_2821 (D : AuxStruct54) (U 𝔱 : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (e ε : aux_sym_5046 D.n ℂ) (μ : aux_sym_3583 D.n ℂ) (w : GL (Fin D.n) ℂ) (q : ℕ) : Prop where
  fa : ε * ε = ε ∧ ε * e = e ∧ ε ∈ aux_sym_5619 D.L ℂ ∧ ∀ ω ∈ aux_sym_5619 D.L ℂ, ∃ z : ℂ, ε * ω = z • ε
  mu : μ ∈ aux_sym_13 𝔱 ∧ ε *ᵥ μ = μ ∧ aux_sym_9732 D.L 1 μ ∧ e *ᵥ μ ≠ 0 ∧ μ - e *ᵥ μ ∈ aux_sym_13 (aux_sym_6077 D U t) ∧ aux_sym_6077 D U t ≤ 𝔱
  ww : w ∈ G D.L ℂ ∧ w.1 * e = e ∧ (∀ a ∈ aux_sym_13 𝔱, w ∈ aux_decl_371 a) ∧ 0 < q ∧ AuxNs5577 q w.1 ∧ AuxNs5577 q w⁻¹.1 ∧
    (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧ ∀ k ∈ G D.L ℂ, (k ∈ aux_decl_411 {e} → (∀ a ∈ aux_sym_13 (aux_sym_6077 D U t), k ∈ aux_decl_371 a) → k ∈ aux_decl_411 {w.1}) ∧
      ∀ a, a ≠ 0 → e *ᵥ a = a → k ∈ aux_decl_411 {w.1} ⊓ aux_decl_371 a → k ∈ aux_decl_411 {e}
def auxDef_4398 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : AuxNs2394 D.L (aux_sym_13 𝔱)) F, aux_sym_11009 D y U t B → aux_sym_1505 D U e →
  AuxNs104 D y U t E x 𝔱 δ → aux_sym_9152 x δ R F q → R.aux_sym_9112 e ∧ matrixComplexDef_135 F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ aux_sym_2821 D U 𝔱 t e ε μ w q'
def auxDef_8735 : Prop := ∀ D D' : AuxStruct54, ∃ (c : ℕ) (F₀ : AuxStruct297), FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.AuxNs458 U y → D'.AuxNs458 U' y' → AuxNs21 ψ U U' β e e' → D.AuxNs313 (aux_sym_251 D U) N → D'.AuxNs313 (aux_sym_251 D' U') N' →
    AuxNs30 D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, aux_sym_9214 F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : AuxNs2394 D.L T), R.aux_sym_9112 e →
      0 < c ∧ AuxNs5577 (c * N ^ 2) e ∧ AuxNs5577 (c * N' ^ 2) e'
end aux_sym_6671.aux_sym_6929

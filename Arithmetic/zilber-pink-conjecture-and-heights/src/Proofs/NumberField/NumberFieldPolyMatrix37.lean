import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs3
import Proofs.MvPolynomial.MvpolyPolyMatrix230

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix NumberField
open L (aux_sym_10576 aux_sym_2332)
open aux_sym_7836 (aux_sym_10647)
open E (AuxStruct297 AuxNs5436)
open aux_sym_2639 (aux_sym_10136 aux_sym_11009 aux_sym_1505 AuxNs104 AuxNs21 AuxNs3239 aux_sym_251 aux_sym_6077 complexDef_399 auxDef_5201 aux_sym_96 auxDef_8316 AuxNs5727 auxDef_150 AuxNs6506 AuxNs3073 submoduleLogCardDef aux_sym_3340)
open aux_sym_10278 (aux_sym_9701 aux_sym_8639 AuxNs363)
open W (auxDef_194 aux_sym_8415 aux_sym_816 AuxNs79 aux_sym_1372)

abbrev aux_sym_7730 := Nat.Primes
abbrev aux_sym_5566 (n : ℕ) := GL (Fin n) ℚ
section
variable {n : ℕ}
def aux_sym_8265 (l : ℕ) [Fact l.Prime] : aux_sym_5566 n →* aux_sym_9710 n l := GeneralLinearGroup.map (Rat.castHom ℚ_[l])
def aux_sym_9587 : aux_sym_5527 n →* aux_sym_5566 n := GeneralLinearGroup.map (Int.castRingHom ℚ)
def aux_sym_3824 {l : ℕ} [Fact l.Prime] (v : aux_sym_360 l) : aux_sym_9710 n l →* GL (Fin n) ℂ := GeneralLinearGroup.map v.κ
def aux_sym_7081 {a b : Type} (R : Type) [CommRing R] (A : Matrix a b ℤ) : Matrix a b R := A.map Int.cast
def AuxNs165 (L : MatrixSumStruct n) (a : aux_sym_3583 n ℂ) (u : ℂ) (g : aux_sym_5046 n ℂ) : Prop := ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = u ^ i • y
end
def Q (D : AuxStruct54) : Subgroup (aux_sym_5566 D.n) := G D.L ℚ ⊓ .closure {g | D.Hom D g.1}
def coprimeNormDef : Prop := ∀ D : AuxStruct54, (∀ g ∈ G D.L ℚ, (∀ l : aux_sym_7730, aux_sym_8265 l g ∈ G D.L ℚ_[l]) ∧ (g ∈ Q D ↔ D.AuxNs199 D g.1) ∧
    ((∃ x ∈ D.X, aux_sym_816 g.1 x ∈ D.X) → g ∈ Q D)) ∧
  (∀ (M : ℕ) g, 0 < M → ((∀ l : aux_sym_7730, aux_sym_5701 (aux_sym_10744 l) ‖(M : ℚ_[l])‖⁻¹ (aux_sym_8265 l g)) ↔ aux_sym_10647 M g.1) ∧ (3 ∣ M →
    (g ∈ (D.aux_sym_5807 M).map aux_sym_9587 ↔ g ∈ Q D ∧ ∀ l : aux_sym_7730, aux_sym_8265 l g ∈ aux_sym_10459 D.L (aux_sym_10744 l) ‖(M : ℚ_[l])‖))) ∧
  ∀ (q : ℕ) α, D.Hom D α → q.Coprime 3 → aux_sym_7836.Eqv q 3 α 1 → ∃ g ∈ Q D, g.1 = α
def AuxNs3054 : Prop := ∀ D, auxDef_194 D → ∀ (T : Finset aux_sym_7730) (g : ∀ l : aux_sym_7730, aux_sym_9710 D.n l) (M : ℕ), 0 < M → (∀ l ∈ T, g l ∈ aux_sym_9965 D.L ℚ_[l]) →
  (∀ l ∉ T, g l = 1) → ∃ q ∈ Q D, ∀ l : aux_sym_7730, (g l)⁻¹ * aux_sym_8265 l q ∈ aux_sym_10459 D.L (aux_sym_10744 l) ‖(M : ℚ_[l])‖

structure AuxStruct292 (D : AuxStruct54) (M : ℕ) (δ w : aux_sym_5566 D.n) where
  (K' P : ∀ l : aux_sym_7730, Subgroup (aux_sym_9710 D.n l))
  t : ∀ l : aux_sym_7730, aux_sym_9710 D.n l
  e : ∀ l : aux_sym_7730, aux_sym_5046 D.n ℚ_[l]
  (I J : aux_sym_7730 → ℕ)
  T : Finset aux_sym_7730
  pos : auxDef_194 D ∧ 0 < M ∧ 3 ∣ M ∧ ∀ l, l ∈ T ↔ l.1 ∣ M
  lo : ∀ l, aux_sym_9554 D.L (K' l) (P l) (aux_sym_8265 l δ) (aux_sym_8265 l w) (t l) (e l) (M.factorization l) (I l) (J l)
  q0 : ∃ q ∈ Q D, ∀ l, (t l)⁻¹ * aux_sym_8265 l q ∈ K' l
section
variable {D : AuxStruct54} {M : ℕ} {δ w : aux_sym_5566 D.n} (g : AuxStruct292 D M δ w)
def AuxStruct292.Γ : Subgroup (aux_sym_5527 D.n) := D.aux_sym_5807 3 ⊓ ⨅ l, (g.K' l).comap ((aux_sym_8265 l).comp aux_sym_9587)
def AuxStruct292.aux_sym_4990 : Set (aux_sym_5566 D.n) := {q | q ∈ Q D ∧ ∀ l, ∃ k ∈ g.P l, (k * g.t l)⁻¹ * aux_sym_8265 l q ∈ g.K' l}
def AuxStruct292.AuxNs163 (R : Finset (aux_sym_5566 D.n)) : Prop := ↑R ⊆ g.aux_sym_4990 ∧ ∀ q ∈ R, ∀ q' ∈ R, (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧
  (aux_sym_8265 l q')⁻¹ * d * aux_sym_8265 l q ∈ aux_sym_5953 D.L l) → q = q'
end
def auxDef_7153 : Prop := ∀ (D : AuxStruct54) M δ w (g : AuxStruct292 D M δ w), AuxNs5727 D g.Γ M ∧ (∀ q ∈ g.aux_sym_4990, aux_sym_10647 M q.1) ∧ ∃ R R' : Finset (aux_sym_5566 D.n),
  R' ⊆ R ∧ ↑R ⊆ g.aux_sym_4990 ∧ R.card ≤ 2 * M ^ (3 * D.n ^ 2) ∧ (∀ q ∈ g.aux_sym_4990, ∃ q' ∈ R, q'⁻¹ * q ∈ g.Γ.map aux_sym_9587) ∧ g.AuxNs163 R' ∧
    R'.card = ∏ l ∈ g.T, g.J l
def complexFinsetCardDef_5 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : AuxStruct54) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : aux_sym_5566 D.n × aux_sym_5566 D.n → Set (aux_sym_5566 D.n)), D.n ≤ n →
  AuxNs79 D 3 k z Δ → AuxNs5727 D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ aux_sym_10647 N a.1) ∧
          ∀ γ ∈ (D.aux_sym_5807 3).map aux_sym_9587, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (aux_sym_5566 D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map aux_sym_9587) →
  auxDef_150 D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, aux_sym_816 δ.1.1 x = x ∧ aux_sym_816 δ.2.1 x = x ∧ y = aux_sym_816 g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def complexProdDef_20 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : AuxStruct54) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : AuxStruct292 D M δ w), D.n ≤ n → AuxNs79 D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ aux_sym_10647 N a.1 ∧ aux_sym_816 a.1 x = x) →
  auxDef_150 D g.Γ {y | ∃ q ∈ g.aux_sym_4990, y = aux_sym_816 q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)

structure aux_sym_7990 (D D₁ : AuxStruct54) (F : AuxStruct297) (ε : aux_sym_5046 D.n ℂ) (q : ℕ) where
  ι : Matrix (Fin D₁.n) (Fin D.n) ℤ
  J : Matrix (Fin D₁.n) (Fin D.n) ℂ
  J' : Matrix (Fin D.n) (Fin D₁.n) ℂ
  m : ℕ
  O : Fin m → aux_sym_5046 D₁.n ℤ
  X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ
  s : Finset (ℂ ≃+* ℂ)
  aux_sym_10091 : auxDef_194 D₁ ∧ 0 < q ∧ aux_sym_8415 D D₁ (aux_sym_7081 ℚ ι) 1 q ∧ (aux_sym_9261 D₁.L ℤ).det ∣ q ∧ ∀ ω ∈ W.auxDef_2239 D, ∃ ω' ∈ W.auxDef_2239 D₁, aux_sym_7081 ℚ ι * ω = ω' * aux_sym_7081 ℚ ι
  one : ∑ i, O i * ι * X i = 1 ∧ ∀ i, E.auxDef_2239 D₁ ⊤ (O i)
  aux_sym_4775 : J' * J = ε ∧ J * ε = J ∧ ε * J' = J' ∧ J * J' * aux_sym_7081 ℂ ι = J ∧ J * J' ∈ aux_sym_5619 D₁.L ℂ ∧ (∀ ω ∈ aux_sym_5619 D₁.L ℂ, ∃ z : ℂ, ω * J = z • J) ∧
    ∀ a, ad D₁.L ℂ (J *ᵥ a) = J * ad D.L ℂ a * J'
  rat : matrixComplexDef_135 F J ∧ matrixComplexDef_135 F J' ∧ AuxNs5577 q J ∧ AuxNs5577 q J' ∧ (∀ σ : ℂ ≃+* ℂ, (¬ aux_sym_9214 F σ (.refl ℂ) → J' * J.map σ = 0) ∧ ∃! τ, τ ∈ s ∧ aux_sym_9214 F σ τ) ∧
    ∑ σ ∈ s, (J * J').map σ = 1
def aux_sym_1065 (F : AuxStruct297) : Prop := FiniteDimensional ℚ F ∧ ∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z
def numberFieldFinrankComplexDef_4 : Prop := ∀ D, auxDef_194 D → ∀ f, ∃ c : ℕ, ∀ (F : AuxStruct297) [NumberField F] (ε : aux_sym_5046 D.n ℂ), aux_sym_1065 F → Module.finrank ℚ F ≤ f → matrixComplexDef_135 F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ aux_sym_5619 D.L ℂ → (∀ ω ∈ aux_sym_5619 D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : AuxStruct54) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (aux_sym_7990 D D₁ F ε q)
section
variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q)
def aux_sym_7990.ext (R : Type) [CommRing R] (k : aux_sym_5046 D.n R) : aux_sym_5046 D₁.n R := ∑ i, aux_sym_7081 R (b.O i * b.ι) * k * aux_sym_7081 R (b.X i)
def aux_sym_7990.aux_sym_10408 (A : aux_sym_5566 D₁.n) (A₀ : aux_sym_5046 D.n ℂ) : Prop := A ∈ G D₁.L ℚ ∧ b.J' * aux_sym_9701 A.1 = A₀ * b.J'
def aux_sym_7990.aux_sym_79 (R : Finset (aux_sym_5566 D₁.n)) : Finset (aux_sym_3340 D D₁) := R.image fun a => a⁻¹.1 * aux_sym_7081 ℚ b.ι
structure aux_sym_7990.aux_sym_6097 {l : ℕ} [Fact l.Prime] (v : aux_sym_360 l) (L : AuxStruct297) (e₀ : aux_sym_5046 D.n ℂ) (h₀ x₀ : aux_sym_3583 D.n ℂ) (e₁ e : aux_sym_5046 D₁.n ℚ_[l])
    (h h' x : aux_sym_3583 D₁.n ℚ_[l]) : Prop where
  on : b.J' * e₁.map v.κ = b.J' ∧ b.J' * e.map v.κ = e₀ * b.J' ∧ b.J' *ᵥ (v.κ ∘ h) = h₀ ∧ b.J' *ᵥ (v.κ ∘ x) = x₀
  off : ∀ σ : ℂ ≃+* ℂ, (¬ ∃ ρ, v.AuxNs399 ρ ∧ aux_sym_9214 F σ ρ) → b.J'.map σ * e₁.map v.κ = 0 ∧
    (aux_sym_9214 L σ (.refl ℂ) → b.J'.map σ *ᵥ (v.κ ∘ h') = h₀) ∧ (b.J'.map σ *ᵥ (v.κ ∘ h') = 0 ∨
      ∃ ρ, v.AuxNs399 ρ ∧ aux_sym_9214 (L ⊓ F) σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h') = ρ ∘ h₀)
end
def auxDef_9744 (P : ∀ {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ}, aux_sym_7990 D D₁ F ε q → Prop) : Prop :=
  ∀ D D₁ F ε q (b : aux_sym_7990 D D₁ F ε q), ε ∈ aux_sym_5619 D.L ℂ → P b
def auxDef_10730 : Prop := auxDef_9744 fun {D D₁ F ε _} b => (∀ (K : Type) [Field K] (κ : K →+* ℂ), ∃ Φ : G D.L K →* G D₁.L K, ∀ k,
    (Φ k).1.1 = b.ext K k.1.1 ∧ (Φ k).1.1 * aux_sym_7081 K b.ι = aux_sym_7081 K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ) ∧
  (∀ A₀ ∈ G D.L ℂ, matrixComplexDef_135 F A₀.1 → ∃ A, b.aux_sym_10408 A A₀.1) ∧ ∀ (σ : ℂ ≃+* ℂ), ∀ k ∈ G D₁.L ℂ, ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ

structure AuxStruct101 (D D' : AuxStruct54) where
  (y x x' : aux_sym_3583 D.n ℝ)
  (U 𝔱 h_step_6848 : aux_sym_5898 D.n)
  t : aux_sym_3583 D.n ℤ
  U' : aux_sym_5898 D'.n
  β : aux_sym_3340 D D'
  e : aux_sym_5046 D.n ℂ
  e' : aux_sym_5046 D'.n ℂ
  ψ : Matrix (Fin D'.n) (Fin D.n) ℂ
  (p p' N : ℕ)
  F : AuxStruct297
structure AuxNs2662 {D D' : AuxStruct54} (i : AuxStruct101 D D') (c q : ℕ) where
  (δ δ' : aux_sym_5046 D.n ℚ)
  R : AuxNs2394 D.L (aux_sym_13 i.𝔱)
  R' : AuxNs2394 D.L (aux_sym_13 i.h_step_6848)
  (L L' : AuxStruct297)
  ε : aux_sym_5046 D.n ℂ
  μ : aux_sym_3583 D.n ℂ
  w : GL (Fin D.n) ℂ
  u : ℂ
  hy : auxDef_194 D ∧ D.AuxNs458 i.U i.y ∧ AuxNs21 i.ψ i.U i.U' i.β i.e i.e' ∧ i.p.Prime ∧ i.p'.Prime ∧ (i.p * i.p').Coprime 3 ∧
    i.p * i.p' ∣ q ∧ auxDef_5201 D i.F i.e i.h_step_6848 ∧ IsLeast {N | complexDef_399 i.ψ (i.p * i.p') N} i.N
  aux_sym_638 : aux_sym_9152 i.x δ R L q ∧ aux_sym_9152 i.x' δ' R' L' q ∧ Module.finrank ℚ ↥(L ⊔ L') ≤ c
  aux_sym_5284 : aux_sym_2821 D i.U i.𝔱 i.t i.e ε μ w q ∧ aux_sym_6077 D i.U i.t ≤ i.h_step_6848 ∧ AuxNs30 D.L D'.L i.e i.e' i.ψ ∧ R.aux_sym_9112 i.e ∧ R'.aux_sym_9112 i.e ∧ AuxNs5577 q i.e
  pd : ∀ v : Val ℂ, v.ν (i.p * i.p') = 1 → aux_sym_6279 D'.L R v R' c (v.ν q)⁻¹ i.e i.e' i.ψ
  fl : aux_sym_1065 i.F ∧ (∀ z ∈ L, star z = z → z ∈ i.F) ∧ matrixComplexDef_135 (L ⊓ i.F) i.e ∧ matrixComplexDef_135 (L ⊓ i.F) ε ∧ matrixComplexDef_135 (L ⊓ i.F) i.ψ ∧
    (∀ (l : aux_sym_7730) (v : aux_sym_360 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧ ∀ σ, v.AuxNs399 σ → ∃ τ ∈ s, aux_sym_9214 i.F σ τ) ∧
    ∃ (_ : NumberField i.F) (_ : NumberField ↥(L ⊔ i.F)), (discr i.F).natAbs + (discr ↥(L ⊔ i.F)).natAbs ≤ q
  un : u ∈ L ∧ u * star u = 1 ∧ IsIntegral ℤ (q * u) ∧ ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1
def aux_sym_10523 : Prop := ∀ D D' : AuxStruct54, auxDef_194 D → ∃ c₀, ∀ c, c₀ ≤ c → ∀ f, ∃ n C : ℕ, ∀ P : Polynomial ℚ, ∃ (K : AuxStruct297) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → AuxNs104 D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' h_step_6848 δ' N, aux_sym_11009 D y U t B → AuxNs5436 D' U' y' →
      (∃ N ≤ B, D'.AuxNs313 (aux_sym_251 D' U') N) → AuxNs21 ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → AuxNs3239 ψ p E δ →
      AuxNs104 D y U t E x' h_step_6848 δ' → AuxNs3239 ψ p' E δ' → auxDef_5201 D K e h_step_6848 → IsLeast {N | complexDef_399 ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (AuxNs2662 ⟨y, x, x', U, 𝔱, h_step_6848, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
section
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q : ℕ}
structure aux_sym_5232 (s : AuxNs2662 i c q) where
  (h x E F hw : aux_sym_3583 D.n ℂ)
  B : Prop
  𝓛 : Finset aux_sym_7730
  a : aux_sym_7730 → ℕ
  v : ∀ l : aux_sym_7730, aux_sym_360 l
  r : aux_sym_7730 → ℝ
  aux_sym_5862 : aux_sym_4952 s.R (aux_sym_13 i.h_step_6848) c i.e s.μ h x E F hw B
  pl : ∀ l ∈ 𝓛, ¬ l.1 ∣ i.p * i.p' ∧ 0 < a l ∧ l.1 ^ a l ∣ i.N ∧ 0 < r l ∧ r l * l.1 ^ (2 * a l - 2) < 1 ∧
    r l ^ c ^ 3 * l.1 ^ a l ≤ 1 ∧ aux_sym_6738 D.L (v l).toVal (aux_sym_13 i.𝔱) c i.e i.ψ h hw (r l)
def aux_sym_5232.N {s : AuxNs2662 i c q} (τ : aux_sym_5232 s) : ℕ := ∏ l ∈ τ.𝓛, l.1 ^ τ.a l
structure AuxNs6178 {s : AuxNs2662 i c q} (τ : aux_sym_5232 s) (c₁ C C' q₁ : ℕ) where
  D₁ : AuxStruct54
  b : aux_sym_7990 D D₁ i.F s.ε q₁
  M : ℕ
  (δ w : aux_sym_5566 D₁.n)
  g : AuxStruct292 D₁ M δ w
  d : ∀ l ∈ τ.𝓛, aux_sym_5268 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (aux_sym_8265 l δ) (aux_sym_8265 l w) (g.t l)
  num : q ∣ q₁ ∧ D₁.n + c ≤ c₁ ∧ Module.finrank ℚ i.F ≤ c₁ ∧ M.Coprime (i.p * i.p') ∧ M ∣ q₁ ^ C' * τ.N ^ 2
  aux_sym_1254 : δ ≠ 1 ∧ b.aux_sym_10408 w s.w.1 ∧ ∀ a ∈ [δ, w], a ∈ Q D₁ ∧ aux_sym_10647 q₁ a.1 ∧ aux_sym_816 a.1 (aux_sym_816 (aux_sym_7081 ℚ b.ι) i.x) = aux_sym_816 (aux_sym_7081 ℚ b.ι) i.x
  on : ∀ l (m : l ∈ τ.𝓛), l ∈ g.T ∧ g.K' l = (d l m).K' ∧ g.P l = (d l m).P C ∧ g.e l = (d l m).e ∧
    g.I l * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * g.J l ∧ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 ∧
    b.aux_sym_6097 (τ.v l) s.L i.e τ.h τ.x (d l m).e₁ (d l m).e (d l m).h (d l m).h' (d l m).x
  off : ∀ l ∉ τ.𝓛, g.K' l = aux_sym_5953 D₁.L l ∧ g.P l = aux_sym_10459 D₁.L (aux_sym_10744 l) (l.1 ^ (3 * M.factorization l))⁻¹ ∧ g.e l = 0 ∧ g.I l = 1 ∧ g.J l = 1
end
def auxDef_2564 (P : ℕ → ∀ {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q : ℕ}, AuxNs2662 i c q → Prop) : Prop := ∀ D D' : AuxStruct54, ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (i : AuxStruct101 D D') q (s : AuxNs2662 i c q), P C s
def auxDef_773 : Prop := auxDef_2564 fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : aux_sym_5232 s, i.N ≤ (q * τ.N) ^ C
def auxDef_12483 : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : AuxStruct54) (i : AuxStruct101 D D') c q q₁ (s : AuxNs2662 i c q) (τ : aux_sym_5232 s) (b : aux_sym_7990 D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (aux_sym_9261 D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.aux_sym_10408 w s.w.1 → b.aux_sym_10408 δ δ₀ → AuxNs165 D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).AuxNs399 ρ → aux_sym_9214 i.F ρ (.refl ℂ) → aux_sym_9214 s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : aux_sym_5268 D₁.L l c₁ (τ.a l) β τ.B (aux_sym_8265 l δ) (aux_sym_8265 l w) t₀), d.t₀ = t₀ ∧ b.aux_sym_6097 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def aux_sym_8900 : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : AuxStruct54) (i : AuxStruct101 D D') c q q₁ (s : AuxNs2662 i c q) (τ : aux_sym_5232 s) (b : aux_sym_7990 D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).AuxNs399 ρ → aux_sym_9214 i.F ρ (.refl ℂ) → aux_sym_9214 s.L ρ (.refl ℂ)) →
  ∃ (δ w t : aux_sym_5566 D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.aux_sym_10408 w s.w.1 ∧ b.aux_sym_10408 δ δ₀ ∧ AuxNs165 D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ aux_sym_10647 (q₁ ^ C) a.1 ∧ aux_sym_816 a.1 (aux_sym_816 (aux_sym_7081 ℚ b.ι) i.x) = aux_sym_816 (aux_sym_7081 ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ aux_decl_411 {δ.1, w.1} ∧
    ∀ l : aux_sym_7730, (l.1 ∣ i.p * i.p' → aux_sym_5701 (aux_sym_10744 l) 1 (aux_sym_8265 l t)) ∧ (l ∉ τ.𝓛 → aux_sym_5701 (aux_sym_10744 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (aux_sym_8265 l t)) ∧ (l ∈ τ.𝓛 →
      aux_sym_5701 (aux_sym_10744 l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (aux_sym_8265 l t) ∧ ∀ β t₀ (d : aux_sym_5268 D₁.L l c₁ (τ.a l) β τ.B (aux_sym_8265 l δ) (aux_sym_8265 l w) t₀),
        b.aux_sym_6097 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → aux_sym_5701 (aux_sym_10744 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * aux_sym_8265 l t))
def finrankDef_49 : Prop := ∀ D D' : AuxStruct54, ∀ c f, ∃ c₁ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ (i : AuxStruct101 D D') q (s : AuxNs2662 i c q) (τ : aux_sym_5232 s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : aux_sym_5232 s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (AuxNs6178 τ' c₁ C C' q₁)
def auxDef_3007 (P : ℕ → ∀ {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s} {c₁ C C' q₁ : ℕ}, AuxNs6178 τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, ∃ C₀, ∀ C C', C₀ ≤ C → ∃ k, ∀ (D D' : AuxStruct54) (i : AuxStruct101 D D') q (s : AuxNs2662 i c q) (τ : aux_sym_5232 s) q₁ (κ : AuxNs6178 τ c₁ C C' q₁), P k κ
end aux_sym_6671.aux_sym_6929

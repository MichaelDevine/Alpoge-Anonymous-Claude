import Proofs.Galois.GaloisIntermediateFieldNumberField55
import Proofs.Galois.GaloisNumberFieldMvpoly14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Polynomial
open aux_sym_7836 (AuxNs5604 aux_sym_3395 Eqv aux_sym_3308)
open AuxNs2424 (aux_sym_7783)
open Top (aux_sym_6424)

abbrev aux_sym_5908 := ℂ ≃+* ℂ
def aux_sym_34 (k : aux_sym_6424) (σ : aux_sym_5908) : Prop := ∀ a ∈ k, σ a = a
def One {p : ℕ} (v : AuxNs5604 p) (k : aux_sym_6424) : Prop := aux_sym_7783 v ∧ ∀ a ∈ k, ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε
def auxDef_5489 {p : ℕ} (v : AuxNs5604 p) (e : ℕ) (τ : aux_sym_5908) : Prop := 0 < e ∧ ∀ a, IsAlgebraic ℚ a → v.ν a ≤ 1 → v.ν (τ a - a ^ p ^ e) < 1
def aux_sym_2031 {n : ℕ} (M : ℕ) (α β : aux_sym_5046 n ℚ) : Prop := ∃ (d : ℕ) (A : aux_sym_5046 n ℤ), d.Coprime M ∧ (d : ℚ) • (α - β) = (M : ℚ) • aux_sym_3395 A
abbrev aux_sym_638 {n : ℕ} (δ : aux_sym_5046 n ℚ) : Set ℂ := (minpoly ℚ δ).rootSet ℂ
def polyComplexAevalDef_2 (R : Set ℂ) (P : ℚ[X]) : Prop := ∀ a ∈ R, aeval a P ≠ 0 ∧ ∀ b ∈ R, a * b ∈ R → aeval (a * b) P = aeval a P * aeval b P

def auxDef_13856 : Prop := ∀ (k E : aux_sym_6424) (τ : aux_sym_5908) (r : ℕ), FiniteDimensional ℚ E → k ≤ E → aux_sym_34 k τ → 0 < r →
  ∃ (p : ℕ) (v : AuxNs5604 p), ¬ p ∣ r ∧ One v k ∧ ∀ a ∈ E, v.σ a = τ a
def auxDef_494 : Prop := E.aux_sym_8136 → AuxNs2424.auxDef_6416 → auxDef_13856
def auxDef_3881 : Prop := ∀ (f : ℚ[X]) (F : ℂ → ℂ), (∀ σ : aux_sym_5908, ∀ a ∈ f.rootSet ℂ, σ (F a) = F (σ a)) →
  ∃ P : ℚ[X], ∀ a ∈ f.rootSet ℂ, aeval a P = F a
def auxDef_13858 : Prop := ∀ (K : aux_sym_6424) [FiniteDimensional ℚ K] (θ : K) (m : ℕ), IsIntegral ℤ θ → 0 < m →
  (∀ q, q.Prime → q ≤ Module.finrank ℚ K → q ∣ m) → ∃ (a : K) (t : ℕ), IsIntegral ℤ ((a - θ) / m) ∧ 0 < t ∧
    ∏ φ : K →ₐ[ℚ] ℂ, φ a = t ∧ ∀ q, q.Prime → q ∣ t → ¬ q ∣ m → ∃ w : AuxNs5604 q, One w K ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def algHomCoprimeComplexDef : Prop := ∀ (k E : aux_sym_6424) (p e m : ℕ) (v : AuxNs5604 p) (τ : aux_sym_5908), FiniteDimensional ℚ E → k ≤ E → aux_sym_34 k τ → auxDef_5489 v e τ →
  0 < m → m.Coprime p → ∃ (K : aux_sym_6424) (_ : FiniteDimensional ℚ K) (a : K) (s : Finset ℕ) (j i : ℕ → ℕ), k ≤ K ∧
    IsIntegral ℤ ((a - 1) / m) ∧ ∏ φ : K →ₐ[ℚ] ℂ, φ a = (p ^ e * ∏ q ∈ s, q ^ j q : ℕ) ∧ aux_sym_34 E (τ ^ (1 + ∑ q ∈ s, i q * j q)) ∧
    ∀ q ∈ s, ¬ q ∣ m * p ∧ ∃ w : AuxNs5604 q, One w k ∧ (∀ b ∈ E, w.σ b = (τ ^ i q) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def auxDef_1107 : Prop := auxDef_13858 → algHomCoprimeComplexDef
def polyCoprimeComplexDef : Prop := ∀ (n N : ℕ) (δ₀ : aux_sym_5046 n ℚ) (wt : ℂ → ℤ) (k : aux_sym_6424) (u : aux_sym_5908 → ℕ → aux_sym_5046 n ℤ), 0 < N → (minpoly ℚ δ₀).Separable →
  FiniteDimensional ℚ k → (∀ b ∈ aux_sym_638 δ₀, b ∈ k ∧ ‖b‖ = 1 ∧ |wt b| ≤ 1 ∧ wt b⁻¹ = -wt b) →
  (∀ M, 0 < M → (∀ σ σ', aux_sym_34 k σ → aux_sym_34 k σ' → aux_sym_2711 M (u (σ * σ') M) (u σ M * u σ' M)) ∧
    (∀ σ M', aux_sym_34 k σ → M' ∣ M → aux_sym_2711 M' (u σ M') (u σ M)) ∧ ∃ E : aux_sym_6424, FiniteDimensional ℚ E ∧ ∀ σ, aux_sym_34 E σ → aux_sym_2711 M (u σ M) 1) →
  (∀ q (w : AuxNs5604 q), ¬ q ∣ N → One w k → ∃ P : ℚ[X], (∀ b ∈ aux_sym_638 δ₀, ‖aeval b P‖ = 1 ∧ w.ν (aeval b P) = w.ν q ^ wt b) ∧
    ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ₀ P) (aux_sym_3395 (u w.σ M))) →
  ∀ p e (v : AuxNs5604 p) τ, aux_sym_34 k τ → auxDef_5489 v e τ → ∃ P : ℚ[X], (∀ b ∈ aux_sym_638 δ₀, ‖aeval b P‖ = 1 ∧ IsIntegral ℤ (p ^ e * aeval b P)) ∧
    ∀ M, 0 < M → M.Coprime p → Eqv p M (aeval δ₀ P) (aux_sym_3395 (u τ M))
def auxDef_1276 : Prop := auxDef_3881 → algHomCoprimeComplexDef → polyCoprimeComplexDef
def auxDef_8201 : Prop := ∀ (L : aux_sym_6424) (a : ℂ) (e : ℕ), Complex.I ∈ L → a ∈ L → FiniteDimensional ℚ L → 0 < e →
  (∀ σ, aux_sym_34 L σ → ∃ b, b ^ e = a ∧ σ b = b) → ∃ b ∈ L, b ^ e = a
def polyDetPrimeDef_5 : Prop := ∀ n, ∃ c, 0 < c ∧ ∀ (δ : aux_sym_5046 n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : aux_sym_5046 n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ polyComplexAevalDef_2 (aux_sym_638 δ) P
def auxDef_560 : Prop := auxDef_13856 → auxDef_3881 → auxDef_8201 → polyDetPrimeDef_5
def auxDef_2864 : Prop := ∀ (n r : ℕ) [Fact r.Prime], ∃ c, 0 < c ∧ ∀ (ζ : aux_sym_5046 n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
def submonoidPrimeDef_3 : Prop := ∀ (k : aux_sym_6424) (c N : ℕ), FiniteDimensional ℚ k → 0 < c → 0 < N → ∃ c', 0 < c' ∧
  ∀ (l : ℕ) (G : Submonoid aux_sym_5908) (E : aux_sym_6424), l.Prime → FiniteDimensional ℚ E → (∀ σ, aux_sym_34 E σ → σ ∈ G) →
    (∀ ρ, aux_sym_34 k ρ → ∀ σ ∈ G, ρ * σ * ρ⁻¹ ∈ G) → (∀ p (v : AuxNs5604 p), ¬ p ∣ N * l → One v k → v.σ ^ (c * aux_sym_3308 c p) ∈ G) →
    ∀ σ, aux_sym_34 k σ → σ ^ c' ∈ G
def auxDef_12453 : Prop := auxDef_13856 → submonoidPrimeDef_3
def auxDef_786 : Prop := ∀ (n m : ℕ) (δ : aux_sym_5046 n ℚ) (F : Type) [Field F] [CharZero F] (Q : MvPolynomial (Fin n × Fin n) F), 0 < m →
  (minpoly ℚ δ).Separable → aux_sym_2031 3 δ 1 → (∀ j, MvPolynomial.eval (fun i => ((δ ^ (m * j)) i.1 i.2 : F)) Q = 0) →
    ∀ j, MvPolynomial.eval (fun i => ((δ ^ j) i.1 i.2 : F)) Q = 0
def polyPrimeComplexDef_3 : Prop := ∀ n c : ℕ, Set.Finite {R : Set (Fin n → ℤ) | ∃ (p : ℕ) (f : ℚ[X]) (a : Fin n → ℂ), p.Prime ∧ f.natDegree ≤ n ∧
  (∀ b ∈ f.rootSet ℂ, ‖b‖ = 1 ∧ IsIntegral ℤ (p ^ c * b)) ∧ (∀ i, a i ∈ f.rootSet ℂ) ∧ R = {m | IsOfFinOrder (∏ i, a i ^ m i)}}

end aux_sym_6671.AuxNs5964

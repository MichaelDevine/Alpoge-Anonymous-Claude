import Proofs.Galois.GaloisIntermediateFieldNumberField55

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2111
open Matrix Filter Topology
open aux_sym_7836 (AuxNs5604)

abbrev aux_sym_5908 := ℂ ≃+* ℂ
structure aux_sym_10408 (p : ℕ) [Fact p.Prime] where
  v : AuxNs5604 p
  K : Subfield ℂ
  W : Subring ℂ
  j : ℚ_[p] →+* ℂ
  hW : ∀ a, a ∈ W ↔ a ∈ K ∧ v.ν a ≤ 1
  hj : ∀ a, j a ∈ K ∧ v.ν (j a) = ‖a‖
  aux_sym_7045 : ∀ x : ℕ → ℂ, Tendsto (fun i => v.ν (x (i + 1) - x i)) atTop (𝓝 0) →
    ∃ a, Tendsto (fun i => v.ν (x i - a)) atTop (𝓝 0) ∧ ((∀ i, x i ∈ K) → a ∈ K)
  aux_sym_4978 : (∀ a ∈ K, v.ν a < 1 → v.ν a ≤ (p : ℝ)⁻¹) ∧ ∀ a, v.ν a ≤ 1 → ∃ b ∈ K, v.ν (a - b) < 1
  den : ∀ a (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ v.ν (a - b) < ε
  aux_sym_484 : ∀ a, v.σ a ∈ K ↔ a ∈ K
variable {p n : ℕ} [Fact p.Prime] (u : aux_sym_10408 p)
def aux_sym_10408.G (b : Finset ℂ) : Set aux_sym_5908 := {σ | (∀ a, u.v.ν (σ a) = u.v.ν a) ∧ (∀ a ∈ u.K, σ a = a) ∧ ∀ a ∈ b, σ a = a}
def aux_sym_10408.aux_sym_1701 (b : Finset ℂ) : Prop := ∀ a ∈ b, IsAlgebraic u.K a
def aux_sym_8586 (G : Set aux_sym_5908) (aux_sym_1701 : Finset ℂ → Prop) (ρ : aux_sym_5908 → aux_sym_5046 n ℤ_[p]) : Prop := ρ 1 = 1 ∧ (∀ σ ∈ G, ∀ τ ∈ G, ρ (σ * τ) = ρ σ * ρ τ) ∧
  ∀ ε : ℝ, 0 < ε → ∃ b, aux_sym_1701 b ∧ ∀ σ ∈ G, (∀ a ∈ b, σ a = a) → ∀ i i', ‖(ρ σ - 1) i i'‖ < ε
def aux_sym_10408.aux_sym_96 (b : Finset ℂ) (ρ : aux_sym_5908 → aux_sym_5046 n ℤ_[p]) : Prop := u.aux_sym_1701 b ∧ aux_sym_8586 (u.G b) u.aux_sym_1701 ρ
def aux_decl_331 (A : aux_sym_5046 n ℤ_[p]) : aux_sym_5046 n ℚ_[p] := A.map (↑)
abbrev aux_sym_7951 (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin n × Fin n) R
def ev {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (Q : aux_sym_7951 n ℚ_[p]) (A : aux_sym_5046 n R) : R := MvPolynomial.eval₂ j (fun i => A i.1 i.2) Q
def auxDef_7023 (j : ℚ_[p] →+* ℂ) (Q : aux_sym_7951 n ℚ_[p]) (Θ : aux_sym_5046 n ℂ) : Prop := ∀ N, Polynomial.X ^ N ∣ ev (Polynomial.C.comp j) Q
  (∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C))
def complexDef_562 (σ : aux_sym_5908) (z : ℤ_[p]ˣ) : Prop := ∀ (i : ℕ) (ζ : ℂ), ζ ^ p ^ i = 1 → σ ζ = ζ ^ z.1.appr i
def auxDef_12272 (O : Subring ℂ) (s : O →+* ℂ) (G G' : Set aux_sym_5908) (ρ ρ' : aux_sym_5908 → aux_sym_5046 n ℤ_[p]) : Prop := ∀ σ ∈ G, ∀ σ' ∈ G',
  (∀ a a' : O, σ a = a' → σ' (s a) = s a') → ρ' σ' = ρ σ
structure AuxNs4853 (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) : Prop where
  inj : Function.Injective e
  alg : ∀ a : ℂ, IsAlgebraic e.range a
  int : ∀ a, a ∈ O ↔ IsIntegral e.range a
def aux_sym_6963 {A : Type} [CommRing A] (e : A →+* ℂ) : Set aux_sym_5908 := {σ | ∀ f, σ (e f) = e f}
def AuxNs789 (e : PowerSeries u.W →+* ℂ) (u' : aux_sym_10408 p) (s : ℂ →+* ℂ) : Prop :=
  ∀ f, s (e f) ∈ u'.W ∧ (u'.v.ν (s (e f)) < 1 ↔ (p : PowerSeries u.W) ∣ f)
structure AuxNs3605 (S : aux_sym_10408 p → (aux_sym_5908 → aux_sym_5046 n ℤ_[p]) → aux_sym_5046 n ℂ) : Prop where
  aux_sym_4255 : ∀ (u : aux_sym_10408 p) b ρ ρ' (h : aux_sym_5046 n ℚ_[p]), u.aux_sym_96 b ρ → u.aux_sym_96 b ρ' → (∀ σ ∈ u.G b, h * aux_decl_331 (ρ σ) = aux_decl_331 (ρ' σ) * h) →
    h.map u.j * S u ρ = S u ρ' * h.map u.j
  nat : ∀ (u u' : aux_sym_10408 p) (s : ℂ →+* ℂ) b b' ρ ρ', (∀ a, u'.v.ν (s a) = u.v.ν a) → (∀ a ∈ u.K, s a ∈ u'.K) → u.aux_sym_96 b ρ →
    u'.aux_sym_96 b' ρ' → auxDef_12272 ⊤ (s.comp (Subring.subtype ⊤)) (u.G b) (u'.G b') ρ ρ' → S u' ρ' = (S u ρ).map s
  aux_sym_1859 : ∀ (u : aux_sym_10408 p) b ρ, u.aux_sym_96 b ρ → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ ρ', u.aux_sym_96 b ρ' →
    (∀ σ ∈ u.G b, ∀ i i', ‖(ρ' σ - ρ σ) i i'‖ < η) → ∀ i i', u.v.ν ((S u ρ' - S u ρ) i i') < ε
  loc : ∀ (u : aux_sym_10408 p) b ρ Q, u.aux_sym_96 b ρ → (∀ σ ∈ u.G b, ev (RingHom.id _) Q (aux_decl_331 (ρ σ)) = 0) → auxDef_7023 u.j Q (S u ρ)
  cyc : ∀ (u : aux_sym_10408 p) b ρ (w : Fin n → ℤ), u.aux_sym_96 b ρ → (∀ σ ∈ u.G b, ∀ z : ℤ_[p]ˣ, complexDef_562 σ z → ρ σ = diagonal fun i => (z ^ w i).1) →
    S u ρ = diagonal fun i => (w i : ℂ)
  aux_sym_8474 : ∀ (u : aux_sym_10408 p) (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (s₀ : O →+* ℂ) ρ ρ₀ (Q : aux_sym_7951 n ℚ_[p]), AuxNs4853 u e O → aux_sym_8586 (aux_sym_6963 e) (fun _ => True) ρ →
    (∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) → (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ aux_sym_6963 e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1) →
    (∀ f (a : O), a.1 = e f → s₀ a = (PowerSeries.constantCoeff f : u.W).1) → u.aux_sym_96 ∅ ρ₀ → auxDef_12272 O s₀ (aux_sym_6963 e) (u.G ∅) ρ ρ₀ →
    (∀ (u' : aux_sym_10408 p) (s : ℂ →+* ℂ) ρ', AuxNs789 u e u' s → u'.aux_sym_96 ∅ ρ' → auxDef_12272 ⊤ (s.comp (Subring.subtype ⊤)) (aux_sym_6963 e) (u'.G ∅) ρ ρ' → ev u'.j Q (S u' ρ') = 0) →
    ev u.j Q (S u ρ₀) = 0
def primeDef_57 : Prop := ∀ (p n : ℕ) [Fact p.Prime], 2 < p → ∃ S, AuxNs3605 (p := p) (n := n) S
def primeComplexDef_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : aux_sym_10408 p) (a : ℂ), 2 < p → ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧
  (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)

def AuxNs262 (D : AuxStruct54) (Q : MvPolynomial (Fin D.n) ℚ) : Prop := ∀ x : aux_sym_3583 D.n ℚ,
  ∑ i, MvPolynomial.pderiv i Q * ((ad D.L ℚ x).map MvPolynomial.C *ᵥ MvPolynomial.X) i = 0
def aux_sym_7954 {D : AuxStruct54} (C : D.AuxNs171) (σ : aux_sym_5908) (y y' : aux_sym_3583 D.n ℝ) (a : aux_sym_5046 D.n ℤ_[p]) : Prop := ∃ w, C.AuxNs1714 σ y y' w ∧
  ∀ j i i', (p : ℤ_[p]) ^ j ∣ a i i' - (w (p ^ j) i i' : ℤ_[p])
def mvpolyAevalDef_98 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∀ y k, (S.C D).AuxStruct101 k y → ∀ r : ℕ, 0 < r → ∃ (p : ℕ) (_ : Fact p.Prime) (j : ℚ_[p] →+* ℂ)
  (θ : aux_sym_3583 D.n ℂ) (ε : ℤˣ), ¬ p ∣ r ∧ (∀ Q, AuxNs262 D Q → MvPolynomial.aeval θ Q = MvPolynomial.aeval (ε • Complex.I • aux_sym_135 D.y₀) Q) ∧
    ∀ (k' : Top.aux_sym_6424) (Q : aux_sym_7951 D.n ℚ_[p]), FiniteDimensional ℚ k' →
      (∀ σ a, (∀ z ∈ k', σ z = z) → aux_sym_7954 (S.C D) σ y y a → ev (RingHom.id _) Q (aux_decl_331 a) = 0) → auxDef_7023 j Q (ad D.L ℂ θ)

end aux_sym_6671.AuxNs2111

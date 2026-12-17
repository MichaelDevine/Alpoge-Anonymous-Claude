module
public import Proofs.WittVector.WittMvpolyPoly35
public import Proofs.WittVector.WittMvpolySubmodule61

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 pull AuxNs210)

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}

def wittMvpolyAevalDef_2 (f : MvPolynomial ι ℤ) : WittVector p (AuxNs536 K 2 ι) := aeval (aux_sym_3790 p (fun _ : ι => 2) K) f

def aux_sym_9980 (f : MvPolynomial ι ℤ) : AuxNs536 K 2 ι := (wittMvpolyAevalDef_2 p K f).coeff 0 ^ p

def mvpolySubmoduleCoeffDef_2 (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (AuxNs536 K 2 ι) :=
  Submodule.span K {a | ∃ i, ∃ j < 2, a = (wittMvpolyAevalDef_2 p K (ρ i)).coeff j} * submoduleDef_45 p _ K 1 b

def submoduleDef_32 (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (AuxNs536 K 2 ι) :=
  aux_sym_8787 p K 2 b (fun i => wittMvpolyAevalDef_2 p K (ρ i)) * submoduleDef_45 p _ K 1 b

structure linear_map_aux (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (t : ℕ)
    (𝒯 : AuxNs536 K 2 ι →ₗ[K] AuxNs536 K 2 ι) : Prop where
  degree : ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ submoduleDef_45 p _ K τ γ,
    𝒯 A ∈ submoduleDef_45 p _ K τ (γ + t * t₀)
  fld_2409 : ∀ h A, 𝒯 (aux_sym_9980 p K h * A) = aux_sym_9980 p K h * 𝒯 A
  value : ∀ x : aux_sym_3628 p ι K, wittMvpolyPrimeDef_5 (Set.range ρ) Δ x → ∀ A,
    ev K _ x (𝒯 A) = (aeval x Δ).coeff 0 ^ (2 * p) * ev K _ x A
  null : ∀ b, ∀ A ∈ mvpolySubmoduleCoeffDef_2 p K ρ b, 𝒯 A ∈ submoduleDef_32 p K ρ (b + t)
end Defs

def AuxNs6321 {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (c : ℕ) : Prop :=
  ∀ N : ℕ, ∃ η : ι → MvPolynomial (ι ⊕ Option κ) ℤ,
    (∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
      ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))) ∧
    ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
      Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
        Ideal.span {X (.inr none) * rename .inl Δ - 1}

def mvpolyPrimeCoeffDef_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p] (f : MvPolynomial ι ℤ),
  (∀ (c : ℕ) (τ : ι → ℝ) (t : ℝ), f.totalDegree ≤ c → 0 ≤ t → (∀ l, τ l ≤ t) →
    (wittMvpolyAevalDef_2 p K f).coeff 0 ∈ submoduleDef_45 p _ K τ (c * t / p) ∧ (wittMvpolyAevalDef_2 p K f).coeff 1 ∈ submoduleDef_45 p _ K τ (c * t)) ∧
  aux_sym_9980 p K f = aux_sym_2528 p _ K (map (Int.castRingHom K) f) ∧
  ∀ (S : Type) [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S), ∀ j < 2,
    ev K _ x ((wittMvpolyAevalDef_2 p K f).coeff j) = (aeval x f).coeff j

def mvpolyPolyIdealDef_23 : Prop := ∀ (K β : Type) [Field K] [IsAlgClosed K] [Fintype β] (ν : β → Polynomial K)
  (h : MvPolynomial β K), (∀ b, ν b ≠ 0) →
  (∀ x : β → K, (∀ b, (ν b).eval (x b) = 0 ∧ (Polynomial.derivative (ν b)).eval (x b) ≠ 0) → eval x h = 0) →
    (∏ b, Polynomial.aeval (X b) (Polynomial.derivative (ν b))) ^ 2 * h ∈
      Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K))

def mvpolyPolyIdealDef_5 : Prop := ∀ (K β : Type) [Field K] [Fintype β] (ν : β → Polynomial K) (r : MvPolynomial β K),
  r ∈ Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K)) →
    (∀ b, r.degreeOf b < (ν b).natDegree) → r = 0

def mvpolyPrimeCoeffDef_23 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
  (Δ : MvPolynomial ι ℤ) (c : ℕ), AuxNs6321 ρ Δ c → (∀ i, (ρ i).totalDegree ≤ c) → Δ.totalDegree ≤ c →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], p ≠ 2 → (wittMvpolyAevalDef_2 p K Δ).coeff 0 ≠ 0 →
    ∃ 𝒯, linear_map_aux p K ρ Δ (9 * c + 2) 𝒯

variable (G : ℕ → ℕ)

def auxDef_2855 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AuxNs385 ι) (g : ℕ), 𝒟.AuxNs302 g →
  AuxNs6321 𝒟.rel 𝒟.aux_sym_211 (G g) ∧ (∀ l, aux_sym_388 (G g) (𝒟.rel l)) ∧ aux_sym_388 (G g) 𝒟.aux_sym_211 ∧ aux_sym_388 (G g) 𝒟.lead

def AuxNs113 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AuxNs385 ι) (g : ℕ), 𝒟.AuxNs302 g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 g,
    ∃ A' ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 (G g), (∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0) ∧
      aux_sym_9980 p K 𝒟.aux_sym_211 ^ g * A - A' ∈ mvpolySubmoduleCoeffDef_2 p K 𝒟.rel (G g)

def AuxNs1244 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AuxNs385 ι) (g : ℕ), 𝒟.AuxNs302 g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 g,
    ∃ r : AuxNs536 K 2 ι, (∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree) ∧
      aux_sym_9980 p K 𝒟.lead ^ g * A - r ∈
        Submodule.span K (Set.range fun l => (wittMvpolyAevalDef_2 p K (𝒟.rel l)).coeff 0) * submoduleDef_45 p _ K 1 (G g)

def AuxNs40 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AuxNs385 ι) (g : ℕ), 𝒟.AuxNs302 g →
  ∃ e ≤ G g, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    ∀ A ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 g, (∀ x : aux_sym_3628 p ι K, wittMvpolyPrimeDef_5 (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A = 0) →
      aux_sym_9980 p K 𝒟.E ^ e * A ∈ mvpolySubmoduleCoeffDef_2 p K 𝒟.rel (G g)

def AuxNs6495 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AuxNs385 ι) (g : ℕ), 𝒟.AuxNs302 g →
  ∃ t ≤ G g, ∀ a : ℕ, ∃ e k : ℕ, e + k ≤ G (g + a) ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], p ≠ 2 →
    ∀ (u : ι) (τ : ι → ℝ) (t₀ γ : ℝ) (P R : AuxNs536 K 2 ι) (x₀ : aux_sym_3628 p ι K), (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      P ∈ submoduleDef_45 p _ K τ γ → P ∈ submoduleDef_45 p _ K 1 g → R ∈ submoduleDef_45 p _ K 1 g →
      (∀ x : aux_sym_3628 p ι K, wittMvpolyPrimeDef_5 (Set.range 𝒟.rel) 𝒟.E x → ev K _ x P = (x u).coeff 0 ^ p * ev K _ x R) →
      wittMvpolyPrimeDef_5 (Set.range 𝒟.rel) 𝒟.E x₀ → ev K _ x₀ P ≠ 0 →
      ∃ Y B : AuxNs536 K 2 ι, Y ∈ submoduleDef_45 p _ K τ (a * γ + t * t₀) ∧ Y ∈ submoduleDef_45 p _ K 1 k ∧ B ∈ submoduleDef_45 p _ K 1 k ∧
        aux_sym_9980 p K 𝒟.E ^ e * (Y - aux_sym_9980 p K (X u) ^ a * B) ∈ submoduleDef_32 p K 𝒟.rel k ∧ ev K _ x₀ Y ≠ 0

def mvpolyDef_226 {ι κ : Type} (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) :
    κ ⊕ Fin 2 → MvPolynomial (ι ⊕ Fin 3) ℤ := Sum.elim (fun i => rename .inl (ρ i))
  ![X (.inr 1) - X (.inr 0) * rename .inl E, X (.inr 2) - X (.inl u) ^ a * X (.inr 1) ^ e]

def mvpolyPrimeAevalDef_19 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ)
  (u : ι) (d a e k g : ℕ), d + a + e + k ≤ g → E.totalDegree ≤ g → ∀ k' ≥ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (τ : ι ⊕ Fin 3 → ℝ) (γ' : ℝ) (γ : ℕ → ℝ)
    (Y B : Fin d → AuxNs536 K 2 ι), (∀ i, Y i ∈ submoduleDef_45 p _ K (τ ∘ .inl) γ' ∧ Y i ∈ submoduleDef_45 p _ K 1 k ∧ B i ∈ submoduleDef_45 p _ K 1 k ∧
      aux_sym_9980 p K E ^ e * (Y i - aux_sym_9980 p K (X u) ^ a * B i) ∈ submoduleDef_32 p K ρ k) →
    d * (γ' + e * τ (.inr 1)) ≤ γ 0 →
    ∏ i, aux_sym_2528 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      null (ι := (ι ⊕ Fin 3) × Fin d) (κ := (κ ⊕ Fin 2) × Fin d) (φ := Unit) p K 2 k'
        (fun q => aeval (fun l => aux_sym_3790 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, q.2)) (mvpolyDef_226 ρ E u a e q.1))
        (fun q => τ q.1) γ (fun _ _ => (∏ i, aux_sym_2528 p _ K (X (.inr 2, i))) ^ 1) 1

def auxDef_10828 : Prop := ∀ G G', Lift G G' → auxDef_2855 G'
def auxDef_1873 : Prop := mvpolyPrimeCoeffDef_20 → mvpolyPrimeCoeffDef_23
def auxDef_3475 : Prop := mvpolyPrimeCoeffDef_20 → ∀ G G', Lift G G' → auxDef_2855 G → AuxNs113 G'
def AuxNs5564 : Prop := mvpolyPrimeCoeffDef_20 → mvpolyPolyCoeffDef_26 → ∀ G G', Lift G G' → auxDef_2855 G → AuxNs1244 G'
def auxDef_13876 : Prop := mvpolyPrimeCoeffDef_20 → wittPolyPrimeDef_17 → mvpolyPolyIdealDef_23 → mvpolyPolyIdealDef_5 → ∀ G G', Lift G G' →
  auxDef_2855 G → AuxNs113 G → AuxNs1244 G → AuxNs40 G'
def AuxNs5804 : Prop := mvpolyPrimeCoeffDef_20 → mvpolyPrimeCoeffDef_23 → ∀ G G', Lift G G' → auxDef_2855 G → AuxNs40 G → AuxNs6495 G'
def auxDef_465 : Prop := AuxNs210 → mvpolyPrimeCoeffDef_20 → ∀ G G', Lift G G' → mvpolyPrimeAevalDef_19 G'

end aux_sym_5167.aux_sym_3096.aux_sym_7037

module
public import Proofs.WittVector.WittNumberFieldPlace8
public import Proofs.WittVector.WittMvpolyFinrankLt2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_280
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def submoduleDef_114 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) : Submodule K S :=
  (submoduleDef_45 p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def AuxNs1362 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ) (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ submoduleDef_114 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end

def wittPrimeDef_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (submoduleDef_114 p K n x) ∧ (1 : S) ∈ submoduleDef_114 p K n x 0 ∧
    (∀ a b y z, y ∈ submoduleDef_114 p K n x a → z ∈ submoduleDef_114 p K n x b → y * z ∈ submoduleDef_114 p K n x (a + b)) ∧
    (∀ l, AuxNs1362 p K n x 1 (x l)) ∧ (∀ m : ℤ, AuxNs1362 p K n x 0 m) ∧
    (∀ (c : ℕ) a b, AuxNs1362 p K n x c a → AuxNs1362 p K n x c b → AuxNs1362 p K n x c (a + b) ∧ AuxNs1362 p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, AuxNs1362 p K n x c a → AuxNs1362 p K n x c' b → AuxNs1362 p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, AuxNs1362 p K n x c (y l)) →
      submoduleDef_114 p K n y k ≤ submoduleDef_114 p K n x (c * k)

def wittPolyPrimeDef_9 : Prop := ∀ G c n : ℕ, ∃ c' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, AuxNs1362 p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    AuxNs1362 p K n x c (WittVector.teichmuller p (θ.coeff 0)) → AuxNs1362 p K n x c (WittVector.teichmuller p u) →
    AuxNs1362 p K n x c' θ

def wittPrimeOptionDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    AuxNs1362 p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ submoduleDef_114 p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ submoduleDef_114 p K n x ((c + 1) * k : ℕ)

def wittPrimeCoeffDef_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ submoduleDef_114 p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ submoduleDef_114 p K n x k

def aux_sym_257 {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def AuxNs180 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : AuxStruct4 K fun _ : ζ => n) (y : Ω),
    (∀ i, (aux_sym_257 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ submoduleDef_45 p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, aux_sym_257 ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ submoduleDef_114 p K n x k'

def AuxNs1301 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, aux_sym_257 ε i ^ E

def AuxNs174 : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j = (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1), (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)

def AuxNs1542 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i => (Θ i).coeff 0

def AuxNs6245 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) (f : φ) (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (aux_sym_1256.aux_sym_7932 p) Ω] (x : aux_sym_3628 p (σ ⊕ ν) Ω) (β : WittVector p Ω)
      (Z : aux_sym_3628 p ζ Ω), let c' := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) Ω) (c g)
      Function.Injective (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : σ ⊕ ν => n) x) → (aux_sym_636 c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, aux_sym_636 c' x 𝒜.D * Z i = mvpolyPolyEvalDef_14 c' x 0 (𝒜.z f i)) → aux_sym_636 c' x 𝒜.D * β = mvpolyPolyEvalDef_14 c' x 0 (𝒜.β f) →
      ∃ y ∈ submoduleDef_114 p (aux_sym_1256.aux_sym_7932 p) n Z k,
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k, 𝒜.AuxNs781 p n c f Q₀ R

abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure AuxNs311 {γ σ ν ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : aux_sym_280 γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (aux_sym_636 c x ℬ.D) →
    let χ := aux_sym_636 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f, IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, aux_sym_636 c x ℬ.D * β = mvpolyPolyEvalDef_14 c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, aux_sym_636 c x ℬ.D * Z w = mvpolyPolyEvalDef_14 c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) * (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) = (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := aux_sym_636 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      aux_sym_636 c x ℬ.D ≠ 0

def AuxNs122 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), ∃ ℬ, AuxNs311 𝒜 M τ ℬ

def mvpolyCoeffAevalDef_4 {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop := ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, aux_sym_257 ε i ^ E

def AuxNs637 {γ σ ν ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) (f : φ) (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)
    (aux_sym_636 c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ submoduleDef_45 p (fun _ : ζ => n) (aux_sym_1256.aux_sym_7932 p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : aux_sym_3628 p ζ S), mvpolyPolyEvalDef_14 c' x Θ 𝒜.W = 0 →
        (∀ i, aux_sym_636 c' x 𝒜.D * Z i = mvpolyPolyEvalDef_14 c' x Θ (𝒜.z f i)) → aux_sym_636 c' x 𝒜.D * β = mvpolyPolyEvalDef_14 c' x Θ (𝒜.β f) →
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ Z R

def wittMvpolyPolyDef_3 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.AuxNs454 I → mvpolyCoeffAevalDef_4 E τ → AuxNs311 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) f Q₀, AuxNs1139 I c → AuxNs637 𝒜 p n k c f Q₀ →
      ∃ R' ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k', ℬ.AuxNs781 p n c f Q₀ R'

def mvpolyIdealDef_24 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (M E : ℕ)
  τ ℬ (d e : ℕ) (δ C : ℝ), 0 < E → 𝒜.AuxNs454 I → mvpolyCoeffAevalDef_4 E τ → AuxNs311 𝒜 M τ ℬ →
    ℬ.numberFieldPlaceMvpolyDef_9 I d e δ C → 𝒜.numberFieldPlaceMvpolyDef_9 I d e δ C

def auxDef_4114 : Prop := wittPrimeDef_11 → wittPolyPrimeDef_9 → wittPrimeOptionDef_5 → wittPrimeCoeffDef_27 → AuxNs180
def auxDef_13844 : Prop := wittPrimeDef_11 → AuxNs180 → AuxNs174 → AuxNs1542 → AuxNs6245 → wittMvpolyPolyDef_3

theorem of_sum_lem_50 (sum : AuxNs1301) (base : AuxNs122) (form : wittMvpolyPolyDef_3) (lift : mvpolyIdealDef_24) : auxDef_10510 := by
  intro h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d _ hn aux_sym_4369 aux_sym_4531 δ hδ C
  obtain ⟨M, hM⟩ : ∃ M, ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M := by
    obtain ⟨M₁, h₁⟩ := (Set.finite_range fun f => (𝒜.β f).natDegree).bddAbove
    obtain ⟨M₂, h₂⟩ := (Set.finite_range fun q : φ × ζ => (𝒜.z q.1 q.2).natDegree).bddAbove
    exact ⟨max M₁ M₂, fun f => ⟨le_max_of_le_left (h₁ ⟨f, rfl⟩), fun i => le_max_of_le_right (h₂ ⟨(f, i), rfl⟩)⟩⟩
  obtain ⟨E, k', hE, hk, form⟩ := form 𝒜.W.natDegree M n k hn
  obtain ⟨τ, hτ⟩ := sum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬ⟩ := base γ σ ν ζ φ 𝒜 M τ
  have et' : ℬ.AuxNs454 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, mvpolyPolyEvalDef_14]
  have h_step_28288 : ℬ.AuxNs664 I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, g, h₀, he, hg, hR⟩ := aux_sym_4531 p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM aux_sym_4369 hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', g, h₀, he, hg, fun i =>
      ⟨aux_sym_6919.2 fun a ha => (aux_sym_6919.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  exact lift γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C hE aux_sym_4369 hτ hℬ
    (h γ σ (Option ν) _ φ ℬ I n k' e d (by simp [hℬ.trivial]) hn et' h_step_28288 δ hδ C)

end aux_sym_5167.V.aux_sym_280

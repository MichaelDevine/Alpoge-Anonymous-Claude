module
public import Proofs.General.AuxLemmas635
public import Proofs.WittVector.WittNumberFieldPlace

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_5167.V.aux_sym_280
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

section Rational
open MvPolynomial

def aux_sym_530 {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (β : WittVector p S)
    (R : AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n) (z : aux_sym_3628 p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (aux_sym_7932 p) _ z R

def wittMvpolyAlgHomDef_3 {γ σ ν ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e : ℕ)
    (c : γ → WittVector p (aux_sym_7932 p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → AuxStruct4 (aux_sym_7932 p) fun _ : σ => n) (R : Fin m → φ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n)
    (h : MvPolynomial σ (aux_sym_7932 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ submoduleDef_45 p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDef_45 p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S) (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → aux_sym_3628 p ζ S), let c' := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)
      (aux_sym_636 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyEvalDef_14 c' x Θ 𝒜.W = 0 →
      (∀ f i, aux_sym_636 c' x 𝒜.D * Z f i = mvpolyPolyEvalDef_14 c' x Θ (𝒜.z f i)) →
      (∀ f, aux_sym_636 c' x 𝒜.D * β f = mvpolyPolyEvalDef_14 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = aux_sym_530 (β f) (R i f) (Z f)) ∧
        ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (aux_sym_2528 p (fun _ : σ => n) _ h) =
          ∑ i, ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (A i) * q i

def mvpolyPolyIdealDef_18 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ + d ≤ a →
    𝒜.AuxNs454 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, AuxNs1139 I c → wittMvpolyAlgHomDef_3 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → AuxNs3237 g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ numberFieldPlaceMvpolyDef_31 𝒜 I d e δ C r ρ

def cardDef_79 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → wittNumberFieldMvpolyDef_16 d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)

def numberFieldMvpolyRingHomDef_5 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    aux_sym_7133 F ≤ ρ * J → (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, aux_sym_2211 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_17 (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → aux_sym_17 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, aux_sym_2528 p _ _ (X (u j, i))) ^ g j) s,
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def numberFieldMvpolyRingHomDef_2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → aux_sym_388 g den →
  (∀ l, aux_sym_388 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    AuxNs6790 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ b * aux_sym_17 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p),
      aux_sym_5221 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      AuxNs2862 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def numberFieldMvpolyRingHomDef_21 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → aux_sym_388 g den →
  (∀ l, aux_sym_388 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    AuxNs6790 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ aux_sym_17 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p),
      AuxNs409 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def wittPolyPrimeDef_16 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [Nonempty φ]
  (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → AuxNs5676 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → AuxNs3237 g 𝒜 → aux_sym_388 g den → aux_sym_388 g cof →
  (∀ l, aux_sym_388 g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)), (∀ g, c' (some g) = c' none * c g) → wittMvpolyAlgHomDef_3 𝒜 p n k e c →
    ∀ (τ : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (aux_sym_311.aux_decl_360 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, AuxNs409 p _ n (specialize c' den) (fun l => specialize c' (num l)) aux_sym_311.aux_sym_167 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def mvpolyPrimeSumDef_5 : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : AuxNs536 K n (Fin s)), Q ≠ 0 → Q ∈ submoduleDef_45 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → aux_sym_87 fun _ : Fin s => n) (A : Fin m → AuxNs536 K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ aux_sym_2528 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, aux_sym_377 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ submoduleDef_45 p _ K 1 e

end Rational

section Covers
open Polynomial

def wittPolyPrimeDef_10 : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, AuxNs1362 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → AuxNs1362 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    AuxNs1362 p K n x c (WittVector.teichmuller p u) → AuxNs1362 p K n x c' θ

def wittPrimeCoeffDef_29 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : AuxStruct4 K fun _ : ζ => n),
    (∀ i, (aux_sym_257 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ submoduleDef_45 p _ K 1 k →
    ∑ i, (aux_sym_257 ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈ submoduleDef_114 p K n x k'

def wittMvpolyPolyDef_2 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
    𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.AuxNs454 I → mvpolyCoeffAevalDef_4 E τ →
    AuxNs311 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_7932 p)) (e : ℕ), AuxNs1139 I c →
      wittMvpolyAlgHomDef_3 𝒜 p n k e c → wittMvpolyAlgHomDef_3 ℬ p n k' e c
end Covers

def AuxNs3273 (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', AuxNs57 a G G' → P G'

structure AuxNs4522 : Prop where
  height : AuxNs3273 numberFieldSumDef_3
  aux_sym_2069 : AuxNs3273 numberFieldMvpolyCoeffDef_5
  residue : AuxNs3273 numberFieldFinrankDef_111
  short : AuxNs3273 numberFieldMatrixDetDef_7
  algebra : AuxNs3273 mvpolyMatrixDetDef_20
  aux_sym_4487 : AuxNs3273 wittMvpolyPrimeDef_23
  merge : AuxNs3273 numberFieldPlaceFinrankDef_58
  aux_sym_2690 : AuxNs3273 polyCardDef_2
  weights : AuxNs3273 mvpolyDef_20
  base : AuxNs3273 mvpolyPolyCardDef_8
  aux_sym_5997 : AuxNs3273 wittMvpolyIdealDef_2
  input : AuxNs3273 wittPolyPrimeDef_16

def auxDef_6718 : Prop := ∀ a G G', AuxNs57 a G G' → cardDef_79 G → numberFieldMvpolyRingHomDef_5 G'
def auxDef_7955 : Prop := ∀ a G G', AuxNs57 a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) → numberFieldMvpolyRingHomDef_5 G →
  mvpolyMatrixDetDef_20 G → numberFieldMatrixDetDef_7 G → numberFieldMvpolyCoeffDef_5 G → numberFieldMvpolyRingHomDef_2 a G'
def AuxNs3315 : Prop := ∀ a G G', AuxNs57 a G G' → wittMvpolyPrimeDef_23 G → numberFieldMvpolyCoeffDef_5 G → numberFieldMvpolyRingHomDef_2 a G →
  numberFieldMvpolyRingHomDef_21 a G'
def auxDef_1733 : Prop := ∀ a G G', AuxNs57 a G G' → numberFieldMvpolyRingHomDef_21 a G → numberFieldPlaceFinrankDef_58 G → polyCardDef_2 G →
  wittPolyPrimeDef_16 G → numberFieldMvpolyCoeffDef_5 G → numberFieldSumDef_3 G → mvpolyPolyIdealDef_18 a G' (· = 1)
def auxDef_4267 : Prop := ∀ a G G', AuxNs57 a G G' → wittPolyPrimeDef_10 a G'
def auxDef_12803 : Prop := ∀ a G G', AuxNs57 a G G' → wittPolyPrimeDef_10 a G → wittPrimeCoeffDef_29 a G'
def auxDef_8818 : Prop := ∀ a G G', AuxNs57 a G G' → wittPrimeCoeffDef_29 a G → wittMvpolyPolyDef_2 a G'
def auxDef_6908 : Prop := mvpolyIdealDef_8 → ∀ a G G', AuxNs57 a G G' → mvpolyDef_20 G → mvpolyPolyCardDef_8 G →
  wittMvpolyPolyDef_2 a G → mvpolyPolyIdealDef_18 a G (· = 1) → mvpolyPolyIdealDef_18 a G' fun _ => True
def auxDef_4221 : Prop := ∀ a i b Q, (aux_sym_6031 a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (aux_sym_6031 a)^[i + 1] b

end aux_sym_5167.V.AuxNs391

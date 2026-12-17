import Proofs.MvPolynomial.MvpolyPolyMatrix144
import Proofs.Prime.PrimeEnnrealNnreal3
import Proofs.WittVector.WittMvpolySubmodule86
import Proofs.WittVector.WittMvpolySubmoduleDefs3

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V.aux_sym_7037
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def aux_sym_8158 (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def AuxNs4698 {ι S : Type} [CommRing S] (w : ℕ) (P : AuxStruct4 S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => aux_sym_8158 p m v.1.2) a

def aux_decl_365 {ι S : Type} [CommRing S] (w : ℕ) (P : AuxStruct4 S fun _ : ι => m + 1) : AuxStruct4 S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => aux_sym_8158 p m v.1.2) w P

def aux_sym_378 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (AuxStruct4 S fun _ : ι => m + 1) →ₐ[S] AuxStruct4 S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S) (Q :
    aux_sym_8528.auxDef_4972 K (m + 1) ι) :
    AuxStruct4 S fun _ : ι => m + 1 := ev K _ (aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) x + aux_sym_3790 p _ S) Q

def AuxNs403 {ι κ S : Type} [Fintype κ] [CommRing S] (x : aux_sym_3628 p ι S) (J : ι → κ → S)
    (x' : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1)) : Prop :=
        ∀ v : aux_sym_384 fun _ : ι => m + 1, AuxNs4698 p m (aux_sym_8158 p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - aux_sym_378 p m J (X v))

def auxDef_8789 (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', AuxNs403 p m x J x' ∧ ∀ f : aux_sym_8528.auxDef_4972 K (m + 1) ι, ev K _ x f = 0
        →
        AuxNs4698 p m t (ev K _ x' f)

def aux_sym_343 {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def mvpolyDef_336 (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : aux_sym_8528.auxDef_4972 K (m + 1) (σ
        ⊕ ν)) : Prop :=
  ∃ E : ℕ, (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p
      (fun _ : σ ⊕ ν => m + 1) K) (aux_sym_343 ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i =>
        aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ submoduleDef_52 p (fun _ : ν => m + 1) K 1 θ})

def wittCoeffOptionDef_2 (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : aux_sym_8528.auxDef_4972 K (m + 1) ι)
    (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ submoduleDef_45 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : aux_sym_3628 p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, aux_sym_8528.wittCoeffDef_15 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def AuxNs75 {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def wittMvpolySumDef (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : aux_sym_8528.auxDef_4972 K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, aux_sym_8248 p a l ≤ (D + 1) * p ^ m) ∧ mvpolyDef_336 p m K ρ θ Q ∧
    ∀ e ε N, AuxNs75 p D W e ε N → wittCoeffOptionDef_2 p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def primeEnnrealFinsuppDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
  0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * AuxNs3761.ennrealFinsuppSumDef p (m := 2 ^ l) x
      (fun b => Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b +
          (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
          16 * AuxNs3761.ennrealFinsuppSumDef p (s := s) (m := 2 ^ l) x (fun _ => True)

def auxDef_3656 : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
  64 * s * H ≤ 2 ^ 2 ^ y → ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (aux_sym_8528.auxDef_1566 p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (aux_sym_8528.auxDef_4189 p
          i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (aux_sym_8528.auxDef_1566 p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard
          <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (aux_sym_8528.auxDef_1566 p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def wittMvpolyMatrixDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin s) K) s m, (∀ v, AuxNs5760
      (aux_sym_8528.auxDef_1566 p) (aux_sym_8528.auxDef_1566 p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * aux_sym_8528.auxDef_1566 p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : aux_sym_3628 p (Fin s) A) (v : Fin s × Fin m),
      (aux_sym_8528.wittMvpolyRingHomDef p K x (Matrix.of
          fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * aux_sym_8528.auxDef_1566 p v) *
        (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (aux_sym_8528.wittMvpolyRingHomDef p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def wittMvpolyPrimeDef_41 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
    (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y → ∃ Q, wittMvpolySumDef p (2 ^ l) K ρ (l + 10 * g + 10)
        (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q

def primeDef_129 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : aux_sym_8528.auxDef_4972 K (m + 1) ι) (x : aux_sym_3628 p ι S) (J : ι → κ → S)
      (x' : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1)) (w : ℕ),
  AuxNs4698 p m w (shift p m x Q) → AuxNs403 p m x J x' →
    AuxNs4698 p m w (ev K _ x' Q) ∧ aux_decl_365 p m w (ev K _ x' Q) = aux_sym_378 p m J (aux_decl_365 p m w (shift p m x Q))

def sumDef_148 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : aux_sym_3628 p ι S) (J : ι → κ → S), (AuxNs403 p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * aux_sym_3790 p (fun _ : κ => m + 1) S k) ∧
    ∀ x', AuxNs403 p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      AuxNs403 p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def wittMvpolyPrimeDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : aux_sym_3628 p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, aux_sym_8528.wittCoeffDef_15 (m + 1) (eval x (ρ i)) 0) →
  mvpolyFinsetAevalDef_14 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', AuxNs403 p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        AuxNs4698 p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def AuxNs4966 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : aux_sym_3628 p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, aux_sym_8528.wittCoeffDef_15 (m + 1) (aux_sym_8528.wittMvpolyRingHomDef p K x (ρ i)) 0) →
  mvpolyFinsetAevalDef_14 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (aux_sym_8528.wittMvpolyRingHomDef p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    auxDef_8789 p m K x J

def AuxNs440 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : aux_sym_8528.auxDef_4972 K (m + 1) ι) (x : aux_sym_3628
      p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  AuxNs4698 p m w (shift p m x Q) → auxDef_8789 p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), aux_sym_378 p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((aux_decl_365 p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          aux_sym_378 p m ν ((aux_decl_365 p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def wittMvpolyPrimeDef_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : aux_sym_8528.auxDef_4972 K (m + 1) (σ ⊕ ν)) (x
      : aux_sym_3628 p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), mvpolyDef_336 p m K ρ θ Q →
      (∀ i, aux_sym_8528.wittCoeffDef_15 (m + 1) (aux_sym_8528.wittMvpolyRingHomDef p K x (ρ i)) 0) →
  (aux_sym_8528.wittMvpolyRingHomDef p K x (aux_sym_343 ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (aux_sym_8528.wittMvpolyRingHomDef p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
    AuxNs4698 p m w (shift p m x Q) → ∀ I ∈ (aux_sym_378 p m (fun l => Sum.elim (v l) fun k => if l =
      .inr k then c k else 0) (aux_decl_365 p m w (shift p m x Q))).support, θ * p ^ m ≤ ∑ k,
          aux_sym_8248 p I (.inr k)

def AuxNs6727 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : AuxStruct4 S fun _ : Fin n => m + 1)
  (I : aux_sym_87 fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (aux_sym_8248 p I') ≤ toLex (aux_sym_8248 p I)) →
  (∀ i j, j < i → a i j = 0) → (aux_sym_378 p m a P).coeff I = (∏ i, a i i ^ aux_sym_8248 p I i) * P.coeff I

def AuxNs5303 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : aux_sym_8528.auxDef_4972 K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : aux_sym_87
      fun _ : μ => m + 1),
  wittCoeffOptionDef_2 p m K Q D k e ε N → aux_sym_377 p 1 I ≤ θ →
    ∃ R ∈ submoduleDef_45 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
        ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : aux_sym_3628 p ι Ω) (u : WittVector p Ω)
            (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      AuxNs4698 p m w (shift p m x Q) → Finsupp.weight (fun v => aux_sym_8158 p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (aux_sym_378 p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
          (aux_decl_365 p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev aux_sym_264 (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def AuxNs464 {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l

def AuxNs4217 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : aux_sym_8528.auxDef_4972 K (m + 1) (σ ⊕
      Fin r))
  (x : aux_sym_3628 p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), wittMvpolySumDef p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, aux_sym_8528.wittMvpolyRingHomDef p K x (ρ i) = 0) → (aux_sym_8528.wittMvpolyRingHomDef p K x (aux_sym_343 ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (auxDef_8789 p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (aux_sym_8528.wittMvpolyRingHomDef p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ submoduleDef_45 p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
    ev K _ (Sum.elim x ν) Q' ≠ 0 ∧ ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), AuxNs75 p D W e ε N →
      ¬ (p : ℤ) ∣ e₀ → ∃ R ∈ submoduleDef_45 p (fun _ : aux_sym_264 (σ ⊕ Fin r) r' r => m + 1) K 1
        (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ), ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω']
            [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : aux_sym_3628 p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := aux_sym_3628.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          AuxNs464 (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def ennrealFinsuppDef_2 (p : ℕ) [Fact p.Prime] : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p →
  ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
    AuxNs3761.ennrealFinsuppSumDef p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
    AuxNs3761.ennrealFinsuppSumDef p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
    ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * AuxNs3761.ennrealFinsuppSumDef p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b) ≤
        4 * AuxNs3761.ennrealFinsuppSumDef p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * AuxNs3761.ennrealFinsuppSumDef p (m := 2 ^ l) x
          (fun b => Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b + y * p ^ 2 ^ l <
            l * p ^ 2 ^ l) ≤
        2 * AuxNs3761.ennrealFinsuppSumDef p (s := s) (m := 2 ^ l) x (fun _ => True)

def wittSubmoduleRingHomDef (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : Prop :=
  ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : aux_sym_8528.mvpolyDef_24 R s m),
    (∀ N, AuxNs5760 (aux_sym_8528.auxDef_1566 p) N Q →
        AuxNs5760 (aux_sym_8528.auxDef_1566 p) N (aux_sym_8528.aux_decl_568 p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (aux_sym_8528.aux_decl_568 p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (aux_sym_8528.aux_decl_568 p R m e i₀ Q) =
          eval₂ f (fun v => ((aux_sym_8528.wittDef p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else aux_sym_8528.wittDef p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q

def primeDef_115 : Prop := (∀ (p : ℕ) [Fact p.Prime], ennrealFinsuppDef_2 p) → primeEnnrealFinsuppDef → auxDef_3656
def primeDef_133 : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  wittSubmoduleRingHomDef p K ∧ aux_sym_8528.submoduleCoeffDef_3 p K ∧ aux_sym_8528.AuxNs3370 p K ∧
      aux_sym_8528.submoduleCoeffDef_4 p K) → auxDef_3656 →
  wittMvpolyMatrixDef_4 → wittMvpolyPrimeDef_41
def auxDef_2939 : Prop := sumDef_148 → wittMvpolyPrimeDef_8
def auxDef_7407 : Prop := wittMvpolyPrimeDef_8 → AuxNs4966
def auxDef_6161 : Prop := sumDef_148 → primeDef_129 → AuxNs440
def auxDef_7761 : Prop := sumDef_148 → primeDef_129 → wittMvpolyPrimeDef_8 → wittMvpolyPrimeDef_14
def auxDef_9636 : Prop := sumDef_148 → primeDef_129 → AuxNs5303
def auxDef_3950 : Prop := AuxNs440 → wittMvpolyPrimeDef_14 → AuxNs6727 → AuxNs5303 →
    AuxNs4217

end aux_sym_4781.aux_sym_9190.AuxNs896

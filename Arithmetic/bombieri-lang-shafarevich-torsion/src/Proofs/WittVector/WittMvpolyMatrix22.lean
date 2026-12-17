import Proofs.WittVector.WittNumberFieldPlace3

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]
def index (Γ : ℕ) (I : aux_sym_87 fun _ : κ => m + 1) : ℕ := Finsupp.weight (fun v => p ^ v.1.2 * (Γ - 2 * v.1.2)) I
def aux_sym_6637 [Fintype κ] (x : aux_sym_3628 p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : AuxNs536 K (m + 1) ι) : AuxStruct4 S fun _ : κ => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * aux_sym_3790 p (fun _ : κ => m + 1) S k) Q
def AuxNs1402 (Γ θ : ℕ) (x : aux_sym_3628 p ι S) (Q : AuxNs536 K (m + 1) ι) (𝔅 : Submodule K S) : Prop :=
  ∀ I, index p m Γ I < θ * p ^ m → (shift p m x Q).coeff I ∈ 𝔅
def wittDef_17 (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (c : ℕ) (a : WittVector p S) : Prop :=
  AuxNs1362 p K (m + 1) w c a ∧ ∃ a', a * a' = 1 ∧ AuxNs1362 p K (m + 1) w c a'
def wittMatrixDef (B T : ℕ) (Q : AuxNs536 K (m + 1) ι) : Prop := ∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
  ∀ I ∈ (aux_sym_6637 p m (aux_sym_3790 p (fun _ : ι => m + 1) K) (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q).support,
    aux_sym_8248 p I () ≤ T * p ^ m
def wittMvpolyCoeffDef_2 {σ ν : Type} [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ k : ℕ)
    (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E ≤ k, (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (aux_sym_343 ρ)).coeff 0 ^ (E * p ^ m) * Q ∈
    aux_sym_8070 p K (m + 1) θ k (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * submoduleDef_45 p _ K 1 k
end Defs

def AuxNs2379 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y B : ℕ), 0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → B ≤ 2 ^ l → y + 4 ≤ l →
  (g + 1) * (3 * l + δ + 10 * g + 30) ≤ 2 ^ y →
    ∃ Q, wittMvpolySumDef p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q ∧
      wittMvpolyCoeffDef_2 p (2 ^ l) ρ (card ν * (l - y - 4)) (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) Q ∧
      wittMatrixDef p (2 ^ l) B (l + g * (10 * g + 15 + y)) Q

def AuxNs6284 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ : ℕ) (K κ μ : Type) [Field K] [CharP K p] [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ], 2 * m ≤ Γ → ∃ M : (aux_sym_87 fun _ : κ => m + 1) → (aux_sym_87 fun _ : μ => m + 1) → AuxNs536 K (m + 1) (κ × μ),
    (∀ I' I, ∀ b ∈ (M I' I).support, (∀ i, ∑ k, aux_sym_8248 p b (i, k) = aux_sym_8248 p I' i) ∧ (∀ k, ∑ i, aux_sym_8248 p b (i, k) = aux_sym_8248 p I k) ∧
      index p m Γ I' + 2 * Finsupp.weight (fun v => v.1.2 * p ^ v.1.2) b ≤ index p m Γ I) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (a : Matrix κ μ (WittVector p S)) (I : aux_sym_87 fun _ : μ => m + 1),
      (∀ (ι : Type) (x : aux_sym_3628 p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : AuxNs536 K (m + 1) ι),
        (aux_sym_6637 p m x (ν * a) Q).coeff I =
          ∑ I' ∈ (aux_sym_6637 p m x ν Q).support, (aux_sym_6637 p m x ν Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)) ∧
      ∀ (x : aux_sym_3628 p κ S) (Q : AuxNs536 K (m + 1) κ), (aux_sym_6637 p m x a Q).coeff I =
        ∑ I' ∈ (shift p m x Q).support, (shift p m x Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)

def AuxNs312 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (Φ : ℤ → Submodule K S) (ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ), Monotone Φ → (1 : S) ∈ Φ 0 →
  (∀ a b, Φ a * Φ b ≤ Φ (a + b)) →
  let N : ℤ → WittVector p (AuxStruct4 S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  (∀ γ a b, N γ a → N γ b → N γ (a + b) ∧ N γ (-a)) ∧ (∀ γ γ' a b, N γ a → N γ' b → N (γ + γ') (a * b)) ∧
    ∀ (ι : Type) (γ : ι → ℤ) (η : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1)), (∀ l, N (γ l) (η l)) →
      ∀ (I' : aux_sym_87 fun _ : ι => m + 1) I, (ev K _ η (monomial I' 1)).coeff I ∈
        Φ (Finsupp.weight ω I - Finsupp.weight (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I')

def mvpolyMatrixCoeffDef_3 : Prop := ∀ (A ι : Type) [CommRing A] [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
  (h : ι → MvPolynomial ι A) (B : Matrix ι ι A), Monotone Φ → (1 : A) ∈ Φ 0 →
  (∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) → (∀ i, (h i).coeff 0 = 0 ∧ ∀ a, (h i).coeff a ∈ Φ c) →
  (∀ i j, B i j ∈ Φ c) → B * (Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)) = 1 →
    ∃ g : ι → MvPolynomial ι A, ∀ i, (g i).coeff 0 = 0 ∧ (∀ a, (g i).coeff a ∈ Φ (3 * c * a.degree)) ∧
      (∀ a ∈ (aeval g (h i) - X i).support, t < a.degree) ∧ ∀ a ∈ (aeval h (g i) - X i).support, t < a.degree

def auxDef_9689 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (A : Finset K) (d t : ℕ) (f : MvPolynomial ι K),
  f.totalDegree ≤ d → card ι * d < A.card * t →
  (∀ a : ι → K, (∀ l, a l ∈ A) → ∀ b ∈ (aeval (fun l => C (a l) + X l) f : MvPolynomial ι K).support, t ≤ b.degree) → f = 0

def auxDef_175 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ B T d c : ℕ) (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq κ] (Q : AuxNs536 K (m + 1) ι) (x : aux_sym_3628 p ι S)
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : aux_sym_87 fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → B < p →
  2 * card ι * d < B → Q ∈ submoduleDef_45 p _ K 1 d → wittMatrixDef p m B T Q → (∀ l a, AuxNs1362 p K (m + 1) w c (ν l a)) →
  AuxNs1402 p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m → (T + 1) * p ^ m ≤ aux_sym_8248 p I k →
    (aux_sym_6637 p m x ν Q).coeff I ∈ 𝔅 * submoduleDef_114 p K (m + 1) w (c * d : ℕ)

def wittMvpolyMatrixDef_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : aux_sym_87 fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ submoduleDef_45 p _ K 1 k → wittMvpolyCoeffDef_2 p m ρ t k Q → (∀ l, AuxNs1362 p K (m + 1) w c (x l) ∧ ∀ a, AuxNs1362 p K (m + 1) w c (v l a)) →
  wittDef_17 p m K w c (wittMvpolyRingHomDef p K x (aux_sym_343 ρ)) → AuxNs1402 p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m →
  ∑ a ∈ Aᶜ, aux_sym_8248 p I a + 3 * p ^ m ≤ t * p ^ m → (aux_sym_6637 p m x v Q).coeff I ∈
    (𝔅 ⊔ submoduleDef_112 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (wittMvpolyRingHomDef p K x (ρ i.1)) fun a => ∑ l, wittMvpolyRingHomDef p K x (pderiv l (ρ i.1)) * v l a) *
      submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def wittMatrixSubmoduleDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ) (x u' t : aux_sym_3628 p ι S) (u : WittVector p S)
  (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : aux_sym_87 fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k → Q ∈ submoduleDef_45 p _ K 1 k →
  wittCoeffOptionDef_2 p m K Q D k e ε N → (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) → (∀ l, t l * u' l = u ^ ε) →
  (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) →
  (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) → wittDef_17 p m K w c u →
  (∀ l, wittDef_17 p m K w c (x l)) → (∀ i, AuxNs1362 p K (m + 1) w c (y i)) → AuxNs1402 p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m → u.coeff 0 ^ ((N + δ) * p ^ m) * (aux_sym_6637 p m x v Q).coeff I ∈
    Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} *
      submoduleDef_114 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def wittSubmodulePrimeDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y G s : ℕ) (K S : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (I : aux_sym_87 fun _ : Fin N × Fin N => m + 1), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) → (∀ q, q.2 < q.1 → b q = 0) →
  (∀ k, σ k ≤ s) → 2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m → (∀ i, ∑ k, aux_sym_8248 p I (i, k) ≤ T * p ^ m) →
  (∀ k, ∑ i, aux_sym_8248 p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, aux_sym_8248 p I (i, k) + y * p ^ m →
  ∑ k, σ k * ∑ i, aux_sym_8248 p I (i, k) + s * p ^ m ≤ G * p ^ m →
    v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I 1) ∈
      Submodule.span K {(∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ ((T - 2 * y - 1) * p ^ m)} *
        submoduleDef_114 p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b) (G + N * T : ℕ)

def AuxNs3990 (G : ℕ → ℕ → ℕ) : Prop := ∀ m d : ℕ, ∃ e ≤ G m d, ∀ (p : ℕ) [Fact p.Prime], G m d < p →
  ∀ (K S ι : Type) [Field K] [CharP K p] [Infinite K] [CommRing S] [Algebra K S] [Fintype ι] [DecidableEq ι]
    (Q : AuxNs536 K (m + 1) ι) (x : aux_sym_3628 p ι S) (𝔅 : Submodule K S) (l : ι) (t : ℕ), Q ≠ 0 → (∀ a ∈ Q.support, ∀ i, aux_sym_8248 p a i ≤ d * p ^ m) →
    (∀ I, aux_sym_377 p 1 I ≤ ((card ι - 1) * d + 1 : ℕ) → (shift p m x Q).coeff I ∈ 𝔅) →
    (x l).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(x l).coeff 0 ^ ((e + t) * p ^ m)} *
      submoduleDef_114 p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((x l).coeff 0)) (G m d * (t + 1) : ℕ) ⊔
      𝔅 * submoduleDef_114 p K (m + 1) x (G m d * (t + 1) : ℕ)

def auxDef_6085 : Prop := auxDef_3656 → wittMvpolyMatrixDef_4 → AuxNs2379
def AuxNs3055 : Prop := AuxNs312 → AuxNs6284
def auxDef_8837 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs6284 → auxDef_9689 → auxDef_175
def auxDef_5923 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → AuxNs6284 → mvpolyMatrixCoeffDef_3 → wittMvpolyMatrixDef_12
def auxDef_13333 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → AuxNs6284 → wittMatrixSubmoduleDef_4
def AuxNs6505 : Prop := aux_sym_280.wittPrimeDef_11 → auxDef_8382 → (∀ a, mvpolyPrimeSumDef_5 a (aux_sym_217 a 1)) →
  AuxNs3990 fun m d => aux_sym_217 (m + 2) 2 d

end aux_sym_5167.AuxNs1036

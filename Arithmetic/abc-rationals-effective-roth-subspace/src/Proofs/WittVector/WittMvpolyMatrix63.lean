import Proofs.WittVector.WittMvpolyMatrix61

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450
open Fintype (card)

def auxDef_8925 {ι : Type} (m : ℕ) (i : ι) : aux_sym_384 fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def auxDef_3207 {ι : Type} (m : ℕ) (v : ι × Fin m) : aux_sym_384 fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def mvpolyCoeffFinsuppDef_2 (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n m) : aux_sym_8528.auxDef_4972 K (m + 1)
        ι :=
  ∑ b ∈ q.support, rename (fun i => auxDef_8925 m (e.symm i)) (q.coeff b) *
    (∏ i, X (auxDef_8925 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p i)
        b)) *
    ∏ v ∈ b.support, X (auxDef_3207 m (e.symm v.1, v.2)) ^ b v

def mvpolySubmoduleDef_2 (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def wittMvpolyPrimeDef_52 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def wittMvpolyMatrixDef_5 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def mvpolyCoeffFinsuppDef_6 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n m) (q :
        aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n m) :
    aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p
      i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (aux_sym_8528.auxDef_1566 p) b)) * ∏ v ∈ b.support, η v ^ b v

def auxDef_1153 : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def wittMvpolyPrimeDef_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), wittSubmoduleRingHomDef p K → auxDef_3656 →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, AuxNs5760 (aux_sym_8528.auxDef_1566 p) (aux_sym_8528.auxDef_1566 p v) (η v) ∧ ∀ b, ((η v).coeff
      b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * aux_sym_8528.auxDef_1566 p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈
      mvpolySubmoduleDef_2 p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b ≤ (l + 10 * n + 10) * p ^ m)
        ∧
    AuxNs5760 (aux_sym_8528.auxDef_1566 p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, AuxNs5760 (aux_sym_8528.auxDef_4189 p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs)
        * p ^ m)
      (aux_sym_8528.aux_decl_568 p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (mvpolyCoeffFinsuppDef_6 p K D (W * p ^ m) (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)) η
          q).coeff b = 0

def mvpolyPrimeCoeffDef_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ mvpolySubmoduleDef_2 p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b ≤ D * p ^ m) →
    ∀ a ∈ (mvpolyCoeffFinsuppDef_2 p K e m D q).support, ∀ l, aux_sym_8248 p a l ≤ (D + 1) * p ^ m

def mvpolyPrimeFinsuppDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b ≤ D * p ^ m) → q ≠ 0 →
      mvpolyCoeffFinsuppDef_2 p K e m D q ≠ 0

def wittMvpolyMatrixDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : aux_sym_3628 p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (aux_sym_8528.wittMvpolyRingHomDef p K x (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).det).coeff
      0 ^ (2 * aux_sym_8528.auxDef_1566 p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval
          fun l => (x l).coeff 0).toRingHom
        (fun v' => (aux_sym_8528.wittMvpolyRingHomDef p K x (wittMvpolyPrimeDef_52 e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b ≤ D * p ^ (2 ^ l)) → AuxNs5760
      (aux_sym_8528.auxDef_1566 p) w q →
  (∀ b, (∃ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (mvpolyCoeffFinsuppDef_6 p K D w (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)) η q).coeff b = 0) →
  mvpolyDef_336 p (2 ^ l) K ρ (card ν * (l - y - 4)) (mvpolyCoeffFinsuppDef_2 p K e (2 ^ l) D q)

def mvpolyPrimeCardDef_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  aux_sym_8528.submoduleCoeffDef_3 p K ∧ aux_sym_8528.AuxNs3370 p K ∧ aux_sym_8528.submoduleCoeffDef_4 p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ mvpolySubmoduleDef_2 p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b ≤ D * p ^ m) → AuxNs5760
      (aux_sym_8528.auxDef_1566 p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, AuxNs5760 (aux_sym_8528.auxDef_4189 p i₀) ((l + 10 * card ι + 10 + ∑ i, (e'
      i).natAbs) * p ^ m)
      (aux_sym_8528.aux_decl_568 p _ m e' i₀ q)) →
  ∀ e' ε N, AuxNs75 p D W e' ε N →
    wittCoeffOptionDef_2 p m K (mvpolyCoeffFinsuppDef_2 p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def auxDef_9385 : Prop := wittMvpolyPrimeDef_16 → mvpolyPrimeCoeffDef_15 → mvpolyPrimeFinsuppDef →
  wittMvpolyMatrixDef_8 → mvpolyPrimeCardDef_10 → primeDef_133

end aux_sym_4781.aux_sym_9190.AuxNs896

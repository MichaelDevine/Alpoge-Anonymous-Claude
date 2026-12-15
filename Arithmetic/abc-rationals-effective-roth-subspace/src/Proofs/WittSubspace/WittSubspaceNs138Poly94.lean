import Proofs.WittSubspace.WittSubspaceNs138DefsPrime202

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Fintype (card)

def polyDef_94 {ι : Type} (m : ℕ) (i : ι) : ConvexMeasureNs106 fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def mvpolyPolyDef_342 {ι : Type} (m : ℕ) (v : ι × Fin m) : ConvexMeasureNs106 fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def mvpolyPolyDef_234 (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m) : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1)
        ι :=
  ∑ b ∈ q.support, rename (fun i => polyDef_94 m (e.symm i)) (q.coeff b) *
    (∏ i, X (polyDef_94 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i)
        b)) *
    ∏ v ∈ b.support, X (mvpolyPolyDef_342 m (e.symm v.1, v.2)) ^ b v

def IsWittMvpolyPolyLePred30 (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def wittMvpolyPolyDef_76 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def mvpolyPolyWittDef_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def mvpolyPolyMvpolyDef_190 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m) (q :
        WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m) :
    WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p
      i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b)) * ∏ v ∈ b.support, η v ^ b v

def IsWittSubspaceLePred20 : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def IsWittMvpolyPolyLePred22 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), IsSubmoduleCoeffMemPred p K → IsComputableCardExistsPred →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) (WittSubspaceNs940.wittSubspaceDef_150 p v) (η v) ∧ ∀ b, ((η v).coeff
      b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * WittSubspaceNs940.wittSubspaceDef_150 p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈
      IsWittMvpolyPolyLePred30 p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ (l + 10 * n + 10) * p ^ m)
        ∧
    PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, PolynomialRingsNs1934 (WittSubspaceNs940.IsWittPrimeMonoLePred p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs)
        * p ^ m)
      (WittSubspaceNs940.prime_prop_lem_6 p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (mvpolyPolyMvpolyDef_190 p K D (W * p ^ m) (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef_76 e ρ)) η
          q).coeff b = 0

def IsMvpolyPolyPrimeLePred24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ IsWittMvpolyPolyLePred30 p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ D * p ^ m) →
    ∀ a ∈ (mvpolyPolyDef_234 p K e m D q).support, ∀ l, absDef_436 p a l ≤ (D + 1) * p ^ m

def IsMvpolyPolyPrimeNeZeroPred6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ D * p ^ m) → q ≠ 0 →
      mvpolyPolyDef_234 p K e m D q ≠ 0

def IsWittMvpolyPolyEqPred10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : ArtinGaloisNs1088 p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (Matrix.of fun i j => pderiv j (wittMvpolyPolyDef_76 e ρ i)).det).coeff
      0 ^ (2 * WittSubspaceNs940.wittSubspaceDef_150 p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval
          fun l => (x l).coeff 0).toRingHom
        (fun v' => (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (wittMvpolyPolyDef_76 e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ D * p ^ (2 ^ l)) → PolynomialRingsNs1934
      (WittSubspaceNs940.wittSubspaceDef_150 p) w q →
  (∀ b, (∃ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (mvpolyPolyMvpolyDef_190 p K D w (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef_76 e ρ)) η q).coeff b = 0) →
  IsWittMvpolyPropPred12 p (2 ^ l) K ρ (card ν * (l - y - 4)) (mvpolyPolyDef_234 p K e (2 ^ l) D q)

def IsMvpolyPolyPrimeLePred40 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  WittSubspaceNs940.SubmoduleCoeffStruct p K ∧ WittSubspaceNs940.WittSubspaceUniversalNs2 p K ∧ WittSubspaceNs940.SubmoduleCoeffStruct2 p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ IsWittMvpolyPolyLePred30 p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ D * p ^ m) → PolynomialRingsNs1934
      (WittSubspaceNs940.wittSubspaceDef_150 p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, PolynomialRingsNs1934 (WittSubspaceNs940.IsWittPrimeMonoLePred p i₀) ((l + 10 * card ι + 10 + ∑ i, (e'
      i).natAbs) * p ^ m)
      (WittSubspaceNs940.prime_prop_lem_6 p _ m e' i₀ q)) →
  ∀ e' ε N, WittSubspaceNs18 p D W e' ε N →
    IsWittCoeffProdExistsPred p m K (mvpolyPolyDef_234 p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def IsWittSubspaceEqPred1060 : Prop := IsWittMvpolyPolyLePred22 → IsMvpolyPolyPrimeLePred24 → IsMvpolyPolyPrimeNeZeroPred6 →
  IsWittMvpolyPolyEqPred10 → IsMvpolyPolyPrimeLePred40 → IsPrimeEqPred88

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138

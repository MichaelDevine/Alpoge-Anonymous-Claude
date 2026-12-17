import Proofs.WittVector.WittNumberFieldPlace17
import Proofs.WittVector.WittMvpolyPoly64
import Proofs.WittVector.WittMvpolyPoly56

noncomputable section
namespace aux_sym_4781.AuxNs508

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module _root_.aux_sym_4157
open Fintype (card)
open aux_sym_5760 aux_sym_8528 aux_sym_5681 AuxNs6637
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def wittPolyPrimeDef_8 : Prop :=
  ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S)
      (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
      g.natDegree ≤ N → (∀ k, AuxNs4910 p K n x c (g.coeff k)) → g.eval θ = 0 →
      u * ((derivative g).eval θ).coeff 0 = 1 →
      AuxNs4910 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
      AuxNs4910 p K n x c (WittVector.teichmuller p u) → AuxNs4910 p K n x c' θ

def wittPrimeCoeffDef_7 : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : AuxStruct4 K fun _ : ζ => n)
      (y : Ω),
      (∀ i, (evalProdDef ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ submoduleDef_45 p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, evalProdDef ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ submoduleDef_114 p K n x k'

def mvpolyDef_20 : Prop :=
  ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (G (N + E)) τ ∧ mvpolyCoeffAevalDef_4 E τ

def mvpolyPolyCardDef_8 : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ) (M g : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g →
    auxDef_1466 g 𝒜 → aux_sym_5167.V.aux_sym_7037.aux_sym_388 g τ →
    ∃ ℬ, auxDef_1466 (G g) ℬ ∧ MvpolyPolyOptionStruct 𝒜 M τ ℬ

def wittMvpolyPolyDef_6 : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
    ∀ (γ σ ν ζ φ : Type) (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
      𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) →
      𝒜.AuxNs6535 I → mvpolyCoeffAevalDef_4 E τ → MvpolyPolyOptionStruct 𝒜 M τ ℬ →
      ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) f Q₀,
        mvpolyIdealAevalDef_2 I c →
        AuxNs637 𝒜 p n k c f Q₀ →
          ∃ R' ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k', ℬ.auxDef_3387 p n c f Q₀ R'

def mvpolyIdealDef_8 : Prop :=
  ∀ (γ σ ν ζ φ : Type) (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.AuxNs6535 I → mvpolyCoeffAevalDef_4 E τ →
        MvpolyPolyOptionStruct 𝒜 M τ ℬ →
    numberFieldPlaceMvpolyDef_31 ℬ I d e δ C r ρ → numberFieldPlaceMvpolyDef_31 𝒜 I d e δ C r ρ

end Covers

open MvPolynomial

def wittMvpolyIdealDef_2 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs6735 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), mvpolyPolyIdealDef_13 𝓜 I → mvpolyPolyIdealDef_10 𝓜 I →
    cardDef_18 g 𝓜 → ∃ N ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K),
      0 < n → mvpolyIdealAevalDef_2 I c →
      ∃ ρ : aux_sym_3628 p Φ (AuxStruct4 (auxDef_4972 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : aux_sym_3628 p (Fin s) A) (Θ : WittVector p A)
        (v : aux_sym_3628 p Φ A),
        auxDef_4822 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : aux_sym_87 fun _ : Fin s => n, t ≤ aux_sym_377 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (aux_sym_2771 : WittVector p A) (v' : aux_sym_3628 p Φ A),
          auxDef_4822 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) aux_sym_2771 v' ∧
          ∀ f, wittCoeffDef_15 n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def wittMvpolyIdealDef_12 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs6735 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), mvpolyPolyIdealDef_13 𝓜 I → mvpolyPolyIdealDef_10 𝓜 I →
    cardDef_18 g 𝓜 → ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)), mvpolyIdealAevalDef_2 I c →
      ∀ (κ : AuxNs2085 Φ B s) (l E k : ℕ) Q R, R ∈ submoduleDef_45 p _ _ 1 k → κ.AuxNs781 𝓜 l E p n c Q R →
      ∀ J, aux_sym_377 p 1 J ≤ t →
        ∃ R', R' ∈ submoduleDef_45 p _ _ 1 (k + D' : ℕ) ∧ κ.AuxNs781 𝓜 l (E + D') p n c (D p _ J Q) R'

def mvpolyPrimeSumDef_2 : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : auxDef_4972 K n (Fin s)), Q ≠ 0 →
    Q ∈ submoduleDef_45 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → aux_sym_87 fun _ : Fin s => n) (A : Fin m → auxDef_4972 K n (Fin s))
      (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ aux_sym_2528 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, aux_sym_377 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ submoduleDef_45 p _ K 1 e

def wittMvpolyIdealDef_5 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs6735 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), mvpolyPolyIdealDef_13 𝓜 I → mvpolyPolyIdealDef_10 𝓜 I →
    cardDef_18 g 𝓜 → ∀ n : ℕ, 0 < n →
    ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p), mvpolyIdealAevalDef_2 I c →
      ∀ Q₀ : auxDef_4972 (aux_sym_1256.aux_sym_7932 p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ submoduleDef_45 p _ _ 1 k →
      ∃ (m : ℕ) (Q A : Fin m → auxDef_4972 (aux_sym_1256.aux_sym_7932 p) n (Fin s))
        (h : MvPolynomial (Fin s) (aux_sym_1256.aux_sym_7932 p)),
        h ≠ 0 ∧ h.totalDegree ≤ e ∧ aux_sym_2528 p _ _ h = ∑ i, A i * Q i ∧
        ∀ i, A i ∈ submoduleDef_45 p _ _ 1 e ∧
          ∀ (κ : AuxNs2085 Φ B s) (l E : ℕ) R₀, R₀ ∈ submoduleDef_45 p _ _ 1 k → κ.AuxNs781 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ submoduleDef_45 p _ _ 1 e ∧
              AuxNs2085.AuxNs781 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def mvpolyIdealDef_31 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs6735 γ s Φ B)
      (g₀ : ℕ),
    cardDef_18 g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧
    ∀ I : Ideal (MvPolynomial γ ℤ), mvpolyPolyIdealDef_13 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), mvpolyIdealAevalDef_2 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : AuxNs2149 Λ 𝒜 s g ρ Φ B),
      ringHomAlgHomDef_45 𝓜 c M

def auxDef_1892 (g : ℕ) {Φ B : Type} {s : ℕ} (κ : AuxNs2085 Φ B s) : Prop :=
  (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def wittPrimeCardDef_3 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs6735 γ s Φ B)
    (φ : Type) [Fintype φ] (κ : φ → AuxNs2085 Φ B s) (l D g : ℕ), cardDef_18 g 𝓜 →
    l + D + card φ ≤ g → (∀ f, auxDef_1892 g (κ f)) →
    ∃ 𝒜 : AuxNs3197 γ (Fin s ⊕ Bool) (AuxStruct14 Φ s) φ, auxDef_1466 (G g) 𝒜 ∧
      (∀ I, mvpolyPolyIdealDef_13 𝓜 I → 𝒜.AuxNs6535 I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) (f : φ) Q R,
        (κ f).AuxNs781 𝓜 l D p n c Q R → 𝒜.auxDef_3387 p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        aux_sym_416 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_8 c t ϑ 𝓜.W = 0 →
        (∀ f, aux_sym_416 c t 𝓜.dl * v f = mvpolyPolyEvalDef_8 c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        aux_sym_416 c x 𝒜.D ≠ 0 ∧ mvpolyPolyEvalDef_8 c x ϑ 𝒜.W = 0 ∧
          (∀ f i, mvpolyPolyEvalDef_8 c x ϑ (𝒜.z f i) / aux_sym_416 c x 𝒜.D =
              (κ f).aux_sym_8097 𝓜 v u i) ∧
          ∀ f, mvpolyPolyEvalDef_8 c x ϑ (𝒜.β f) / aux_sym_416 c x 𝒜.D = (κ f).aux_sym_5421 𝓜 l D v u

def cardDef_6 : Prop :=
  ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
    {κ : AuxNs2085 Φ B s | auxDef_1892 g κ}.Finite ∧
      {κ : AuxNs2085 Φ B s | auxDef_1892 g κ}.ncard ≤ G g

def mvpolyIdealDef_46 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs6735 γ s Φ B) (g : ℕ),
    0 < s → cardDef_18 g 𝓜 →
    ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
      ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), mvpolyPolyIdealDef_13 𝓜 I →
        wittMvpolyIdealDef_13 𝓜 I {κ | κ.AuxNs331 l c W A} l D n k (max k A)

def numberFieldPlaceMvpolyDef_33 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs6735 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (n k g : ℕ) (C : ℝ), mvpolyPolyIdealDef_13 𝓜 I →
    mvpolyPolyIdealDef_10 𝓜 I → cardDef_18 g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (AuxNs2085 Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ),
      g + l + D + p₀ + d ≤ g' → C' ≤ g' → 1 ≤ g' * r → (∀ κ ∈ 𝒞, auxDef_1892 g' κ) →
      wittMvpolyIdealDef_13 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
        (a : InfinitePlace F → AuxNs2085 Φ B s) (b : FinitePlace F → AuxNs2085 Φ B s),
        1 + Real.log |(discr F : ℝ)| ≤ ρ * J → mvpolyIdealAevalDef_2 I c → (∀ g, ht (c g) ≤ ρ * J) →
        ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
        aux_sym_416 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_8 c t ϑ 𝓜.W = 0 →
        (∀ f, aux_sym_416 c t 𝓜.dl * v f = mvpolyPolyEvalDef_8 c t ϑ (𝓜.el f)) →
        (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).aux_sym_8097 𝓜 v u i) ≤ 1) →
        (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).aux_sym_8097 𝓜 v u i) ≤ 1) →
        d * J ≤ aux_sym_4781.numberFieldPlaceLogDef_2
            (fun κ : AuxNs2085 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a b → aux_sym_4781.mvpolyDef_267 e (r * J) t

def auxDef_2369 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G G' → wittPolyPrimeDef_8 G'

def auxDef_1724 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → wittPolyPrimeDef_8 G → wittPrimeCoeffDef_7 G'

def auxDef_8502 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G G' → mvpolyDef_20 G'

def auxDef_12109 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → mvpolyPolyCardDef_8 G'

def auxDef_10218 : Prop :=
  AuxNs6245 → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → wittPrimeCoeffDef_7 G → wittMvpolyPolyDef_6 G'

def auxDef_12895 : Prop :=
  mvpolyIdealDef_8 → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → mvpolyDef_20 G → mvpolyPolyCardDef_8 G →
    wittMvpolyPolyDef_6 G → aux_sym_5167.V.aux_sym_7037.AuxNs207.mvpolyPolyIdealDef_12 G (· = 1) →
      aux_sym_5167.V.aux_sym_7037.AuxNs207.mvpolyPolyIdealDef_12 G' fun _ => True

def auxDef_12760 : Prop :=
  wittMvpolyPrimeDef_15 → wittPolyPrimeDef_15 → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → wittMvpolyIdealDef_2 G'

def auxDef_6916 : Prop :=
  wittPrimeCoeffDef_10 → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → wittMvpolyIdealDef_2 G → wittMvpolyIdealDef_12 G'

def auxDef_5504 : Prop :=
  wittPrimeCoeffDef_10 → ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G G' → mvpolyPrimeSumDef_2 G'

def auxDef_11910 : Prop :=
  ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → wittMvpolyIdealDef_12 G → mvpolyPrimeSumDef_2 G → wittMvpolyIdealDef_5 G'

def auxDef_11612 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → mvpolyIdealDef_31 G'

def auxDef_774 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → wittPrimeCardDef_3 G'

def auxDef_1173 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → cardDef_6 G'

def primeDef_145 : Prop :=
  wittMvpolyIdealDef_8 → (∀ (p : ℕ) [Fact p.Prime], auxDef_12423 p (aux_sym_1256.aux_sym_7932 p)) →
    ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → mvpolyIdealDef_31 G → mvpolyIdealDef_46 G'

def auxDef_7286 : Prop :=
  ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → wittMvpolyIdealDef_5 G → wittPrimeCardDef_3 G → cardDef_6 G →
    (aux_sym_5167.V.aux_sym_7037.AuxNs207.mvpolyPolyIdealDef_12 G fun _ => True) → numberFieldPlaceMvpolyDef_33 G'

def auxDef_14208 : Prop :=
  AuxNs6374 → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → mvpolyIdealDef_46 G → numberFieldPlaceMvpolyDef_33 G →
      aux_sym_5167.V.aux_sym_7037.numberFieldMvpolyFinrankDef_95 G'

end aux_sym_4781.AuxNs508

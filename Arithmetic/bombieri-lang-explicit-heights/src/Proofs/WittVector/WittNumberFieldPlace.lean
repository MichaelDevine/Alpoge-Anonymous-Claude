module
public import Proofs.WittVector.WittNumberFieldPlace5
public import Proofs.WittVector.WittMvpolyPoly18
public import Proofs.WittVector.WittNumberFieldPlace6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157 aux_sym_5167.V.aux_sym_280 aux_sym_5167.V.aux_sym_286 aux_sym_5167.V.AuxNs272
open aux_sym_5167.aux_sym_10678.Core (AuxNs400 AuxNs4661)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 AuxNs210)
open aux_sym_5167.aux_sym_10678.AuxNs5246 (AuxNs6115)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def wittPolyPrimeDef_8 : Prop := ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, AuxNs1362 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → AuxNs1362 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    AuxNs1362 p K n x c (WittVector.teichmuller p u) → AuxNs1362 p K n x c' θ

def wittPrimeCoeffDef_7 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : AuxStruct4 K fun _ : ζ => n) (y : Ω),
    (∀ i, (aux_sym_257 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ submoduleDef_45 p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, aux_sym_257 ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ submoduleDef_114 p K n x k'

def mvpolyDef_20 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, aux_sym_388 (G (N + E)) τ ∧ mvpolyCoeffAevalDef_4 E τ

def mvpolyPolyCardDef_8 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → AuxNs3237 g 𝒜 → aux_sym_388 g τ →
    ∃ ℬ, AuxNs3237 (G g) ℬ ∧ AuxNs311 𝒜 M τ ℬ

def wittMvpolyPolyDef_6 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.AuxNs454 I → mvpolyCoeffAevalDef_4 E τ → AuxNs311 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) f Q₀, AuxNs1139 I c → AuxNs637 𝒜 p n k c f Q₀ →
      ∃ R' ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k', ℬ.AuxNs781 p n c f Q₀ R'

def mvpolyIdealDef_8 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.AuxNs454 I → mvpolyCoeffAevalDef_4 E τ → AuxNs311 𝒜 M τ ℬ →
    numberFieldPlaceMvpolyDef_31 ℬ I d e δ C r ρ → numberFieldPlaceMvpolyDef_31 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def wittMvpolyIdealDef_2 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → AuxNs4843 g 𝓜 → ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → AuxNs1139 I c → ∃ ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxNs536 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : aux_sym_3628 p (Fin s) A) (Θ : WittVector p A) (v : aux_sym_3628 p Φ A),
        aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : aux_sym_87 fun _ : Fin s => n, t ≤ aux_sym_377 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (aux_sym_2771 : WittVector p A) (v' : aux_sym_3628 p Φ A),
          aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) aux_sym_2771 v' ∧ ∀ f, AuxNs4661 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def wittMvpolyIdealDef_12 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → AuxNs4843 g 𝓜 →
  ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t), ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)), AuxNs1139 I c → ∀ (κ : aux_sym_371 Φ B s) (l E k : ℕ) Q R,
    R ∈ submoduleDef_45 p _ _ 1 k → κ.AuxNs781 𝓜 l E p n c Q R → ∀ J, aux_sym_377 p 1 J ≤ t →
      ∃ R', R' ∈ submoduleDef_45 p _ _ 1 (k + D' : ℕ) ∧ κ.AuxNs781 𝓜 l (E + D') p n c (D p _ J Q) R'

def mvpolyPrimeSumDef_2 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : AuxNs536 K n (Fin s)), Q ≠ 0 → Q ∈ submoduleDef_45 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → aux_sym_87 fun _ : Fin s => n) (A : Fin m → AuxNs536 K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ aux_sym_2528 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, aux_sym_377 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ submoduleDef_45 p _ K 1 e

def wittMvpolyIdealDef_5 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → AuxNs4843 g 𝓜 →
  ∀ n : ℕ, 0 < n → ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p), AuxNs1139 I c → ∀ Q₀ : AuxNs536 (aux_sym_1256.aux_sym_7932 p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ submoduleDef_45 p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → AuxNs536 (aux_sym_1256.aux_sym_7932 p) n (Fin s))
      (h : MvPolynomial (Fin s) (aux_sym_1256.aux_sym_7932 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ aux_sym_2528 p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ submoduleDef_45 p _ _ 1 e ∧ ∀ (κ : aux_sym_371 Φ B s) (l E : ℕ) R₀, R₀ ∈ submoduleDef_45 p _ _ 1 k → κ.AuxNs781 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ submoduleDef_45 p _ _ 1 e ∧ aux_sym_371.AuxNs781 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def mvpolyIdealDef_31 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B)
  (g₀ : ℕ), AuxNs4843 g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧ ∀ I : Ideal (MvPolynomial γ ℤ), mvpolyPolyIdealDef_4 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), AuxNs1139 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : AuxNs6115 Λ 𝒜 s g ρ Φ B), ringHomAlgHomDef_45 𝓜 c M

def auxDef_3393 (g : ℕ) {Φ B : Type} {s : ℕ} (κ : aux_sym_371 Φ B s) : Prop := (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def wittPrimeCardDef_3 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B)
  (φ : Type) [Fintype φ] (κ : φ → aux_sym_371 Φ B s) (l D g : ℕ), AuxNs4843 g 𝓜 → l + D + card φ ≤ g →
  (∀ f, auxDef_3393 g (κ f)) → ∃ 𝒜 : aux_sym_280 γ (Fin s ⊕ Bool) (AuxStruct14 Φ s) φ, AuxNs3237 (G g) 𝒜 ∧
    (∀ I, mvpolyPolyIdealDef_4 𝓜 I → 𝒜.AuxNs454 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) (f : φ) Q R,
      (κ f).AuxNs781 𝓜 l D p n c Q R → 𝒜.AuxNs781 p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 → (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      aux_sym_636 c x 𝒜.D ≠ 0 ∧ mvpolyPolyEvalDef_14 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, mvpolyPolyEvalDef_14 c x ϑ (𝒜.z f i) / aux_sym_636 c x 𝒜.D = (κ f).aux_sym_8097 𝓜 v u i) ∧
        ∀ f, mvpolyPolyEvalDef_14 c x ϑ (𝒜.β f) / aux_sym_636 c x 𝒜.D = (κ f).aux_sym_5421 𝓜 l D v u

def cardDef_6 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
  {κ : aux_sym_371 Φ B s | auxDef_3393 g κ}.Finite ∧ {κ : aux_sym_371 Φ B s | auxDef_3393 g κ}.ncard ≤ G g

def mvpolyIdealDef_46 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (g : ℕ),
  0 < s → AuxNs4843 g 𝓜 → ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
    ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), mvpolyPolyIdealDef_4 𝓜 I →
      wittMvpolyIdealDef_13 𝓜 I {κ | κ.AuxNs331 l c W A} l D n k (max k A)

def numberFieldPlaceMvpolyDef_33 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → AuxNs4843 g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (aux_sym_371 Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ), g + l + D + p₀ + d ≤ g' → C' ≤ g' →
    1 ≤ g' * r → (∀ κ ∈ 𝒞, auxDef_3393 g' κ) → wittMvpolyIdealDef_13 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → aux_sym_371 Φ B s) (b : FinitePlace F → aux_sym_371 Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 →
          (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).aux_sym_8097 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).aux_sym_8097 𝓜 v u i) ≤ 1) →
          d * J ≤ numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a b → mvpolyDef_257 e (r * J) t

def AuxNs3065 : Prop := ∀ G G', AuxNs156 1 G G' → wittPolyPrimeDef_8 G'
def auxDef_8610 : Prop := ∀ G G', Lift G G' → wittPolyPrimeDef_8 G → wittPrimeCoeffDef_7 G'
def AuxNs516 : Prop := ∀ G G', AuxNs156 1 G G' → mvpolyDef_20 G'
def AuxNs494 : Prop := ∀ G G', Lift G G' → mvpolyPolyCardDef_8 G'
def auxDef_2026 : Prop := AuxNs6245 → ∀ G G', Lift G G' → wittPrimeCoeffDef_7 G → wittMvpolyPolyDef_6 G'
def AuxNs4566 : Prop := mvpolyIdealDef_8 → ∀ G G', Lift G G' → mvpolyDef_20 G → mvpolyPolyCardDef_8 G →
  wittMvpolyPolyDef_6 G → mvpolyPolyIdealDef_12 G (· = 1) → mvpolyPolyIdealDef_12 G' fun _ => True
def AuxNs6383 : Prop := AuxNs229 → AuxNs4139 → ∀ G G', Lift G G' → wittMvpolyIdealDef_2 G'
def AuxNs5293 : Prop := wittPrimeCoeffDef_6 → ∀ G G', Lift G G' → wittMvpolyIdealDef_2 G → wittMvpolyIdealDef_12 G'
def AuxNs3801 : Prop := wittPrimeCoeffDef_6 → ∀ G G', AuxNs156 1 G G' → mvpolyPrimeSumDef_2 G'
def AuxNs3755 : Prop := ∀ G G', Lift G G' → wittMvpolyIdealDef_12 G → mvpolyPrimeSumDef_2 G → wittMvpolyIdealDef_5 G'
def AuxNs1894 : Prop := ∀ G G', Lift G G' → mvpolyIdealDef_31 G'
def AuxNs2632 : Prop := ∀ G G', Lift G G' → wittPrimeCardDef_3 G'
def AuxNs2357 : Prop := ∀ G G', Lift G G' → cardDef_6 G'
def primeDef_156 : Prop := wittMvpolyIdealDef_8 → (∀ (p : ℕ) [Fact p.Prime], aux_sym_10678.AuxNs5246.auxDef_12423 p (aux_sym_1256.aux_sym_7932 p)) →
  ∀ G G', Lift G G' → mvpolyIdealDef_31 G → mvpolyIdealDef_46 G'
def AuxNs2647 : Prop := ∀ G G', Lift G G' → wittMvpolyIdealDef_5 G → wittPrimeCardDef_3 G → cardDef_6 G →
  (mvpolyPolyIdealDef_12 G fun _ => True) → numberFieldPlaceMvpolyDef_33 G'
def auxDef_12810 : Prop := AuxNs6374 → ∀ G G', Lift G G' → mvpolyIdealDef_46 G → numberFieldPlaceMvpolyDef_33 G →
  numberFieldMvpolyFinrankDef_95 G'

end aux_sym_5167.V.aux_sym_7037.AuxNs207

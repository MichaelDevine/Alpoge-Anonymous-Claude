import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmetic1626
import Proofs.WittSubspace.WittSubspaceNs86CoversWittTeichmullerDeriv

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module
  Arithmetic2.V.EffectiveForm WittSubspaceNs526
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

section Rational
open MvPolynomial

def mvpolyPolyDef_66 {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]
    (β : WittVector p S)
    (R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n) (z : ArtinGaloisNs1088 p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (AlgClosureLoc6 p) _ z R

def IsWittPrimePropPred2 {γ σ ν ζ φ : Type} (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e
    : ℕ)
    (c : γ → WittVector p (AlgClosureLoc6 p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : σ => n) (R : Fin m → φ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ => n)
    (h : MvPolynomial σ (AlgClosureLoc6 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ ∀ f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
        (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → ArtinGaloisNs1088 p ζ S),
          let c' := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)
      (mvpolyPolyDef_56 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyDef_1012 c' x Θ 𝒜.W = 0 →
      (∀ f i, mvpolyPolyDef_56 c' x 𝒜.D * Z f i = mvpolyPolyDef_1012 c' x Θ (𝒜.z f i)) →
      (∀ f, mvpolyPolyDef_56 c' x 𝒜.D * β f = mvpolyPolyDef_1012 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvpolyPolyDef_66 (β f) (R i f) (Z f)) ∧
        ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) _ h) =
          ∑ i, ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) (A i) * q i

def IsMvpolyPolyIdealLePred20 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
      (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n →
        n + card σ + d ≤ a →
    𝒜.ConvexMeasureNs2102 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, IsMvpolyPolyPropPred66 I c → IsWittPrimePropPred2 𝒜 p n
        k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → WittSubspaceNs86.IsMvpolyPolyIdealEqPred g 𝒜 → 1 ≤
        g * δ → C ≤ g → 1 ≤
      (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ WittSubspaceNs86.IsMvpolyPolyPropPred164 𝒜 I d e δ C r ρ

def IsWittSubspaceLePred112 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n →
      MvpolyPolyDiscrStruct4 d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)

def MvpolyPolyCoeffStruct18 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), discrLogAbsDef_6 F ≤ ρ * J → (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHeightFinrankDef_2 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (u j))) / J)) →
        M ≠ 0 → Arithmetic2.artinGaloisDef M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧ (∀ x, ∏ i, σ i x =
          ((Algebra.norm ℤ x : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (u j, i))) ^ g j) s,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def IsMvpolyPolyExistsPred18 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤
      g → Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    WittSubspaceNs612.WittSubspaceNs60.PolynomialRingsNs2298 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        b * Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      WittSubspaceNs940.coeffDef_18 p _ n (β := β) (WittSubspaceNs612.WittSubspaceNs60.specialize (s ∘ c) den) ≠ 0 →
      WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs468 p _ n (WittSubspaceNs612.WittSubspaceNs60.specialize (s ∘ c) den)
      (fun l => WittSubspaceNs612.WittSubspaceNs60.specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    WittSubspaceNs612.WittSubspaceNs60.IsMvpolyPolyCoeffExistsPred24 κ (r * J) fun i => z (.inl (e i))

def IsMvpolyPolyExistsPred320 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
      Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    WittSubspaceNs612.WittSubspaceNs60.PolynomialRingsNs2298 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤
        Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      WittSubspaceNs612.WittSubspaceNs60.IsAbelianHeightsExistsPred40 p _ n (WittSubspaceNs612.WittSubspaceNs60.specialize (s ∘ c) den)
          (fun l => WittSubspaceNs612.WittSubspaceNs60.specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    WittSubspaceNs612.WittSubspaceNs60.IsMvpolyPolyCoeffExistsPred24 κ (r * J) fun i => z (.inl (e i))

def IsWittPrimeNatDegLePred : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    [Nonempty φ]
  (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
      WittSubspaceNs612.WittSubspaceNs60.CoreArithmeticNs3336 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → WittSubspaceNs86.IsMvpolyPolyIdealEqPred g 𝒜 →
      Bounded2 g den →
      Bounded2 g cof →
  (∀ l, Bounded2 g (num l)) → ∀ (p : ℕ) [Fact p.Prime]
      (c' : Option γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), (∀ g, c' (some g) = c' none * c g) →
        IsWittPrimePropPred2 𝒜 p n k e c →
    ∀ (τ : WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120 (σ ⊕ ν) φ ⊕ WittSubspaceNs612.WittSubspaceNs60.WittSubspaceStruct232 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s
        →
      (∀ f, τ (.inl (WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2))))
          ≤ s' ∧ ∀ i,
          τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, WittSubspaceNs612.WittSubspaceNs60.IsAbelianHeightsExistsPred40 p _ n (WittSubspaceNs612.WittSubspaceNs60.specialize c' den)
        (fun l => WittSubspaceNs612.WittSubspaceNs60.specialize c' (num l)) WittSubspaceNs612.WittSubspaceNs60.WittSubspaceNs120.wittSubspaceDef_16
        (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def IsMvpolyPolyPrimeExistsPred68 : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k,
  ∀ (p : ℕ) [Fact p.Prime], e < p → ∀ (K : Type) [Field K] [CharP K p] [Infinite K]
    (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (Fin s)), Q ≠ 0 → Q ∈ IsSubmoduleAbsLePred p _ K 1 k → ∃ (m : ℕ) (J : Fin m → CombinatoricsGraphNs4
        fun _ : Fin s =>
      n) (A : Fin m → WittSubspaceNs940.WittMvpolyPolyStruct12 K n (Fin s)) (h : MvPolynomial (Fin s) K), h ≠ 0 ∧
          h.totalDegree ≤ e ∧
      IsPolynomialRingsExistsPred102 p _ K h = ∑ i, A i * D p K (J i) Q ∧ ∀ i, deg_ne_lem p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧
              A i ∈ IsSubmoduleAbsLePred p _ K 1 e

end Rational

section Covers
open Polynomial

def IsWittTeichmullerDerivExistsPred4 : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
  (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, WittSubspaceNs626.WittSubspaceCharPNs p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
        WittSubspaceNs626.WittSubspaceCharPNs p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    WittSubspaceNs626.WittSubspaceCharPNs p K n x c (WittVector.teichmuller p u) → WittSubspaceNs626.WittSubspaceCharPNs p K n x
        c' θ

def IsWittPrimeCoeffExistsPred10 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤
  G (N + M + k) ∧ 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω)
      (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : CoreArithmeticNs16 K fun _ : ζ => n),
    (∀ i, (WittSubspaceNs626.derivProdDef ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j =
        x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ IsSubmoduleAbsLePred p _ K 1 k →
    ∑ i, (WittSubspaceNs626.derivProdDef ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈
        WittSubspaceNs626.wittSubmoduleWittDef_2 p K n x k'

def IsWittMvpolyPolyExistsPred4 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧
  0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
        (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.ConvexMeasureNs2102 I →
            WittSubspaceNs626.WittMvpolyPolyStruct34 E τ →
    WittSubspaceNs626.MvpolyPolyStruct248 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (AlgClosureLoc6 p)) (e :
        ℕ), IsMvpolyPolyPropPred66 I c →
      IsWittPrimePropPred2 𝒜 p n k e c → IsWittPrimePropPred2 ℬ p n k' e c
end Covers

def MatrixLinearNs1300 (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → P G'

structure CombinatoricsGraphNs718 : Prop where
  height : MatrixLinearNs1300 Arithmetic2.V.EffectiveForm.IsSumLePred28
  mvpolyPolyDef_276 : MatrixLinearNs1300 WittSubspaceNs86.MvpolyPolyCoeffStruct52
  residue : MatrixLinearNs1300 WittSubspaceNs86.FinrankStruct148
  short : MatrixLinearNs1300 WittSubspaceNs86.IsFinrankMatrixLogExistsPred4
  algebra : MatrixLinearNs1300 WittSubspaceNs86.IsMvpolyPolyPrimeExistsPred60
  witt_mvpoly_poly_le_lem_6 : MatrixLinearNs1300 WittSubspaceNs86.IsWittMvpolyPolyExistsPred24
  merge : MatrixLinearNs1300 WittSubspaceNs86.InfPlaceFinPlaceStruct8
  mvpolyPolyDef_368 : MatrixLinearNs1300 WittSubspaceNs86.IsNatDegExistsPred10
  weights : MatrixLinearNs1300 WittSubspaceNs86.IsMvpolyPolyExistsPred22
  base : MatrixLinearNs1300 WittSubspaceNs86.IsMvpolyPolyNatDegExistsPred16
  wittWittDef_4 : MatrixLinearNs1300 WittSubspaceNs86.WittMvpolyPolyStruct8
  input : MatrixLinearNs1300 IsWittPrimeNatDegLePred

def IsWittSubspaceEqPred780 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → IsWittSubspaceLePred112 G → MvpolyPolyCoeffStruct18 G'
def IsWittSubspaceLePred122 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  MvpolyPolyCoeffStruct18 G → WittSubspaceNs86.IsMvpolyPolyPrimeExistsPred60 G → WittSubspaceNs86.IsFinrankMatrixLogExistsPred4 G →
      WittSubspaceNs86.MvpolyPolyCoeffStruct52 G →
      IsMvpolyPolyExistsPred18 a G'
def PolynomialRingsNs1112 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → WittSubspaceNs86.IsWittMvpolyPolyExistsPred24 G →
    WittSubspaceNs86.MvpolyPolyCoeffStruct52 G →
  IsMvpolyPolyExistsPred18 a G → IsMvpolyPolyExistsPred320 a G'
def IsWittSubspaceEqPred180 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → IsMvpolyPolyExistsPred320 a G → WittSubspaceNs86.InfPlaceFinPlaceStruct8 G →
  WittSubspaceNs86.IsNatDegExistsPred10 G → IsWittPrimeNatDegLePred G → WittSubspaceNs86.MvpolyPolyCoeffStruct52 G →
      Arithmetic2.V.EffectiveForm.IsSumLePred28 G →
      IsMvpolyPolyIdealLePred20 a G' (· = 1)
def IsWittSubspaceEqPred502 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → IsWittTeichmullerDerivExistsPred4 a G'
def IsWittSubspaceEqPred1424 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → IsWittTeichmullerDerivExistsPred4 a G → IsWittPrimeCoeffExistsPred10 a G'
def IsWittSubspaceEqPred996 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → IsWittPrimeCoeffExistsPred10 a G → IsWittMvpolyPolyExistsPred4 a G'
def IsWittSubspaceEqPred794 : Prop := WittSubspaceNs86.IsMvpolyPolyIdealLtPred4 → ∀ a G G', CoreArithmeticNs24 a G G' →
    WittSubspaceNs86.IsMvpolyPolyExistsPred22 G →
  WittSubspaceNs86.IsMvpolyPolyNatDegExistsPred16 G → IsWittMvpolyPolyExistsPred4 a G → IsMvpolyPolyIdealLePred20 a G (· = 1) →
      IsMvpolyPolyIdealLePred20 a G' fun _ => True
def IsWittSubspaceLePred74 : Prop := ∀ a i b Q, (coreArithmeticDef_1626 a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (coreArithmeticDef_1626 a)^[i + 1] b

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138

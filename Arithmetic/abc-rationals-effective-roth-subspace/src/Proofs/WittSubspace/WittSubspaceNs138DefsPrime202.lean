import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170Part2
import Proofs.CoreArithmetic.WittSubspaceDegreeNs4Sum180
import Proofs.WittSubspace.WittSubspaceNs940WittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs940CoreArithmeticNs1198

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V.EffectiveForm
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def primeDef_202 (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def WittSubspaceWeightNs2 {ι S : Type} [CommRing S] (w : ℕ) (P : CoreArithmeticNs16 S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => primeDef_202 p m v.1.2) a

def poly_tot_deg_mem_of_mvpoly_lem {ι S : Type} [CommRing S] (w : ℕ) (P : CoreArithmeticNs16 S fun _ : ι => m + 1) : CoreArithmeticNs16 S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => primeDef_202 p m v.1.2) w P

def matrix_linear_prop_of_mvpoly_poly_lem_16 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (CoreArithmeticNs16 S fun _ : ι => m + 1) →ₐ[S] CoreArithmeticNs16 S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S) (Q :
    WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) :
    CoreArithmeticNs16 S fun _ : ι => m + 1 := ev K _ (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) x + threeSiteGhzOrWittVar p _ S) Q

def PolynomialRingsNs100 {ι κ S : Type} [Fintype κ] [CommRing S] (x : ArtinGaloisNs1088 p ι S) (J : ι → κ → S)
    (x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : κ => m + 1)) : Prop :=
        ∀ v : ConvexMeasureNs106 fun _ : ι => m + 1, WittSubspaceWeightNs2 p m (primeDef_202 p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X v))

def IsWittSubspacePropPred36 (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', PolynomialRingsNs100 p m x J x' ∧ ∀ f : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι, ev K _ x f = 0
        →
        WittSubspaceWeightNs2 p m t (ev K _ x' f)

def matrixDetDerivDef {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def IsWittMvpolyPropPred12 (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) (σ
        ⊕ ν)) : Prop :=
  ∃ E : ℕ, (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p
      (fun _ : σ ⊕ ν => m + 1) K) (matrixDetDerivDef ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i =>
        WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ IsSubmoduleAbsLePred4 p (fun _ : ν => m + 1) K 1 θ})

def IsWittCoeffProdExistsPred (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι)
    (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : ArtinGaloisNs1088 p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, WittSubspaceNs940.IsCoeffWittLtPred (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def WittSubspaceNs18 {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def IsWittMvpolyPropPred10 (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, absDef_436 p a l ≤ (D + 1) * p ^ m) ∧ IsWittMvpolyPropPred12 p m K ρ θ Q ∧
    ∀ e ε N, WittSubspaceNs18 p D W e ε N → IsWittCoeffProdExistsPred p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def IsPrimeLePred66 : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
  0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * WittSubspaceDegreeNs4.sumDef_180 p (m := 2 ^ l) x
      (fun b => Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b +
          (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
          16 * WittSubspaceDegreeNs4.sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)

def IsComputableCardExistsPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
  64 * s * H ≤ 2 ^ 2 ^ y → ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p
          i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard
          <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def IsWittMvpolyPolyExistsPred18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin s) K) s m, (∀ v, PolynomialRingsNs1934
      (WittSubspaceNs940.wittSubspaceDef_150 p) (WittSubspaceNs940.wittSubspaceDef_150 p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * WittSubspaceNs940.wittSubspaceDef_150 p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : ArtinGaloisNs1088 p (Fin s) A) (v : Fin s × Fin m),
      (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (Matrix.of
          fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * WittSubspaceNs940.wittSubspaceDef_150 p v) *
        (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def IsWittMvpolyPolyExistsPred44 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
    (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y → ∃ Q, IsWittMvpolyPropPred10 p (2 ^ l) K ρ (l + 10 * g + 10)
        (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q

def IsPrimeEqPred86 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι S) (J : ι → κ → S)
      (x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : κ => m + 1)) (w : ℕ),
  WittSubspaceWeightNs2 p m w (shift p m x Q) → PolynomialRingsNs100 p m x J x' →
    WittSubspaceWeightNs2 p m w (ev K _ x' Q) ∧ poly_tot_deg_mem_of_mvpoly_lem p m w (ev K _ x' Q) = matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q))

def IsWittTeichmullerMvpolyEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : ArtinGaloisNs1088 p ι S) (J : ι → κ → S), (PolynomialRingsNs100 p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S k) ∧
    ∀ x', PolynomialRingsNs100 p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      PolynomialRingsNs100 p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def IsWittMvpolyPolyExistsPred8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : ArtinGaloisNs1088 p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, WittSubspaceNs940.IsCoeffWittLtPred (m + 1) (eval x (ρ i)) 0) →
  IsMvpolyPolyPropPred238 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', PolynomialRingsNs100 p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        WittSubspaceWeightNs2 p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def WittSubspaceWeightNs4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : ArtinGaloisNs1088 p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, WittSubspaceNs940.IsCoeffWittLtPred (m + 1) (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (ρ i)) 0) →
  IsMvpolyPolyPropPred238 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    IsWittSubspacePropPred36 p m K x J

def PolynomialRingsNs112 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) (x : ArtinGaloisNs1088
      p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  WittSubspaceWeightNs2 p m w (shift p m x Q) → IsWittSubspacePropPred36 p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          matrix_linear_prop_of_mvpoly_poly_lem_16 p m ν ((poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def IsWittMvpolyPolyNeZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) (σ ⊕ ν)) (x
      : ArtinGaloisNs1088 p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), IsWittMvpolyPropPred12 p m K ρ θ Q →
      (∀ i, WittSubspaceNs940.IsCoeffWittLtPred (m + 1) (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (ρ i)) 0) →
  (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
    WittSubspaceWeightNs2 p m w (shift p m x Q) → ∀ I ∈ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l => Sum.elim (v l) fun k => if l =
      .inr k then c k else 0) (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q))).support, θ * p ^ m ≤ ∑ k,
          absDef_436 p I (.inr k)

def CoreArithmeticNs3920 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : CoreArithmeticNs16 S fun _ : Fin n => m + 1)
  (I : CombinatoricsGraphNs4 fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (absDef_436 p I') ≤ toLex (absDef_436 p I)) →
  (∀ i j, j < i → a i j = 0) → (matrix_linear_prop_of_mvpoly_poly_lem_16 p m a P).coeff I = (∏ i, a i i ^ absDef_436 p I i) * P.coeff I

def WittSubspaceWeightsNs6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : CombinatoricsGraphNs4
      fun _ : μ => m + 1),
  IsWittCoeffProdExistsPred p m K Q D k e ε N → deg_ne_lem p 1 I ≤ θ →
    ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
        ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : ArtinGaloisNs1088 p ι Ω) (u : WittVector p Ω)
            (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      WittSubspaceWeightNs2 p m w (shift p m x Q) → Finsupp.weight (fun v => primeDef_202 p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
          (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev ArtinGaloisNs64 (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def CombinatoricsGraphNs42 {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l

def WittSubspaceHelpersNs : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) (σ ⊕
      Fin r))
  (x : ArtinGaloisNs1088 p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), IsWittMvpolyPropPred10 p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (ρ i) = 0) → (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (IsWittSubspacePropPred36 p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ IsSubmoduleAbsLePred p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
    ev K _ (Sum.elim x ν) Q' ≠ 0 ∧ ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), WittSubspaceNs18 p D W e ε N →
      ¬ (p : ℤ) ∣ e₀ → ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : ArtinGaloisNs64 (σ ⊕ Fin r) r' r => m + 1) K 1
        (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ), ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω']
            [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : ArtinGaloisNs1088 p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := ArtinGaloisNs1088.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          CombinatoricsGraphNs42 (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def IsWittSubspaceExistsPred136 (p : ℕ) [Fact p.Prime] : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p →
  ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
    WittSubspaceDegreeNs4.sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
    WittSubspaceDegreeNs4.sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
    ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * WittSubspaceDegreeNs4.sumDef_180 p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b) ≤
        4 * WittSubspaceDegreeNs4.sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * WittSubspaceDegreeNs4.sumDef_180 p (m := 2 ^ l) x
          (fun b => Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b + y * p ^ 2 ^ l <
            l * p ^ 2 ^ l) ≤
        2 * WittSubspaceDegreeNs4.sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)

def IsSubmoduleCoeffMemPred (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : Prop :=
  ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m),
    (∀ N, PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) N Q →
        PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) N (WittSubspaceNs940.prime_prop_lem_6 p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (WittSubspaceNs940.prime_prop_lem_6 p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (WittSubspaceNs940.prime_prop_lem_6 p R m e i₀ Q) =
          eval₂ f (fun v => ((WittSubspaceNs940.IsWittAbsLtPred p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else WittSubspaceNs940.IsWittAbsLtPred p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q

def IsPrimeEqPred84 : Prop := (∀ (p : ℕ) [Fact p.Prime], IsWittSubspaceExistsPred136 p) → IsPrimeLePred66 → IsComputableCardExistsPred
def IsPrimeEqPred88 : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  IsSubmoduleCoeffMemPred p K ∧ WittSubspaceNs940.SubmoduleCoeffStruct p K ∧ WittSubspaceNs940.WittSubspaceUniversalNs2 p K ∧
      WittSubspaceNs940.SubmoduleCoeffStruct2 p K) → IsComputableCardExistsPred →
  IsWittMvpolyPolyExistsPred18 → IsWittMvpolyPolyExistsPred44
def IsWittSubspaceEqPred348 : Prop := IsWittTeichmullerMvpolyEqPred → IsWittMvpolyPolyExistsPred8
def IsWittSubspaceEqPred846 : Prop := IsWittMvpolyPolyExistsPred8 → WittSubspaceWeightNs4
def IsCoreArithmeticEqPred1314 : Prop := IsWittTeichmullerMvpolyEqPred → IsPrimeEqPred86 → PolynomialRingsNs112
def IsWittSubspaceEqPred882 : Prop := IsWittTeichmullerMvpolyEqPred → IsPrimeEqPred86 → IsWittMvpolyPolyExistsPred8 → IsWittMvpolyPolyNeZeroPred
def IsWittSubspaceEqPred1086 : Prop := IsWittTeichmullerMvpolyEqPred → IsPrimeEqPred86 → WittSubspaceWeightsNs6
def IsWittSubspaceEqPred456 : Prop := PolynomialRingsNs112 → IsWittMvpolyPolyNeZeroPred → CoreArithmeticNs3920 → WittSubspaceWeightsNs6 →
    WittSubspaceHelpersNs

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138

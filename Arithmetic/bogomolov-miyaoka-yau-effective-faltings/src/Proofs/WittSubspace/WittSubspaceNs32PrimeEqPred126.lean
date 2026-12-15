module
public import Proofs.WittSubspace.WittSubspaceNs32PointsSum32

@[expose] public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Polynomial NumberField

def IsPrimeEqPred126 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R] (a b : R),
    (p : R) * sumDef_32 p a b = a ^ p + b ^ p - (a + b) ^ p

def IsPrimeEqPred8 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R],
    (∀ (S : Type) [CommRing S] (f : R →+* S) (a b : R), f (sumDef_32 p a b) = sumDef_32 p (f a) (f b)) ∧
    (∀ a b : R, sumDef_32 p a b = sumDef_32 p b a) ∧
    (∀ c a b : R, sumDef_32 p (c * a) (c * b) = c ^ p * sumDef_32 p a b) ∧
    (∀ r b s : R, sumDef_32 p r b + sumDef_32 p s (r + b) = sumDef_32 p s r + sumDef_32 p (s + r) b) ∧
    ∀ b d : R, (sumDef_32 p (X - C b) (C d)).natDegree ≤ p

def IsWittSubspaceEqPred280 : Prop := IsPrimeEqPred126 → IsPrimeEqPred8

def IsWittPrimeCoeffEqPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (x y : WittVector p R),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + sumDef_32 p (x.coeff 0) (y.coeff 0) ∧
      (x * y).coeff 1 =
        x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1

def IsWittSubspaceEqPred946 : Prop := IsPrimeEqPred126 → IsWittPrimeCoeffEqPred2

def IsWittPrimeCoeffNeZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (b ρ : WittVector p k), ρ.coeff 0 ≠ 0 →
    coeffWittDef p (b + ρ) - coeffWittDef p b = C (ρ.coeff 0 ^ p) *
      (C (coeffDef_40 p ρ) + (sumDef_32 p (X - 1 : k[X]) 1).comp (C (ρ.coeff 0)⁻¹ * (X - C (b.coeff 0))))

def IsWittSubspaceEqPred28 : Prop := IsPrimeEqPred8 → IsWittPrimeCoeffEqPred2 → IsWittPrimeCoeffNeZeroPred

def IsWittPrimeCoeffNeZeroPred8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (u y y' ρ : WittVector p k)
    (m n : ℕ), u.coeff 0 ≠ 0 → ρ * u ^ m = u ^ n * y → y * y' = u →
      u.coeff 0 ^ p * coeffDef_40 p ρ = ((n : k) - m) * u.coeff 1 + y'.coeff 0 ^ p * y.coeff 1

def IsWittSubspaceEqPred938 : Prop := IsWittPrimeCoeffEqPred2 → IsWittPrimeCoeffNeZeroPred8

def SumProdStruct8 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : CoreArithmeticNs1146 k A),
    (∀ (n : ℕ) (z : ℤ), (z : A) ∈ F.level n) ∧
    (∀ (m j : ℕ) (a : A), a ∈ F.level m → a ^ j ∈ F.level (j * m)) ∧
    ∀ (α : Type) (s : Finset α) (f : α → A) (e : α → ℕ), (∀ i ∈ s, f i ∈ F.level (e i)) →
      ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i)

def MonoStruct : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : CoreArithmeticNs1146 k A),
    Monotone (submoduleDef_124 F) ∧ (1 : A[X]) ∈ submoduleDef_124 F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ submoduleDef_124 F m → H ∈ submoduleDef_124 F n →
        G * H ∈ submoduleDef_124 F (m + n)

def NatDegStruct16 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : CoreArithmeticNs1146 k A),
    (X : A[X]) ∈ submoduleDef_124 F 1 ∧
    (∀ (n : ℕ) (a : A), a ∈ F.level n → C a ∈ submoduleDef_124 F n) ∧
    (∀ (n : ℕ) (G : ℤ[X]), G.natDegree ≤ n → G.map (Int.castRingHom A) ∈ submoduleDef_124 F n) ∧
    (∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ submoduleDef_124 F n → G.eval b ∈ F.level n) ∧
    ∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ submoduleDef_124 F n →
      G /ₘ (X - C b) ∈ submoduleDef_124 F n

def IsWittSubspaceEqPred854 : Prop := SumProdStruct8 → NatDegStruct16

def CardProdStruct : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : CoreArithmeticNs1146 k A) (α : Type)
    (s : Finset α) (b ν : α → A) (Q : A[X]) (r e e' : ℕ), s.card ≤ r → Q ∈ submoduleDef_124 F e →
    (∀ i ∈ s, ν i ∈ F.level e') → (∀ i ∈ s, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ submoduleDef_124 F (r * (e + e')), (∏ i ∈ s, (X - C (b i))) ∣ 1 - V * Q

def IsWittSubspaceEqPred176 : Prop := MonoStruct → NatDegStruct16 → CardProdStruct

def IsPrimeExistsPred56 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [CharP k p] [CommRing A] [Algebra k A]
    (F : CoreArithmeticNs1146 k A) (P Q V : A[X]) (c e : ℕ), V ∈ submoduleDef_124 F c →
    Q ∈ submoduleDef_124 F e → P ∣ 1 - V * Q →
      ∃ V' ∈ submoduleDef_124 F (4 * p * (c + e)), P ^ (p + 1) ∣ 1 - V' * Q ^ (p + 1)

def IsWittSubspaceEqPred1242 : Prop := SumProdStruct8 → MonoStruct → NatDegStruct16 → IsPrimeExistsPred56

def SumStruct16 : Prop :=
  ∀ (k B : Type) [CommRing k] [CommRing B] [Algebra k B] (G : CoreArithmeticNs1146 k B) (σ : Type)
    [Fintype σ] [DecidableEq σ] (n : σ → ℕ) (χ : σ → ℕ → B) (τ : (σ → ℕ) → B) (c₀ c₁ : ℕ),
    (∀ c i, i < n c → χ c i ∈ G.level c₀) →
    (∀ (β : σ → ℕ) (c : σ), τ (β + Pi.single c (n c)) =
      -∑ i ∈ Finset.range (n c), χ c i * τ (β + Pi.single c i)) →
    (∀ β : σ → ℕ, (∀ c, β c < n c) → τ β ∈ G.level c₁) →
      ∀ β : σ → ℕ, τ β ∈ G.level (c₁ + c₀ * ∑ c, β c)

def IsWittSubspaceMemPred : Prop :=
  (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : CoreArithmeticNs1146 k A) (L : List A)
    (G : A[X]) (n : ℕ), (∀ b ∈ L, b ∈ F.level 1) → G ∈ submoduleDef_124 F n →
      absDef_324 L G ∈ F.level n) ∧
  ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (L : List A) (G : A[X]),
    f (absDef_324 L G) = absDef_324 (L.map f) (G.map f)

def IsWittSubspaceEqPred574 : Prop := NatDegStruct16 → IsWittSubspaceMemPred

def WittSubspaceStruct150 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    WittSubspaceStruct122 k R x B → ∀ L : List k, L ≠ [] → (∀ b ∈ L, b ∈ B) →
      R (L.map fun b => x - algebraMap k K b).prod⁻¹ = if L.length = 1 then 1 else 0

def WittSubspaceStruct208 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    WittSubspaceStruct122 k R x B → ∀ (L : List k) (G : k[X]), (∀ b ∈ L, b ∈ B) →
      R (aeval x G / aeval x (wittSubspaceDef_916 L)) = absDef_324 L G

def IsWittSubspaceEqPred1320 : Prop := WittSubspaceStruct150 → WittSubspaceStruct208

def WittSubspaceStruct138 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    WittSubspaceStruct122 k R x B → ∀ (L : List k) (G V Q : k[X]), (∀ b ∈ L, b ∈ B) →
      (∀ b ∈ B, Q.eval b ≠ 0) → wittSubspaceDef_916 L ∣ 1 - V * Q →
        R (aeval x G / (aeval x (wittSubspaceDef_916 L) * aeval x Q)) = absDef_324 L (G * V)

def IsWittSubspaceEqPred700 : Prop := WittSubspaceStruct208 → WittSubspaceStruct138

def SumStruct128 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ι : Type) (res : k → K →ₗ[k] k) (t : K),
    (∀ c, WittSubspaceStruct122 k (res c) t {c}) → ∀ (a : ι → k) (s : Finset ι) (b ρ : k),
      Set.InjOn a s → ρ ≠ 0 →
        WittSubspaceStruct122 k (ρ⁻¹ • ∑ i ∈ s, res (a i)) ((t - algebraMap k K b) / algebraMap k K ρ)
          ((fun i => (a i - b) / ρ) '' s)

def InjCardStruct : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      IsCardExistsPred48 v a (Fintype.card ι) ∧ (IsNonarchimedean v → IsCardExistsPred48 v a 1)

def InjStruct18 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L) (inf_place_fld_8 κ : ℝ), Function.Injective a → inf_place_fld_8 ≤ κ → IsCardExistsPred48 v a inf_place_fld_8 →
    (∀ x y : L, v y ≤ inf_place_fld_8 * v x → v (x + y) ≤ κ * v x) →
      ∀ i, ArtinGaloisNs2378 (IsAbsNePred12 v a κ) Finset.univ i

def InjStruct48 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a → IsNonarchimedean v →
      ∀ i, ArtinGaloisNs2378 (IsAbsNePred12 v a 1) Finset.univ i

def InjCardStruct4 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      ∀ i, ArtinGaloisNs2378 (IsAbsNePred12 v a (Fintype.card ι + 1)) Finset.univ i

def InjStruct8 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r : ι × ι × ι × ι → R)
      (T : Finset ι) (i j l : ι), (wittSubspaceDef_452 r T i j l).map f = wittSubspaceDef_452 (f ∘ r) T i j l) ∧
    (∀ (k : Type) [Field k] (a : ι → k) (T : Finset ι) (i j l l' : ι), Function.Injective a →
      i ≠ j → i ∈ T → l ≠ l' →
        (wittSubspaceDef_452 (wittSubspaceDef_328 a) T i j l').eval (wittSubspaceDef_328 a (l, i, j, i)) *
          (if l' ∈ T then wittSubspaceDef_328 a (j, i, l, l') else wittSubspaceDef_328 a (l', i, l', l)) = 1) ∧
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (a : ι → k) (T : Finset ι) (i j l : ι)
      (t : K), Function.Injective a → i ≠ j → i ∈ T →
        aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
            (wittSubspaceDef_452 (wittSubspaceDef_328 a) T i j l) =
          if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
          else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i)) ∧
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : CoreArithmeticNs1146 k A)
      (r : ι × ι × ι × ι → A) (T : Finset ι) (i j l : ι),
      (l ∈ T → r (l, i, j, i) ∈ F.level 1) → (l ∉ T → r (j, i, l, i) ∈ F.level 1) →
        wittSubspaceDef_452 r T i j l ∈ submoduleDef_124 F 2

def IsWittPrimeInjEqPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (ι : Type) [Fintype ι]
    [DecidableEq ι] (Ω : Type) (F : CoreArithmeticNs1146 k (Ω → k)) (a : ι → Ω → WittVector p k)
    (K : Ω → Type) [∀ ω, Field (K ω)] [∀ ω, Algebra k (K ω)] (t H : ∀ ω, K ω)
    (res : ∀ ω, k → K ω →ₗ[k] k) (ub : Ω → k) (Q : Set (ι × ι × ι × ι)) (n : ℕ),
    (∀ ω, Function.Injective fun l => (a l ω).coeff 0) →
    (∀ ω c, WittSubspaceStruct122 k (res ω c) (t ω) {c}) →
    (∀ q ∈ Q, (fun ω => wittSubspaceDef_328 (fun l => (a l ω).coeff 0) q) ∈ F.level 1) →
    ub ∈ F.level p →
    (∀ i j, i ≠ j → (fun ω => ub ω * coeffDef_40 p (a j ω - a i ω)) ∈ F.level (2 * p)) →
    (∀ T i j, ComplexAnalyticNs64 Q T i j → ∃ G ∈ submoduleDef_124 F n, ∀ ω,
      H ω * algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0) ^ (p + 1) *
          aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
              algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
            (mvpolyPolyCoeffDef_46 (wittSubspaceDef_328 fun l => (a l ω).coeff 0) T i j) ^ (p + 1) =
        aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
            algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
          (G.map (Pi.evalRingHom (fun _ => k) ω))) →
    ∀ T i, ArtinGaloisNs2378 Q T i →
      (fun ω => ub ω * ∑ l ∈ T, res ω ((a l ω).coeff 0)
          (H ω * aeval (t ω) (coeffWittDef p (a l ω) - coeffWittDef p (a i ω)))) ∈
        F.level (n + (20 * Fintype.card ι ^ 2 + 3) * p)

def IsWittSubspaceEqPred244 : Prop :=
  IsPrimeEqPred8 → IsWittPrimeCoeffEqPred2 → IsWittPrimeCoeffNeZeroPred → SumProdStruct8 → MonoStruct →
    NatDegStruct16 → CardProdStruct → IsPrimeExistsPred56 → IsWittSubspaceMemPred → WittSubspaceStruct138 →
      SumStruct128 → InjStruct8 → IsWittPrimeInjEqPred

def InfPlaceFinPlaceFinrankStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (U q : ℕ), 0 < U → 0 < q →
    -(∑ v : InfinitePlace F, v.mult * Real.log (v ((U : F) / q)) +
        ∑ᶠ w : FinitePlace F, Real.log (w (1 / (U : F)))) =
      Module.finrank ℚ F * (Real.log q - 2 * Real.log U)

def IsLogAbsExistsPred6 : Prop :=
  ∀ (s x : ℝ) (R : ℕ), 0 < s → s < 1 → 0 < x → |Real.log x| ≤ R * |Real.log s| →
    ∃ e : ℤ, |e| ≤ R ∧ s ≤ x * s ^ (-e) ∧ x * s ^ (-e) ≤ 1

def InfPlaceFinPlaceLogHeightStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (μ : Type) [Fintype μ] (x : μ → F)
    (S : Finset (FinitePlace F)) (C₁ J : ℝ) (R n : ℕ), 0 < R → 0 < n → (∀ m, x m ≠ 0) →
    (∀ m, Height.logHeight₁ (x m) ≤ C₁ * J) →
    ∃ U : ℕ, 0 < U ∧ n ∣ U ∧
      (∀ w ∈ S, w (U : F) < 1 ∧ ∀ m, |Real.log (w (x m))| ≤ R * |Real.log (w (U : F))|) ∧
      (∀ v : InfinitePlace F, 1 < v (U : F) ∧
        ∀ m, |Real.log (v (x m))| ≤ R * Real.log (v (U : F))) ∧
      Real.log U ≤ 2 * Fintype.card μ * C₁ * J / R +
        ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + Real.log n + Real.log 3

def IsLogExpExistsPred2 : Prop :=
  ∀ (k : ℕ) (lam δ J : ℝ), 0 < k → 0 < δ → 0 ≤ J → Real.exp (δ * J) ≤ lam →
    ∃ q : ℕ, 1 ≤ q ∧ lam ≤ (q : ℝ) ^ (2 * k) ∧ (q : ℝ) ^ (2 * k) ≤ 4 ^ k * lam ∧
      δ * J / (2 * k) ≤ Real.log q ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → Real.exp (C₀ * J) ≤ (q : ℝ) ^ ⌈2 * k * C₀ / δ⌉₊

def IsLogExpExistsPred : Prop :=
  ∀ (k : ℕ) (δ J : ℝ), 0 < k → 4 * k * Real.log 2 ≤ δ * J →
    ∃ q : ℕ, 2 ≤ q ∧ Real.exp (δ * J / (4 * k)) ≤ q ∧ (q : ℝ) ^ (2 * k) ≤ Real.exp (δ * J) ∧
      Real.exp (δ * J) ≤ (q : ℝ) ^ (4 * k)

def IsWittSubspaceEqPred432 : Prop := IsLogExpExistsPred2 ∧ IsLogExpExistsPred

end Arithmetic2.CurveReduction.WittSubspaceNs32

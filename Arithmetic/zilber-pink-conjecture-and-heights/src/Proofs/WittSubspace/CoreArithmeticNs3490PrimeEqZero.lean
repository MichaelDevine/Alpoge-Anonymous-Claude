import Proofs.WittSubspace.CoreArithmeticNs3490WittWitt2

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
  PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586 MvPolynomial

def IsPrimeEqZeroPred18 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (A : Type) [CommRing A], (p : A) = 0 → ∀ (z : ArtinGaloisNs1088 p ι A) (l : ι) (i : ℕ) (x : A),
    ev A dep z (computable_abs_exists_lem p dep c l i x) = coeffSumProdDef c (dep l) (wittWittDef_2 p i (z l)) x

def WittSubspaceNs258 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ), wittProdDef dep c K (wittDef_82 p K z) = prodDef_148 p dep c K z

def IsPrimeEqPred20 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [CommRing K] (y : ArtinGaloisNs1088 p ι K), c 0 = 1 → constantCoeff (wittProdDef dep c K y) = 1

def IsPrimeProdEqZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (ν : ι → ℕ → A) (M : ℕ),
    c 0 = 1 → (∀ l i, dep l ≤ i → ν l i = 0) → (∀ l, dep l ≤ M) → ∀ y : ArtinGaloisNs1088 p ι K,
      gen dep K ν (wittProdDef dep c K y) =
        ev A dep (ArtinGaloisNs1088.map (algebraMap K A) y) (∏ l, ∏ i ∈ Finset.range M, computable_abs_exists_lem p dep c l i (ν l i))

def IsSubmodulePrimeAbsExistsPred : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] (c : ℕ → ℕ), WittWittStruct p c → ∀ N : ℝ, N ≤ p →
    ∃ π : CoreArithmeticNs16 K dep →ₗ[K] SubmoduleStruct50 p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : CombinatoricsGraphNs4 dep | S (matrixLinearDef_1284 p a)}).map π =
        poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (restrictSupport K {a : CombinatoricsGraphNs4 dep | ¬ S (absDef_436 p a)})) ∧
      ∀ (y : ArtinGaloisNs1088 p ι K) (B M : Submodule K (CoreArithmeticNs16 K dep)), B.map π = poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M →
        (B.map (LinearMap.mulLeft K (wittProdDef dep c K y))).map π =
          poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (M.comap (mvpoly_poly_eq_lem_4 dep K y).toLinearMap)

def WittSubspaceNs802 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [Infinite K] (A E : Type) [CommRing A] [Algebra K A] [Ring E]
  [Algebra K E] (D : ℕ) (t : CombinatoricsGraphNs4 (convexMeasureDef_112 dep) →₀ E) (ht : MatrixLinearCommNs p K t) (f : A →ₐ[K] E) (T : CoreArithmeticNs16 A (convexMeasureDef_112 dep)),
    WittWittStruct p c → (∀ I (β : ConvexMeasureNs106 dep), p ^ (D + β.1.2 + 1) ≤ absDef_436 p I β → t I = 0) → Function.Injective f →
    WittSubspaceFacNs p T → (∀ I, f (T.coeff I) = t I) →
    (∀ y : ArtinGaloisNs1088 p (ConvexMeasureNs106 dep) K, f (ev A (convexMeasureDef_112 dep) (ArtinGaloisNs1088.map (algebraMap K A) y) T) = val t y) →
    ∃ (n : ConvexMeasureNs106 dep → ℕ → A) (M : ℕ), WittSubspaceNs122 p (lin_indep_exists_lem ht f) D n ∧ (∀ β : ConvexMeasureNs106 dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ x : ArtinGaloisNs1088 p (ConvexMeasureNs106 dep) K, val t x =
        f (∏ β, ∏ i ∈ Finset.range M, coeffSumProdDef c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittWittDef_2 p i (x β))) (n β i))

def IsWittPrimeEqZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : ConvexMeasureNs1988 K A (ConvexMeasureNs106 dep → ℕ)) (D : ℕ)
  (n : ConvexMeasureNs106 dep → ℕ → A), WittSubspaceNs122 p F D n → WittWittStruct p c → ∀ (β : ConvexMeasureNs106 dep) (ξ : WittVector p K),
    wittProdWittDef c D n β ξ ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0

def IsWittPrimeProdLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : ConvexMeasureNs1988 K A (ConvexMeasureNs106 dep → ℕ)) (D : ℕ)
  (n : ConvexMeasureNs106 dep → ℕ → A), WittSubspaceNs122 p F D n → WittWittStruct p c → ∀ (β : ConvexMeasureNs106 dep) (ξ : WittVector p K) (M : ℕ),
    D + β.1.2 + 1 ≤ M →
    (∏ i ∈ Finset.range M, coeffSumProdDef c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittWittDef_2 p i ξ)) (n β i)) *
        wittProdWittDef c D n β ξ =
      ∏ k ∈ Finset.range (β.1.2 + 1),
        coeffSumProdDef c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittWittDef_2 p (D + k) ξ)) (n β (D + k))

def WittSubspaceNs174 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [PerfectRing K p] (A : Type) [CommRing A] [Algebra K A]
  (F : ConvexMeasureNs1988 K A (ConvexMeasureNs106 dep → ℕ)) (D : ℕ) (n : ConvexMeasureNs106 dep → ℕ → A), WittSubspaceNs122 p F D n → WittWittStruct p c →
    ∀ (y : ArtinGaloisNs1088 p ι K) (x : ArtinGaloisNs1088 p (ConvexMeasureNs106 dep) K),
      (∀ β : ConvexMeasureNs106 dep, wittWittDef_2 p (D + β.1.2) (x β) = wittWittDef_2 p (dep β.1.1 - 1) (y β.1.1)) →
      ev A dep (ArtinGaloisNs1088.map (algebraMap K A) y) (matrix_linear_eventually_lem_106 p c D n) =
        ∏ β : ConvexMeasureNs106 dep, ∏ k ∈ Finset.range (β.1.2 + 1),
          coeffSumProdDef c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittWittDef_2 p (D + k) (x β))) (n β (D + k))

def ArtinGaloisNs2558 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A]
  (F : ConvexMeasureNs1988 K A (ConvexMeasureNs106 dep → ℕ)) (D : ℕ) (n : ConvexMeasureNs106 dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A),
    WittSubspaceNs764 p c F D n M ν → WittSubspaceNs122 p F D n → WittWittStruct p c → ∀ y : ArtinGaloisNs1088 p ι K,
      ∏ β : ConvexMeasureNs106 dep, coeffSumProdDef c (dep β.1.1) (WittVector.map (algebraMap K A) (wittWittDef_2 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
          (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) - ev A dep (ArtinGaloisNs1088.map (algebraMap K A) y) (matrix_linear_eventually_lem_106 p c D n) ∈
        F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

def WittSubspaceNs1210 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] [PerfectRing K p] (c : ℕ → ℕ), WittWittStruct p c →
  ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ) (t : CombinatoricsGraphNs4 (convexMeasureDef_112 dep) →₀ E), MatrixLinearCommNs p K t →
    (∀ I (β : ConvexMeasureNs106 dep), p ^ (D + β.1.2 + 1) ≤ absDef_436 p I β → t I = 0) →
    ∃ (ϱ : CoreArithmeticNs16 K dep →ₐ[K] E) (ν : ConvexMeasureNs106 dep → E), Lift p K D t (prodDef_148 p dep c K) ϱ ν ∧
      ∀ (x : ArtinGaloisNs1088 p (ConvexMeasureNs106 dep) K) (y : ArtinGaloisNs1088 p ι K),
        (∀ β : ConvexMeasureNs106 dep, wittWittDef_2 p (D + β.1.2) (x β) = wittWittDef_2 p (dep β.1.1 - 1) (y β.1.1)) →
        ∃ J ∈ abs_exists_lem_108 p K t (fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2)),
          ϱ (wittProdDef dep c K y) - val t x * J ∈ abs_exists_lem_108 p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490

import Proofs.MatrixLinear.CoreArithmeticNs2264Sum10

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

set_option linter.unusedVariables false

def FinrankLinIndepSubmoduleStruct2 : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V)
  (W : Submodule L V), MatrixLinearCommNs e ζ T W → ∑ j ∈ range e, sumDef_10 ζ T W j = finrank L W ∧
  ⨆ j ∈ range e, W ⊓ T.eigenspace (ζ ^ j) = W ∧
  ∀ (ι : Type) [Fintype ι] (v : ι → V) (k : ι → ℕ), LinearIndependent L v → (∀ i, v i ∈ W) →
    (∀ i, T (v i) = ζ ^ k i • v i) → ∑ i, ((k i % e : ℕ) : ℝ) / e ≤ submoduleSumSubmoduleDef e ζ T W ∧
      (Submodule.span L (Set.range v) = W → submoduleSumSubmoduleDef e ζ T W = ∑ i, ((k i % e : ℕ) : ℝ) / e ∧
        polynomial_rings_eq_lem_5700 e ζ T W = (univ.filter fun i => k i % e ≠ 0).card)

def SubmoduleStruct88 : Prop := ∀ (L V V' : Type) [Field L] [AddCommGroup V] [Module L V] [AddCommGroup V'] [Module L V']
  (e : ℕ) (ζ : L) (T : End L V) (T' : End L V') (W : Submodule L V) (f : V →ₗ[L] V'), MatrixLinearCommNs e ζ T W →
  (∀ v ∈ W, f (T v) = T' (f v)) → MatrixLinearCommNs e ζ T (W ⊓ LinearMap.ker f) ∧ MatrixLinearCommNs e ζ T' (W.map f) ∧
    ∀ j, sumDef_10 ζ T W j = sumDef_10 ζ T (W ⊓ LinearMap.ker f) j + sumDef_10 ζ T' (W.map f) j

def SubmoduleSumStruct : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (ζ : L) (T : End L V)
  (W : ι → Submodule L V), iSupIndep W → (∀ i, Module.Finite L (W i)) → (∀ i, ∀ v ∈ W i, T v ∈ W i) →
    ∀ j, sumDef_10 ζ T (⨆ i, W i) j = ∑ i, sumDef_10 ζ T (W i) j

def FinrankSubmoduleZmodStruct : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V) (o : ℕ)
  (W : ZMod (o + 2) → Submodule L V), MatrixLinearCommNs e ζ T (⨆ i, W i) → o + 2 ∣ e → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (i + 1)) → (finrank L ↥(⨆ i, W i) : ℝ) ≤ 4 * submoduleSumSubmoduleDef e ζ T (⨆ i, W i)

def CoreArithmeticNs168 : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (e : ℕ) (ζ : L)
  (T : End L V) (W : ι → Submodule L V) (σ : Equiv.Perm ι), MatrixLinearCommNs e ζ T (⨆ i, W i) → σ ^ e = 1 → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (σ i)) → ∃ B : ℝ, submoduleSumSubmoduleDef e ζ T (⨆ i, W i) = ∑ i with σ i = i, submoduleSumSubmoduleDef e ζ T (W i) + B ∧
    polynomial_rings_eq_lem_5700 e ζ T (⨆ i, W i) ≤ ∑ i with σ i = i, polynomial_rings_eq_lem_5700 e ζ T (W i) + 4 * B ∧
    ∑ i with σ i ≠ i, (finrank L (W i) : ℝ) ≤ 4 * B

def ConvexMeasureNs564 : Prop := ∀ (L α : Type) [Field L] (e : ℕ) (ζ : L) (E : Finset α) (log_eventually_lem_8 : α → α) (π : Equiv.Perm α),
  0 < e → IsPrimitiveRoot ζ e → π ^ e = 1 →
  (∀ β ∈ E, π β ∈ E ∧ log_eventually_lem_8 β ∈ E ∧ log_eventually_lem_8 β ≠ β ∧ log_eventually_lem_8 (log_eventually_lem_8 β) = β ∧ log_eventually_lem_8 (π β) = π (log_eventually_lem_8 β)) →
    polynomial_rings_eq_lem_5700 e ζ (LinearMap.funLeft L L π.symm) (absDef_100 L E log_eventually_lem_8) ≤
      4 * submoduleSumSubmoduleDef e ζ (LinearMap.funLeft L L π.symm) (absDef_100 L E log_eventually_lem_8) ∧
    ((E.filter fun β => π β ≠ β ∧ π β ≠ log_eventually_lem_8 β).card : ℝ) ≤ 8 * submoduleSumSubmoduleDef e ζ (LinearMap.funLeft L L π.symm) (absDef_100 L E log_eventually_lem_8)

def CoreArithmeticNs48 : Prop := ∀ (n D : ℕ) (m : ℕ → ℕ), 2 ≤ n → n ≤ 16 * (D + 1) → ∑ i ∈ range n, m i = D →
  (∀ i, 3 * n * m i ≤ 3 * n + 4 * D) → n * ∑ i ∈ Ico 1 n, m i ≤ 2000 * ∑ i ∈ range n, m i * i ∧
    (4000 ≤ D → 2 * n ≤ ∑ i ∈ range n, m i * i)

def IsCardSumExistsPred20 : Prop := ∀ (n r d g s : ℕ) (O : Finset ℕ), 0 < r → r < n → 0 < d → d + 2 = 2 * g + s →
  O.card + 1 = d + g → (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) → (∀ j, 1 ≤ j → j < d → j ∈ O) → (g = 1 → 2 ∈ O) →
  (n ≤ d ∨ (∃ o, o ∣ n ∧ n = d + o ∧ 2 ≤ s ∧ s - 1 ∣ n) ∨ (s = 1 ∧ (n ≤ 3 * d ∨ n ≤ 2 * d + 4))) →
    n ≤ r + ∑ j ∈ O, j * r % n ∨ (g = 1 ∧ d = 1 ∧ n ≤ 4 * r + ∑ j ∈ O, j * r % n) ∨
      (n = 3 ∧ s = 4 ∧ d = 2) ∨ (n = 2 ∧ s = 3 ∧ d = 1)

def CombinatoricsGraphNs26 : Prop := ∀ (L K K' : Type) [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K'] [MatrixLinearNs232 L K]
  [MatrixLinearNs232 L K'] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K'), X'.D (φ X.x) ≠ 0 ∧
  (∀ f, X'.D (φ f) = φ (X.D f) * X'.D (φ X.x)) ∧
  ∀ (P : Place L K) (P' : Place L K'), P' = P.convex_measure_le_lem_14 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ →
    (∀ q, q ≠ 0 → P'.nat_deg_exists_lem (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.nat_deg_exists_lem q + 2 * X.K P) ∧
    ∀ q, P.suppSumProdDef (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.polynomial_rings_exists_lem_18 / X'.D P'.polynomial_rings_exists_lem_18) ^ 2) = P.val (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2)

def ConvexMeasureNs1594 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K] (X : Frame L K),
  (∀ P : Place L K, arithmeticAction 1 P = P ∧ IsAbsExistsPred256 1 P = 1) ∧ pull X 1 = 1 ∧ ∀ φ ψ : K ≃ₐ[L] K,
    (∀ P, arithmeticAction (φ * ψ) P = arithmeticAction φ (arithmeticAction ψ P)) ∧ pull X (φ * ψ) = pull X φ * pull X ψ ∧
    (∀ n : ℕ, arithmeticAction (φ ^ n) = (arithmeticAction φ)^[n] ∧ pull X (φ ^ n) = pull X φ ^ n) ∧ Function.Bijective (arithmeticAction φ) ∧
    (∀ P f, (arithmeticAction φ P).nat_deg_exists_lem (φ f) = P.nat_deg_exists_lem f ∧ (arithmeticAction φ P).val (φ f) = P.val f) ∧
    (IsOfFinOrder φ → ∀ P, 0 < convex_measure_exists_lem_240 φ P ∧ convex_measure_exists_lem_240 φ P ∣ orderOf φ) ∧
    ∀ P, arithmeticAction φ P = P → (∀ f, f ≠ 0 → P.nat_deg_exists_lem (φ f / f) = 0 ∧ P.val (φ f / f) = IsAbsExistsPred256 φ P ^ P.nat_deg_exists_lem f) ∧
      (∀ q, q ≠ 0 → P.nat_deg_exists_lem (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = IsAbsExistsPred256 φ P ^ (P.nat_deg_exists_lem q + 2 * X.K P + 2)) ∧
      (arithmeticAction ψ P = P → IsAbsExistsPred256 (φ * ψ) P = IsAbsExistsPred256 φ P * IsAbsExistsPred256 ψ P)

def MatrixLinearStruct6 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K] (φ : K ≃ₐ[L] K)
  (P : Place L K), IsOfFinOrder φ → arithmeticAction φ P = P → IsPrimitiveRoot (IsAbsExistsPred256 φ P) (orderOf φ)

def SumStruct58 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∃ (h : ℕ) (Z : Finset (Place L K)), (∀ P, P ∈ Z ↔ convex_measure_exists_lem_240 φ P ≠ orderOf φ) ∧
    2 * (genus L K : ℤ) - 2 = orderOf φ * (2 * (h : ℤ) - 2) + ∑ P ∈ Z, (((orderOf φ / convex_measure_exists_lem_240 φ P : ℕ) : ℤ) - 1)

def ArtinGaloisNs22 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∀ Q, convex_measure_exists_lem_240 φ Q < orderOf φ → convex_measure_exists_lem_240 φ Q ≤ 2 * genus L K + 2 ∧
    ∀ P, arithmeticAction φ P = P → P ≠ Q → convex_measure_exists_lem_240 φ Q ≤ 2 * genus L K + 1

def IsMvpolyPolyPrimeSpectrumExistsPred2 : Prop := IsMatrixLinearPropPred28 fun L K _ _ _ _ E φ _ _ d s => ∃ (h : ℕ) (R : Finset (Place L K)),
  (d : ℤ) = orderOf φ * (2 * (h : ℤ) - 2) + ∑ Q ∈ R, ((orderOf φ : ℤ) - (1 - E Q) * convex_measure_exists_lem_240 φ Q) ∧
  (s : ℤ) = ∑ Q ∈ R, E Q * convex_measure_exists_lem_240 φ Q ∧ (∀ Q ∈ R, E Q = 1 ∨ convex_measure_exists_lem_240 φ Q < orderOf φ) ∧
  ∀ P, E P = 1 → arithmeticAction φ P = P → P ∈ R

def IsMatrixLinearLePred48 : Prop := IsMatrixLinearPropPred28 fun _ _ _ _ _ _ _ φ _ _ d _ => orderOf φ ≤ 16 * d

def IsMatrixLinearExistsPred2 : Prop := IsMatrixLinearPropPred28 fun _ _ _ _ _ _ E φ _ _ d s => ∀ P, E P = 1 → arithmeticAction φ P = P → orderOf φ ≤ d ∨
  (∃ o, o ∣ orderOf φ ∧ orderOf φ = d + o ∧ ∃ Q, E Q = 1 ∧ s = convex_measure_exists_lem_240 φ Q + 1) ∨
  (s = 1 ∧ (orderOf φ ≤ 3 * d ∨ orderOf φ ≤ 2 * d + 4))

def FinrankLinIndepSubmoduleStruct : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K] (P : Place L K),
  (∀ (ι : Type) (v : ι → K), (∀ i, v i ≠ 0) → (Function.Injective fun i => P.nat_deg_exists_lem (v i)) → LinearIndependent L v) ∧
  ∀ W : Submodule L K, Module.Finite L W →
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.nat_deg_exists_lem q = j

def IsFinrankNeZeroPred8 : Prop := IsMatrixLinearPropPred28 fun L K _ _ _ X E φ e ζ d s => MatrixLinearCommNs e ζ (pull X φ) (X.R 2 E) ∧
  finrank L (X.R 2 E) + 1 = d + genus L K ∧ ((2 : ℤ) • X.K + E).deg_ne_lem + s = 2 * d ∧
  ∀ j, sumDef_10 ζ (pull X φ) (X.R 2 E) j ≠ 0 → e ∣ j * orderOf φ

def IsFinrankLePred46 : Prop := IsMatrixLinearPropPred28 fun L _ _ _ _ X E φ _ ζ _ _ => ∀ j,
  3 * orderOf φ * sumDef_10 ζ (pull X φ) (X.R 2 E) j ≤ 3 * orderOf φ + 4 * finrank L (X.R 2 E)

def ConvexMeasureConeNs24 : Prop := IsMatrixLinearPropPred28 fun _ _ _ _ _ X E φ e ζ d _ =>
  polynomial_rings_eq_lem_5700 e ζ (pull X φ) (X.R 2 E) ≤ 2000 * submoduleSumSubmoduleDef e ζ (pull X φ) (X.R 2 E) ∧
    (φ ≠ 1 → 5000 ≤ d → 2 ≤ submoduleSumSubmoduleDef e ζ (pull X φ) (X.R 2 E))

def WittSubspaceNs1140 : Prop := IsMatrixLinearPropPred28 fun L K _ _ _ X E _ _ _ d s => ∀ P, E P = 1 → ∃ O : Finset ℕ,
  O.card + 1 = d + genus L K ∧ (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) ∧ (∀ j, 1 ≤ j → j < d → j ∈ O) ∧
  (genus L K = 1 → 2 ∈ O) ∧ ∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.nat_deg_exists_lem q + 2 * X.K P + 2 = j

def ConvexMeasureNs280 : Prop := IsMatrixLinearPropPred28 fun _ _ _ _ _ X E φ e ζ _ _ => ∀ P k (O : Finset ℕ), arithmeticAction φ P = P → IsAbsExistsPred256 φ P = ζ ^ k →
  (∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.nat_deg_exists_lem q + 2 * X.K P + 2 = j) →
    ∑ j ∈ O, ((j * k % e : ℕ) : ℝ) / e ≤ submoduleSumSubmoduleDef e ζ (pull X φ) (X.R 2 E)

def MatrixLinearNs118 : Prop := IsMatrixLinearPropPred28 fun L K _ _ _ X E φ e ζ d _ => φ ≠ 1 → ∀ P (k : ℕ), E P = 1 → arithmeticAction φ P = P →
  IsAbsExistsPred256 φ P = ζ ^ k → 1 ≤ (k : ℝ) / e + submoduleSumSubmoduleDef e ζ (pull X φ) (X.R 2 E) ∨
    (genus L K = 1 ∧ d = 1 ∧ 1 ≤ 4 * ((k : ℝ) / e) + submoduleSumSubmoduleDef e ζ (pull X φ) (X.R 2 E)) ∨
    (1 / 4 ≤ (k : ℝ) / e ∧ ∃ Q, E Q = 1 ∧ convex_measure_exists_lem_240 φ Q = 3) ∨
    (1 / 2 ≤ (k : ℝ) / e ∧ φ ^ 2 = 1 ∧ ∃ Q, E Q = 1 ∧ convex_measure_exists_lem_240 φ Q = 2)

def SchemeSetting : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K] (X : Frame L K)
  (P Q : Place L K), genus L K = 0 → P ≠ Q →
  (∀ φ : K ≃ₐ[L] K, (arithmeticAction φ P = P → arithmeticAction φ Q = Q → IsAbsExistsPred256 φ P * IsAbsExistsPred256 φ Q = 1) ∧ (arithmeticAction φ P = Q → arithmeticAction φ Q = P → φ ^ 2 = 1)) ∧
  ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) = 1 ∧
    Q.val (y * (Q.polynomial_rings_exists_lem_18 / X.D Q.polynomial_rings_exists_lem_18) ^ 2) = 1

def MatrixLinearStruct170 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K] (X : Frame L K) (E : SchemesCurvesNs8 L K),
  (∀ P, E P = 0 ∨ E P = 1) → 0 < (X.K + E).deg_ne_lem → ∀ P, E P = 1 →
    ∃ q ∈ X.R 2 (E + .single P 1), P.val (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) = 1

def IsMatrixLinearIffPred14 : Prop := MatrixLinearStruct314 fun L _ S G e ζ _ => G.σ ^ e = 1 ∧ G.π ^ e = 1 ∧
  (∀ (k : ℕ) β, ((G.π ^ k) β).1 = (G.σ ^ k) β.1 ∧ (G.π ^ k) (S.matrix_linear_eq_lem_3368 β) = S.matrix_linear_eq_lem_3368 ((G.π ^ k) β)) ∧
  (∀ β, (G.π β ∈ S.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14) ∧ (G.π β ∈ S.coreArithmeticDef_324 ↔ β ∈ S.coreArithmeticDef_324)) ∧
  (∀ β ∈ S.coreArithmeticDef_324, S.log_eventually_lem_8 (G.π β) = G.π (S.log_eventually_lem_8 β)) ∧ (∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.ArtinGaloisNs1958 k i φ) ∧
  (∀ k i φ, G.ArtinGaloisNs1958 k i φ → (∀ ψ, G.ArtinGaloisNs1958 k i ψ → ψ = φ) ∧ (∀ m, G.ArtinGaloisNs1958 (k * m) i (φ ^ m)) ∧
    (0 < S.d i → SchemesCurvesNs12 (S.X i) (S.matrixLinearDef_696 i) φ e ζ (S.d i).toNat (S.val i))) ∧ ((∀ i, G.ConvexMeasureConeNs2 i) → G.Φ = 1)

def IsMatrixLinearMemPred46 : Prop := MatrixLinearStruct314 fun L _ S G e ζ _ => MatrixLinearCommNs e ζ G.T (S.CoreArithmeticStepNs2 2 0) ∧ G.T ^ e = 1 ∧
  (∀ i, ∀ q ∈ poly_tot_deg_mem_of_mvpoly_lem S i, G.T q ∈ poly_tot_deg_mem_of_mvpoly_lem S (G.σ i)) ∧
  (∀ i φ, G.ArtinGaloisNs1958 1 i φ → ∀ y, G.T (Pi.single i y) = Pi.single i (pull (S.X i) φ y)) ∧
  ∀ q ∈ S.CoreArithmeticStepNs2 2 0, ∀ β ∈ S.convexMeasureDef_14,
    (G.π β).2.val (G.T q (G.π β).1 * S.gen (G.π β) ^ (2 : ℤ)) = β.2.val (q β.1 * S.gen β ^ (2 : ℤ))

def CoreArithmeticNs2216 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L), S.IsMatrixLinearIffPred42 → ∃ f : (∀ i, S.K i) →ₗ[L] (S.CoreArithmeticNs3758 → L),
  (∀ q ∈ S.CoreArithmeticStepNs2 2 0, ∀ β, f q β = if β ∈ S.coreArithmeticDef_324 then β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) else 0) ∧
  S.CoreArithmeticStepNs2 2 0 ⊓ LinearMap.ker f = ⨆ i, poly_tot_deg_mem_of_mvpoly_lem S i ∧ (S.CoreArithmeticStepNs2 2 0).map f = absDef_100 L S.coreArithmeticDef_324 S.log_eventually_lem_8 ∧
  ∀ i, S.d i = 0 → poly_tot_deg_mem_of_mvpoly_lem S i = ⊥

def CoreArithmeticNs2976 : Prop := MatrixLinearStruct314 fun L _ S G e ζ _ => polynomial_rings_eq_lem_5700 e ζ G.T (S.CoreArithmeticStepNs2 2 0) ≤ 2000 * G.A e ζ ∧
  (∀ i φ, G.ArtinGaloisNs1958 1 i φ → 0 < S.d i → submoduleSumSubmoduleDef e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.matrixLinearDef_696 i)) ≤ G.A e ζ) ∧
  (∀ i, ¬G.ConvexMeasureConeNs2 i → 5000 ≤ S.d i → 2 ≤ G.A e ζ) ∧ (G.IsSumEqZeroPred6.card : ℝ) ≤ 8 * G.A e ζ

def IsMatrixLinearMemPred86 : Prop := MatrixLinearStruct314 fun _ _ S G _ ζ lam => ∀ β ∈ S.coreArithmeticDef_324,
  (∀ k φ φ', (G.π ^ k) β = β → G.ArtinGaloisNs1958 k β.1 φ → G.ArtinGaloisNs1958 k (S.log_eventually_lem_8 β).1 φ' →
    IsAbsExistsPred256 φ β.2 * IsAbsExistsPred256 φ' (S.log_eventually_lem_8 β).2 = ζ ^ (k * (lam β + lam (S.log_eventually_lem_8 β)))) ∧
  ∀ φ, G.π β = S.log_eventually_lem_8 β → G.ArtinGaloisNs1958 2 β.1 φ → IsAbsExistsPred256 φ β.2 = ζ ^ (lam β + lam (S.log_eventually_lem_8 β))

def CoreArithmeticNs1004 : Prop := MatrixLinearStruct314 fun _ _ S G e _ lam => ∀ β ∈ S.coreArithmeticDef_324,
  (G.ConvexMeasureConeNs2 β.1 → G.ConvexMeasureConeNs2 (S.log_eventually_lem_8 β).1 → 1 ≤ coeffAbsSumDef S e lam β) ∧ (G.ConvexMeasureConeNs2 (S.log_eventually_lem_8 β).1 → G.π β = β) ∧
  (β ∉ G.IsSumEqZeroPred6 → (G.ConvexMeasureConeNs2 β.1 ∨ S.d β.1 < 5000) → (G.ConvexMeasureConeNs2 (S.log_eventually_lem_8 β).1 ∨ S.d (S.log_eventually_lem_8 β).1 < 5000) →
    1 / 10 ^ 11 ≤ coeffAbsSumDef S e lam β)

def IsMatrixLinearExistsPred198 : Prop := MatrixLinearStruct314 fun L _ S G e ζ lam => ∀ β ∈ S.coreArithmeticDef_324, ¬G.ConvexMeasureConeNs2 β.1 → G.ConvexMeasureConeNs2 (S.log_eventually_lem_8 β).1 →
  1 ≤ coeffAbsSumDef S e lam β + G.A e ζ ∨ (genus L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ 1 ≤ 4 * coeffAbsSumDef S e lam β + G.A e ζ) ∨
  (1 / 2 ≤ coeffAbsSumDef S e lam β ∧ ∃ β' ∈ S.coreArithmeticDef_324, β'.1 = β.1 ∧ (S.log_eventually_lem_8 β').1 = β.1 ∧ 1 ≤ coeffAbsSumDef S e lam β')

def IsCoreArithmeticExistsPred10 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L), S.IsMatrixLinearIffPred42 → S.ComplexAnalyticNs122 →
  (∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) → ∃ β ∈ S.coreArithmeticDef_324, β.1 ∉ s ∧ (S.log_eventually_lem_8 β).1 ∈ s) ∧
  (S.convexMeasureDef_14 = ∅ → ∀ i, 0 < S.d i) ∧ (S.convexMeasureDef_14 ≠ ∅ → ∃ β ∈ S.coreArithmeticDef_324, (S.log_eventually_lem_8 β).1 ≠ β.1 ∨ S.d β.1 = ∑ i, S.d i) ∧
  ∀ c : ℤ, (∀ i, S.d i < c) → c ≤ ∑ i, S.d i → ∑ i, S.d i ≤ c * S.coreArithmeticDef_324.card

def SumStruct182 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (l : S.CoreArithmeticNs3758 → ℝ) (p : ℝ), S.IsMatrixLinearIffPred42 →
  (∀ β ∈ S.coreArithmeticDef_324, 0 ≤ l β ∧ l (S.log_eventually_lem_8 β) = l β) → (p ≤ 0 ∨ p ≤ (∑ β ∈ S.coreArithmeticDef_324, l β) / 4 ∨
    (∃ β ∈ S.coreArithmeticDef_324, ((S.log_eventually_lem_8 β).1 ≠ β.1 ∨ 2 ≤ S.d β.1) ∧ p ≤ l β) ∨
    ∃ β ∈ S.coreArithmeticDef_324, ∃ β' ∈ S.coreArithmeticDef_324, (S.log_eventually_lem_8 β).1 ≠ β.1 ∧ β'.1 = β.1 ∧ (S.log_eventually_lem_8 β').1 = β.1 ∧ p ≤ l β / 2 + 3 / 4 * l β') →
      MatrixLinearNs2872 S l p

def ConvexMeasureNs26 : Prop := MatrixLinearStruct314 fun _ _ S G e ζ lam => 10 ^ 20 ≤ ∑ i, S.d i → (S.convexMeasureDef_14 ≠ ∅ ∨ G.Φ ≠ 1) →
  MatrixLinearNs2872 S (coeffAbsSumDef S e lam) (1 - G.A e ζ) ∧ (2 ≤ G.A e ζ ∨ ∃ β ∈ S.coreArithmeticDef_324, 1 / 10 ^ 11 ≤ coeffAbsSumDef S e lam β)

def IsMatrixLinearExistsPred578 : Prop := IsMatrixLinearPropPred26 fun _ _ _ _ _ _ _ _ _ C b _ M => ∃ N', IsMatrixLinearLePred32 C b M N'

def MatrixLinearStruct326 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N N' : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), (∃ e u ζ γ, ArtinGaloisNs2378 N N' b e u ζ γ) ∧ ∀ e u ζ γ, ArtinGaloisNs2378 N N' b e u ζ γ →
    ∀ (k n : ℕ) (c : Ω), c ≠ 0 → matrixLinearDef_900 (b.1 c) = n * matrixLinearDef_900 (b.1 u) →
      b.1 ((γ ^ k) c / c - algebraMap L Ω (ζ ^ (k * n))) < 1

def ArtinGaloisNs86 : Prop := IsMatrixLinearPropPred26 fun _ Ω _ _ _ _ _ _ _ C b S M => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.ConvexMeasureNs1152 γ b →
  ∃ G : MatrixLinearNs34 S, (∀ k, PolynomialRingsNs6 M (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ k)) G k) ∧ ∀ β, M.mvpolyPolySuppDef (G.π β) = M.mvpolyPolySuppDef β

def IsMatrixLinearLtPred62 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (j : CoreArithmeticValuesNs2 Ω F F) (G : MatrixLinearNs34 S) (k : ℕ),
  PolynomialRingsNs6 M j G k → ∀ β ∈ S.convexMeasureDef_14, ∀ φ φ' (c : Ω) (η : L), (G.π ^ k) β = β → (G.π ^ k) (S.matrix_linear_eq_lem_3368 β) = S.matrix_linear_eq_lem_3368 β →
  G.ArtinGaloisNs1958 k β.1 φ → G.ArtinGaloisNs1958 k (S.matrix_linear_eq_lem_3368 β).1 φ' → M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c →
  b (j.τ c / c - algebraMap L Ω η) < 1 → IsAbsExistsPred256 φ β.2 * IsAbsExistsPred256 φ' (S.matrix_linear_eq_lem_3368 β).2 = η

def IsMatrixLinearLePred82 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ (j : CoreArithmeticValuesNs2 Ω F F) (G : MatrixLinearNs34 S), PolynomialRingsNs6 M j G 1 → j.σ X.x = X.x → ∀ q, (∀ i, M.val_le_lem_110 X 2 i q ≤ 1) →
    M.norm_le_lem_972 X 2 (j.σ q) = G.T (M.norm_le_lem_972 X 2 q)) ∧
  ∀ q (a : Ω) (η : L), (∀ i, M.val_le_lem_110 X 2 i q ≤ 1) → b (a - algebraMap L Ω η) < 1 → M.norm_le_lem_972 X 2 (a • q) = η • M.norm_le_lem_972 X 2 q

def IsLinIndepSubmoduleLePred : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R 2 0 → MatrixLinearNs1310 b (IsAbsExistsPred188 X 2 b) q → (∀ j i, M.val_le_lem_110 X 2 i (q j) ≤ 1) ∧
    LinearIndependent L (fun j => M.norm_le_lem_972 X 2 (q j)) ∧
    Submodule.span L (Set.range fun j => M.norm_le_lem_972 X 2 (q j)) = S.CoreArithmeticStepNs2 2 0

def IsMatrixLinearExistsPred130 : Prop := IsMatrixLinearPropPred26 fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : MatrixLinearNs34 S), IsMatrixLinearLePred32 C b M N' →
  ArtinGaloisNs2378 C.N N' b e u ζ γ → (∀ k, PolynomialRingsNs6 M (prime_spectrum_ideal_norm_ideal_le_lem_2 C (γ ^ k)) G k) → (∀ β, M.mvpolyPolySuppDef (G.π β) = M.mvpolyPolySuppDef β) →
  (∀ β ∈ S.convexMeasureDef_14, ∃ c ∈ N'.1, M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c) →
    (∃ lam, Data2 S G e ζ lam ∧ ∀ β ∈ S.coreArithmeticDef_324, M.log_card_sum_le_lem β = coeffAbsSumDef S e lam β * b.tensor_liouville_prop_lem_2 C.N) ∧
      (S.convexMeasureDef_14 = ∅ → G.Φ = 1 → C.CoreArithmeticNs3170 b)

def IsCardSumNeZeroPred4 : Prop := IsMatrixLinearPropPred26 fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : MatrixLinearNs34 S) (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), ArtinGaloisNs2378 C.N N' b e u ζ γ → PolynomialRingsNs6 M (prime_spectrum_ideal_norm_ideal_le_lem_2 C γ) G 1 → MatrixLinearCommNs e ζ G.T (S.CoreArithmeticStepNs2 2 0) → CombinatoricsGraphNs42 C b q c →
  (∀ j, c j ∈ N'.1) → G.A e ζ * b.tensor_liouville_prop_lem_2 C.N = ∑ j, matrixLinearDef_900 (b.1 (c j)) ∧
    polynomial_rings_eq_lem_5700 e ζ G.T (S.CoreArithmeticStepNs2 2 0) = (univ.filter fun j => matrixLinearDef_900 (b.1 (c j)) ≠ 0).card

def IsCardSumNeZeroPred2 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ genus Ω F → ∀ b (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), CombinatoricsGraphNs42 C b q c → (∀ p ≤ 0, IsMatrixLinearPropPred54 L C.X b.1 p) ∧ 0 ≤ delta L C.X b.1 ∧
    (univ.filter fun j => matrixLinearDef_900 (b.1 (c j)) ≠ 0).card * b.tensor_liouville_prop_lem_2 C.N ≤ 2000 * ∑ j, matrixLinearDef_900 (b.1 (c j)) ∧
    (¬C.CoreArithmeticNs3170 b → (∀ p ≤ b.tensor_liouville_prop_lem_2 C.N - ∑ j, matrixLinearDef_900 (b.1 (c j)), IsMatrixLinearPropPred54 L C.X b.1 p) ∧
      2 * b.tensor_liouville_prop_lem_2 C.N ≤ ∑ j, matrixLinearDef_900 (b.1 (c j)) + 10 ^ 12 * delta L C.X b.1)

def IsMvpolyPolyCoeffIffPred : Prop := IsMatrixLinearPropPred70 fun _ Ω F _ _ _ _ _ _ _ C => ∀ b r, r + 3 = 3 * genus Ω F →
  ∃ (q : Fin r → F) (c : Fin r → Ω), CombinatoricsGraphNs42 C b q c

def CoreArithmeticNs162 : Prop := IsMatrixLinearPropPred70 fun _ Ω F _ _ _ _ _ _ _ C => ∀ b (r : ℕ) (q : Fin r → F) (c : Fin r → Ω),
  CombinatoricsGraphNs42 C b q c →
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ (univ.filter fun j => matrixLinearDef_900 (b.1 (c j)) ≠ 0).card * b.tensor_liouville_prop_lem_2 C.N

def MatrixLinearStruct32 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ N : CoreArithmeticNs172 L t,
  ConvexMeasureNs18 (abelianHeightsDef_12 N) ∧ integrable_integral_eq_of_tendsto_lem (abelianHeightsDef_12 N) = N.matrix_linear_eq_of_ideal_lem

def ArtinGaloisNs2458 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ N : CoreArithmeticNs172 L t,
  (∀ c, (∀ γ : Ω ≃ₐ[N.1] Ω, γ c = c) → c ∈ N.1) ∧ ∀ d : Derivation ℤ Ω Ω, (d t = 0 ∨ d t = 1) →
    (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
      (∀ c ∈ N.1, d c ∈ N.1) ∧ ∀ (γ : Ω ≃ₐ[N.1] Ω) c, d (γ c) = γ (d c)

def MatrixLinearStruct306 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) (d : Derivation ℤ Ω Ω), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) →
  ∀ w ∈ N.1, matrixLinearDef_900 (b.1 w) = b.tensor_liouville_prop_lem_2 N → d w ≠ 0 ∧ matrixLinearDef_900 (b.1 (d w)) = -abelianHeightsDef_12 N b ∧
    ∀ c ∈ N.1, b.1 c ≤ 1 → b.1 (d c) ≤ b.1 (d w)

def CoreArithmeticNs524 : Prop := IsMatrixLinearPropPred72 fun L _ _ _ _ _ _ _ t C _ d₀ d a₀ a => ∀ b : ArtinGaloisDefsNs6 L t, ∀ w ∈ C.N.1,
  matrixLinearDef_900 (b.1 w) = b.tensor_liouville_prop_lem_2 C.N → ∀ q ∈ C.X.R 2 0,
    b.1 ((if C.CoreArithmeticNs3170 b then 1 else w) / d₀ w * sumDef_80 C.X a₀ q) ≤ C.ν 2 b q ∧
    ∀ i, b.1 (sumDef_80 C.X (a i) q - d i w / d₀ w * sumDef_80 C.X a₀ q) ≤ C.ν 2 b q

def complexAnalyticDef_28 : Prop := IsMatrixLinearPropPred72 fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => IsMatrixLinearEqZeroPred32 C.X ∧
  (∀ q ∈ C.X.R 2 0, (∀ γ, C.ρ γ q = q) → sumDef_80 C.X a₀ q ∈ C.N.1 ∧ ∀ i, sumDef_80 C.X (a i) q ∈ C.N.1) ∧
  (∃ f : F →ₗ[Ω] Ω, (∀ q ∈ C.X.R 2 0, f q = sumDef_80 C.X a₀ q) ∧ (C.X.R 2 0).map f = ⊤) ∧
  (∃ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0) ∧
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → LinearIndependent Ω e ∧ matrix_linear_eq_lem_128 C.X a₀ a e ≠ 0 ∧
    ∀ g : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, matrix_linear_eq_lem_128 C.X a₀ a (fun i => ∑ j, g i j • e j) = g.det * matrix_linear_eq_lem_128 C.X a₀ a e

def CoreArithmeticNs3032 : Prop := IsMatrixLinearPropPred72 fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => ∀ b (q e : Fin (r + 1) → F) (c : Fin (r + 1) → Ω),
  CombinatoricsGraphNs42 C b q c → Submodule.span Ω (Set.range e) = C.X.R 2 0 →
    defect C a₀ a e b ≤ (if C.CoreArithmeticNs3170 b then 0 else b.tensor_liouville_prop_lem_2 C.N) - ∑ j, matrixLinearDef_900 (b.1 (c j))

def IsSubmoduleExpLePred : Prop := IsMatrixLinearPropPred72 fun L Ω F _ _ _ _ _ _ C r _ _ a₀ a => 10 ^ 20 ≤ genus Ω F →
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → ∀ b, IsMatrixLinearPropPred54 L C.X b.1 (defect C a₀ a e b) ∧
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ 2000 * (10 ^ 12 * delta L C.X b.1 - 2 * defect C a₀ a e b) ∧
    ∀ q ∈ C.X.R 2 0, (b.1 (sumDef_80 C.X a₀ q) : ℝ) ≤
      Real.exp (abelianHeightsDef_12 C.N b + 10 ^ 12 * delta L C.X b.1 - defect C a₀ a e b) * C.ν 2 b q

def IsMvpolyPolySumExistsPred2 : Prop := ∀ (L Ω V : Type) [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] (t : Ω),
  CoreArithmeticValuesNs L t → ∀ (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V) (f : V →ₗ[Ω] Ω) (ψ : ArtinGaloisDefsNs6 L t → ℝ), MatrixLinearLocalNs ν W →
  W.map f = ⊤ → ConvexMeasureNs18 ψ → (∀ b, ∀ v ∈ W, (b.1 (f v) : ℝ) ≤ Real.exp (ψ b) * ν b v) →
    submoduleDef_78 ν W - integrable_integral_eq_of_tendsto_lem ψ ≤ submoduleDef_78 ν (W ⊓ LinearMap.ker f)

def IsMatrixLinearEqPred1856 : Prop := FinrankLinIndepSubmoduleStruct2
def IsMatrixLinearEqPred1632 : Prop := FinrankLinIndepSubmoduleStruct2 → SubmoduleStruct88
def IsMatrixLinearEqPred990 : Prop := SubmoduleSumStruct
def IsMatrixLinearEqPred702 : Prop := FinrankLinIndepSubmoduleStruct2 → FinrankSubmoduleZmodStruct
def IsMatrixLinearEqPred1730 : Prop := FinrankLinIndepSubmoduleStruct2 → SubmoduleSumStruct → FinrankSubmoduleZmodStruct → CoreArithmeticNs168
def SchemesCurvesNs858 : Prop := FinrankLinIndepSubmoduleStruct2 → CoreArithmeticNs168 → ConvexMeasureNs564
def IsMatrixLinearEqPred1892 : Prop := CoreArithmeticNs48
def IsMatrixLinearEqPred364 : Prop := IsCardSumExistsPred20
def IsMatrixLinearEqPred822 : Prop := LinearRecurrenceNs64 → CombinatoricsGraphNs26
def IsMatrixLinearEqPred1336 : Prop := LinearRecurrenceNs64 → CombinatoricsGraphNs26 → ConvexMeasureNs1594
def IsMatrixLinearEqPred650 : Prop := LinearRecurrenceNs64 → ConvexMeasureNs1594 → MatrixLinearStruct6
def IsMatrixLinearEqPred644 : Prop := LinearRecurrenceNs64 → ConvexMeasureNs1594 → SumStruct58
def IsMatrixLinearEqPred1324 : Prop := ConvexMeasureNs1594 → SumStruct58 → ArtinGaloisNs22
def IsMatrixLinearEqPred370 : Prop := ConvexMeasureNs1594 → SumStruct58 → IsMvpolyPolyPrimeSpectrumExistsPred2
def IsMatrixLinearEqPred1260 : Prop := ConvexMeasureNs1594 → ArtinGaloisNs22 → IsMvpolyPolyPrimeSpectrumExistsPred2 → IsMatrixLinearLePred48
def IsMatrixLinearEqPred748 : Prop := ConvexMeasureNs1594 → ArtinGaloisNs22 → IsMvpolyPolyPrimeSpectrumExistsPred2 → IsMatrixLinearExistsPred2
def IsMatrixLinearEqPred1442 : Prop := LinearRecurrenceNs64 → FinrankLinIndepSubmoduleStruct
def IsMatrixLinearEqPred1048 : Prop := LinearRecurrenceNs64 → CombinatoricsGraphNs26 → ConvexMeasureNs1594 → IsFinrankNeZeroPred8
def IsMatrixLinearEqPred1498 : Prop := LinearRecurrenceNs64 → CombinatoricsGraphNs26 → ConvexMeasureNs1594 → SumStruct58 → FinrankLinIndepSubmoduleStruct → IsFinrankNeZeroPred8 → IsFinrankLePred46
def CardStruct22 : Prop := FinrankLinIndepSubmoduleStruct2 → CoreArithmeticNs48 → IsMatrixLinearLePred48 → IsFinrankNeZeroPred8 → IsFinrankLePred46 → ConvexMeasureConeNs24
def IsMatrixLinearEqPred1848 : Prop := LinearRecurrenceNs64 → FinrankLinIndepSubmoduleStruct → IsFinrankNeZeroPred8 → WittSubspaceNs1140
def IsMatrixLinearEqPred1144 : Prop := LinearRecurrenceNs64 → FinrankLinIndepSubmoduleStruct2 → ConvexMeasureNs1594 → FinrankLinIndepSubmoduleStruct → IsFinrankNeZeroPred8 → ConvexMeasureNs280
def IsMatrixLinearEqPred1198 : Prop := IsCardSumExistsPred20 → ConvexMeasureNs1594 → MatrixLinearStruct6 → IsMatrixLinearExistsPred2 → WittSubspaceNs1140 → ConvexMeasureNs280 → MatrixLinearNs118
def IsCoreArithmeticEqPred1976 : Prop := LinearRecurrenceNs64 → ConvexMeasureNs1594 → SchemeSetting
def IsMatrixLinearEqPred1104 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct170
def IsMatrixLinearEqPred1580 : Prop := LinearRecurrenceNs64 → CoreArithmeticStruct422 → ConvexMeasureNs1594 → IsMatrixLinearIffPred14
def IsMatrixLinearEqPred306 : Prop := LinearRecurrenceNs64 → CoreArithmeticStruct422 → CombinatoricsGraphNs26 → IsMatrixLinearIffPred14 → IsMatrixLinearMemPred46
def IsMatrixLinearEqPred518 : Prop := LinearRecurrenceNs64 → CoreArithmeticStruct422 → SchemeSetting → MatrixLinearStruct170 → CoreArithmeticNs2216
def IsMatrixLinearEqPred1202 : Prop := CoreArithmeticStruct422 → FinrankLinIndepSubmoduleStruct2 → SubmoduleStruct88 → CoreArithmeticNs168 → ConvexMeasureNs564 → IsFinrankNeZeroPred8 → ConvexMeasureConeNs24 → IsMatrixLinearIffPred14 → IsMatrixLinearMemPred46 →
  CoreArithmeticNs2216 → CoreArithmeticNs2976
def IsMatrixLinearEqPred1096 : Prop := CoreArithmeticStruct422 → ConvexMeasureNs1594 → SchemeSetting → IsMatrixLinearIffPred14 → IsMatrixLinearMemPred86
def IsMatrixLinearEqPred1182 : Prop := CoreArithmeticStruct422 → ConvexMeasureNs1594 → MatrixLinearStruct6 → IsMatrixLinearLePred48 → IsMatrixLinearIffPred14 → IsMatrixLinearMemPred86 → CoreArithmeticNs1004
def IsMatrixLinearEqPred326 : Prop := CoreArithmeticStruct422 → ConvexMeasureNs1594 → MatrixLinearNs118 → IsMatrixLinearIffPred14 → CoreArithmeticNs2976 → IsMatrixLinearMemPred86 → CoreArithmeticNs1004 → IsMatrixLinearExistsPred198
def IsMatrixLinearEqPred1298 : Prop := CoreArithmeticStruct422 → IsCoreArithmeticExistsPred10
def IsMatrixLinearEqPred150 : Prop := CoreArithmeticStruct422 → SumStruct182
def IsMatrixLinearEqPred1672 : Prop := CoreArithmeticStruct422 → IsMatrixLinearIffPred14 → CoreArithmeticNs2976 → CoreArithmeticNs1004 → IsMatrixLinearExistsPred198 → IsCoreArithmeticExistsPred10 → SumStruct182 → ConvexMeasureNs26
def IsMatrixLinearEqPred1056 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → IsMatrixLinearExistsPred578
def IsMatrixLinearEqPred514 : Prop := DegStruct10 → MatrixLinearStruct326
def IsMatrixLinearEqPred446 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → ArtinGaloisNs86
def IsMatrixLinearEqPred492 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → ConvexMeasureNs1594 → IsMatrixLinearLtPred62
def IsMatrixLinearEqPred220 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsMatrixLinearLePred82
def IsMatrixLinearEqPred804 : Prop := DegStruct10 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsMatrixLinearLePred82 → IsLinIndepSubmoduleLePred
def IsMatrixLinearEqPred842 : Prop := CoreArithmeticNs3288 → IsMvpolyPolyAbsNeZeroPred → MatrixLinearStruct326 → IsMatrixLinearLtPred62 → IsMatrixLinearExistsPred130
def IsMatrixLinearEqPred1616 : Prop := FinrankLinIndepSubmoduleStruct2 → MatrixLinearStruct326 → IsMatrixLinearLePred82 → IsLinIndepSubmoduleLePred → IsCardSumNeZeroPred4
def IsMatrixLinearEqPred1372 : Prop := DegStruct10 → CoreArithmeticNs3288 → IsMatrixLinearExistsPred14 → IsMatrixLinearEqPred1982 → IsMatrixLinearMemPred46 → CoreArithmeticNs2976 → ConvexMeasureNs26 → IsMatrixLinearExistsPred578 →
  MatrixLinearStruct326 → ArtinGaloisNs86 → IsMatrixLinearExistsPred130 → IsCardSumNeZeroPred4 → IsCardSumNeZeroPred2
def IsMatrixLinearEqPred78 : Prop := LinearRecurrenceNs64 → DegStruct10 → IsLinIndepSubmoduleExistsPred6 → IsMvpolyPolyCoeffIffPred
def IsMatrixLinearEqPred1930 : Prop := DegStruct10 → IsLinIndepSubmoduleExistsPred6 → CoreArithmeticNs162
def IsMatrixLinearEqPred594 : Prop := LinearRecurrenceNs64 → DegStruct10 → MatrixLinearStruct32
def IsMatrixLinearEqPred1326 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs2458
def IsMatrixLinearEqPred1888 : Prop := LinearRecurrenceNs64 → DegStruct10 → ArtinGaloisNs2458 → MatrixLinearStruct306
def IsMatrixLinearEqPred2038 : Prop := DegStruct10 → MatrixLinearStruct8 → IsMatrixLinearEqZeroPred38 → CoreArithmeticNs3874 → MatrixLinearStruct306 → CoreArithmeticNs524
def WittSubspaceNs1170 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct8 → ArtinGaloisNs2458 → complexAnalyticDef_28
def IsMatrixLinearEqPred1020 : Prop := DegStruct10 → ArtinGaloisNs2458 → MatrixLinearStruct306 → CoreArithmeticNs524 → complexAnalyticDef_28 → CoreArithmeticNs3032
def IsMatrixLinearEqPred1868 : Prop := DegStruct10 → IsCardSumNeZeroPred2 → IsMvpolyPolyCoeffIffPred → CoreArithmeticNs162 → MatrixLinearStruct306 → CoreArithmeticNs524 → CoreArithmeticNs3032 → IsSubmoduleExpLePred
def ArtinGaloisNs1072 : Prop := DegStruct10 → IsMvpolyPolySumExistsPred2
def IsArtinGaloisEqPred1396 : Prop := DegStruct10 → IsLinIndepSubmoduleExistsPred6 → IsMatrixLinearEqPred1982 → Positivity → WittSubspaceWeightsNs → MatrixLinearStruct32 → CoreArithmeticNs524 → complexAnalyticDef_28 → IsSubmoduleExpLePred →
  IsMvpolyPolySumExistsPred2 → Count2

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

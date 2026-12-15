module
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30
public import Proofs.MatrixLinear.MatrixLinearNs1664CombinatoricsGraphLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Module AbcStatement Filter Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58

def polynomial_rings_eq_lem_4394 {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.MatrixLinearNs2364 i w f then 𝒮.𝔸.val i (m f a) else 0

def norm_iff_lem (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q

def matrixLinearDef_634 {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)

def WittSubspaceNs64 {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def matrixLinearDef_1496 {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (v : κ → Derivation ℚ X.K X.K) (i : ℕ) : ℝ := ∑ᶠ w, Real.log (combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w))

def bound (𝒮 : MatrixLinearNs708) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp (-μ * 𝒮.J i)) fun _ => 1

def IsSumPrimeExistsPred {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) :
    Prop := ∃ θ : Fin r → 𝒮.𝔸.L, θ ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
  (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 i w (f k) ∧ padicNormAbsPrimeDef w (c k) ≤ bound 𝒮 μ i w) ∧ abelianHeightsDef_608 v f ≠ 0 ∧
    ∀ a, 𝒮.𝔸.val i (θ a) = ∑ k, c k * 𝒮.𝔸.val i (X.primeDef_174 v (f k) a)

def TensorLiouvilleLocalNs : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.CombinatoricsGraphNs372 Φ → X.MatrixLinearNs220 v → ∀ ε > (0 : ℝ), IsSumPrimeExistsPred X Φ v μ ∨ X.IsMatrixDetExistsPred60 Φ v (μ + ε)

def IsPrimeExistsPred66 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.CombinatoricsGraphNs372 Φ → X.IsSubmoduleMemPred18 v → IsSumPrimeExistsPred X Φ v μ →
    ∃ (X' : MatrixLinearNs598 𝒮) (Φ' : Finset X'.K) (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ X'.CombinatoricsGraphNs372 Φ' ∧ X'.IsSubmoduleMemPred18 v' ∧ X.matrixLinearDef_792 Φ v + min μ (r * μ) ≤ X'.matrixLinearDef_792 Φ' v'

def WittSubspaceNs188 : Prop := (∀ w x, norm_iff_lem w x = padicNormAbsPrimeDef w x) ∧ (∀ q, IsNonarchimedean (norm_iff_lem (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (padicNormAbsPrimeDef w x)).Finite ∧ ∑ᶠ w, Real.log (padicNormAbsPrimeDef w x) = 0 ∧
    ∑ᶠ w, |Real.log (padicNormAbsPrimeDef w x)| ≤ 2 * ht x

def IsSubmoduleTendstoLogEventuallyPred : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (κ : Type) [Fintype κ] [DecidableEq κ]
  (u : κ → Derivation ℚ X.K X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.CombinatoricsGraphNs372 Φ → WittSubspaceNs64 X u → X.MatrixLinearNs220 v →
  Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v) →
    (∀ᶠ i in 𝒮.U, (∀ w, 0 < combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X u) i w)) ∧
      (Function.support fun w => Real.log (combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X u) i w))).Finite) ∧
    Tendsto (fun i => matrixLinearDef_1496 X Φ u i / 𝒮.J i) 𝒮.U (nhds (X.convex_measure_eq_lem_7024 Φ (X.primeDef_174 v)))

def CoreArithmeticNs2636 : Prop := ∀ (𝒮 : MatrixLinearNs708) (a a' : ℕ → Option Nat.Primes → ℝ) (x x' μ N : ℝ) (n : ℕ) (y : 𝒮.𝔸.L), y ≠ 0 →
  (∀ᶠ i in 𝒮.U, (Function.support fun w => Real.log (a i w)).Finite ∧
    (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
      padicNormAbsPrimeDef w (𝒮.𝔸.val i y) * a i w ≤ matrixLinearDef_886 (norm_iff_lem w) N * bound 𝒮 μ i w ^ n * a' i w) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U (nhds x) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U (nhds x') → x + n * μ ≤ x'

structure IsMatrixLinearPropPred90 {𝒮 : MatrixLinearNs708} (X X' : MatrixLinearNs598 𝒮) (j : X.K →+* X'.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (W : Submodule X'.K (Derivation ℚ X'.K X'.K)) : Prop where
  comp : ∀ x, X'.ι (j x) = X.ι x
  mem_iff : ∀ u, u ∈ W ↔ (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (j x) = ∑ a, c a * j (v a x)

def IsWittSubspaceLePred : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (τ : Type) [Fintype τ] (y : τ → 𝒮.𝔸.L),
  ∃ (X' : MatrixLinearNs598 𝒮) (j : X.K →+* X'.K) (g : τ → X'.K), (∀ x, X'.ι (j x) = X.ι x) ∧ (∀ t, X'.ι (g t) = y t) ∧
    ∀ u : Derivation ℚ X'.K X'.K, (∀ x, u (j x) = 0) → (∀ t, u (g t) = 0) → u = 0

def ArtinGaloisNs430 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X X' : MatrixLinearNs598 𝒮) (j : X.K →+* X'.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K), (∀ x, X'.ι (j x) = X.ι x) → X.MatrixLinearNs220 v → ∃ W, IsMatrixLinearPropPred90 X X' j v W ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ W, ∀ x, u (j x) = ∑ a, c a * j (v a x)) ∧ (X.IsSubmoduleMemPred18 v → IsSubmoduleMemPred W)

def IsPrimeLePred118 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X X' : MatrixLinearNs598 𝒮) (j : X.K →+* X'.K) (Φ : Finset X.K) (Φ' : Finset X'.K)
  (r r' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K), X.CombinatoricsGraphNs372 Φ → X'.CombinatoricsGraphNs372 Φ' →
  (∀ f ∈ Φ, j f ∈ Φ') → X.MatrixLinearNs220 v → X'.MatrixLinearNs220 v' → IsMatrixLinearPropPred90 X X' j v (Submodule.span X'.K (Set.range v')) →
    X.matrixLinearDef_792 Φ v ≤ X'.matrixLinearDef_792 Φ' v'

def IsSubmoduleMatrixPrimeNeZeroPred : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (n r c r' : ℕ) (f₀ g₀ : Fin n → X.K)
  (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (v : Fin r' → Derivation ℚ X.K X.K) (t : 𝒮.𝔸.L) (μ : ℝ)
  (𝒯 : Finset ((Fin n → X.K) × (Fin n → X.K))), X.CombinatoricsGraphNs372 Φ → WittSubspaceNs64 X b → X.MatrixLinearNs220 v → t ≠ 0 →
  Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) → IsSubmoduleMemPred (Submodule.span X.K (Set.range b)) →
  (∀ x, sumDef_378 f₀ g₀ (b (.inl x)) = 0) → sumDef_378 f₀ g₀ (b (.inr ())) ≠ 0 →
  (∀ a x, sumDef_378 f₀ g₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => sumDef_378 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ p ∈ 𝒯, (∀ x, sumDef_378 p.1 p.2 (b x) = sumDef_378 f₀ g₀ (b x)) ∧ ∀ k l,
    (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ) ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ)) →
  (∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ ∧ X.MatrixLinearNs2364 i w (p.1 k) ∧
    padicNormAbsPrimeDef w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ bound 𝒮 μ i w) →
  2 * X.convex_measure_eq_lem_7024 Φ (X.primeDef_174 fun a => b (.inl (.inl a))) + (c + 2) * μ ≤ 2 * X.convex_measure_eq_lem_7024 Φ (X.primeDef_174 v)

def IsMatrixLinearEqPred528 : Prop := SchemesCurvesNs258 → WittSubspaceNs188 → SumStruct56 → IsSubmoduleTendstoLogEventuallyPred
def IsMatrixLinearEqPred1938 : Prop := SchemesCurvesNs258 → WittSubspaceNs188 → CoreArithmeticNs2636
def IsArtinGaloisEqPred382 : Prop := IsAbsExistsPred228 → IsWittSubspaceLePred
def MatrixLinearBracketNs : Prop := AbelianHeightsStruct214 → SumStruct56 → ArtinGaloisNs430
def IsMatrixLinearEqPred2004 : Prop := SchemesCurvesNs258 → IsAbsExistsPred228 → SumStruct56 → ArtinGaloisNs430 → IsSubmoduleTendstoLogEventuallyPred → CoreArithmeticNs2636 →
  IsSumExistsPred58 → IsPrimeLePred118
def WittSubspaceNs1070 : Prop := SchemesCurvesNs258 → WittSubspaceNs188 → IsSubmoduleTendstoLogEventuallyPred → CoreArithmeticNs2636 → IsMatrixDetSumExistsPred4 → IsMatrixDetSumExistsPred6 →
  MatrixLinearStruct192 → IsSubmoduleMatrixPrimeNeZeroPred
def IsMatrixLinearEqPred984 : Prop := IsPrimeLePred118 → IsMatrixLinearLePred66
def WittSubspaceNs1152 : Prop := SchemesCurvesNs258 → IsLogLePred30 → WittSubspaceNs188 → IsSubmoduleTendstoLogEventuallyPred → PadicNormMatrixDetStruct → TensorLiouvilleLocalNs
def IsMatrixLinearEqPred1728 : Prop := SchemesCurvesNs258 → IsWittSubspaceLePred → ArtinGaloisNs430 → LinIndepSubmoduleCardStruct2 → IsPrimeLePred118 →
  IsSubmoduleMatrixPrimeNeZeroPred → IsPrimeExistsPred66
def IsMatrixLinearEqPred982 : Prop :=
  IsAbsExistsPred228 → TensorLiouvilleLocalNs → IsMatrixLinearLePred66 → IsPrimeExistsPred66 → IsMatrixLinearLtPred18 → ArtinGaloisNs1686 → IsMatrixLinearEqPred282

theorem core_arithmetic_eq_lem_8364 (values : SchemesCurvesNs258) (matrixDef_584 : IsLogLePred30) (expansion : SumStruct56) (dual : AbelianHeightsStruct214)
    (deriv_sum_eq_of_analytic_lem : IsAbsExistsPred228) (core_arithmetic_prop_lem_3652 : IsMatrixLinearLtPred18) (space : ArtinGaloisNs1686) (card_le_lem_860 : WittSubspaceNs188) (pivot : MatrixDetStruct2)
    (polynomial_rings_prop_of_finrank_lem : AbelianHeightsNs334) (transfer : MatrixLinearNs590) (lattice : PadicNormMatrixDetStruct2) (short : IsMatrixLinearEqPred1028)
    (bracket : MatrixLinearStruct192) (mvpolyPolyDef_368 : IsMatrixLinearEqPred762) (limit : IsMatrixLinearEqPred528) (sum : IsMatrixLinearEqPred1938)
    (adjoin : IsArtinGaloisEqPred382) (val_fld_5466 : MatrixLinearBracketNs) (matrixLinearDef_792 : IsMatrixLinearEqPred2004) (wittSubspaceDef_534 : WittSubspaceNs1070)
    (mono : IsMatrixLinearEqPred984) (dichotomy : WittSubspaceNs1152) (step : IsMatrixLinearEqPred1728) (free : IsMatrixLinearEqPred982) : IsMatrixLinearEqPred282 :=
  let val_fld_2906 := limit values card_le_lem_860 expansion
  let submodule_mem_lem_284 := matrixLinearDef_792 values deriv_sum_eq_of_analytic_lem expansion (val_fld_5466 dual expansion) val_fld_2906 (sum values card_le_lem_860) (polynomial_rings_prop_of_finrank_lem pivot).2.2
  free deriv_sum_eq_of_analytic_lem (dichotomy values matrixDef_584 card_le_lem_860 val_fld_2906 (short transfer lattice)) (mono submodule_mem_lem_284)
    (step values (adjoin deriv_sum_eq_of_analytic_lem) (val_fld_5466 dual expansion) (mvpolyPolyDef_368 bracket) submodule_mem_lem_284
      (wittSubspaceDef_534 values card_le_lem_860 val_fld_2906 (sum values card_le_lem_860) (polynomial_rings_prop_of_finrank_lem pivot).1 (polynomial_rings_prop_of_finrank_lem pivot).2.1 bracket)) core_arithmetic_prop_lem_3652 space

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12

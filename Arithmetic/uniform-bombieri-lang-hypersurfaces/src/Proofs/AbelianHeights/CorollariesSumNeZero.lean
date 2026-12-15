module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs
public import Proofs.PolynomialRings.CorollariesSumNeZero
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement

namespace AbelianHeightsNs338

def IsSumNeZeroPred20 {K : Type} [Field K] {n : ℕ} (x : Fin n → K) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, x i ≠ 0

def logHeightDef_6 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  logHeight (Fin.cons (α := fun _ => F) 1 x) / finrank ℚ F

def IsPrimeSpectrumIdealNormIdealExistsPred18 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ i, v.valuation F (x i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def DiscrFinrankAbsStruct4 (n d : ℕ) (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, ∑ i, x i = 1 →
    IsSumNeZeroPred20 x → logHeightDef_6 x ≤ κ * IsPrimeSpectrumIdealNormIdealExistsPred18 x + A * (1 + log |(discr F : ℝ)|)

def IsCardNeZeroPred8 {q : ℕ} (l : Fin q → Fin 3 → ℤ) : Prop :=
  (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) ∧
    ∀ s : Finset (Fin q), s.card = 4 → ∀ y : Fin 3 → ℤ, (∀ i ∈ s, l i ⬝ᵥ y = 0) → y = 0

end AbelianHeightsNs338

open AbelianHeightsNs338

def IsAbelianHeightsExistsPred12 : Prop := ∀ n d : ℕ, ∃ κ A : ℝ, DiscrFinrankAbsStruct4 n d κ A

def IsMvpolyPolyExistsPred138 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 7 ≤ q → IsCardNeZeroPred8 l →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, IsPrimeDvdPred22 (l i ⬝ᵥ x)) → eval x G = 0

def IsMvpolyPolyExistsPred106 : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, IsSquare (a ^ 2 + b ^ 2) → IsSquare (b ^ 2 + c ^ 2) → IsSquare (a ^ 2 + c ^ 2) →
      IsSquare (a ^ 2 + b ^ 2 + c ^ 2) → eval ![a ^ 2, b ^ 2, c ^ 2] G = 0

def IsMvpolyPolyAbsExistsPred26 : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, (∀ i j : ℤ, |i| ≤ 1 → |j| ≤ 1 → IsSquare (c + i * a + j * b)) → eval ![a, b, c] G = 0

def IsAbelianHeightsEqPred66 : Prop := IsAbelianHeightsExistsPred142 → IsAbelianHeightsExistsPred12

def IsAbelianHeightsEqPred1048 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyExistsPred138

def IsAbelianHeightsEqPred630 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyExistsPred106

def IsMvpolyPolyIdealEqPred8 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyAbsExistsPred26

namespace AbelianHeightsNs338

def IsMvpolyPolyIdealMemPred2 {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) : Prop :=
  P.IsPrime ∧ (∑ i, X i - 1) ∈ P ∧ ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, X i ∉ P

def IsMvpolyPolyPropPred228 {K : Type} [Field K] [CharZero K] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ))
    (x : Fin n → K) : Prop :=
  ∀ p ∈ P, aeval x p = 0

def IsMvpolyPolyPropPred140 {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (H : MvPolynomial (Fin n) ℚ) (d : ℕ)
    (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, IsMvpolyPolyPropPred228 P x →
    IsSumNeZeroPred20 x → aeval x H ≠ 0 → logHeightDef_6 x ≤ κ * IsPrimeSpectrumIdealNormIdealExistsPred18 x + A * (1 + log |(discr F : ℝ)|)

def abelianHeightsDef_608 {K : Type} [Field K] [CharZero K] {r : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin r) K (Derivation ℚ K K))
    (u : Fin r → K) : K :=
  (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (u i) / u i).det

def IsMvpolyPolyPropPred220 {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n) :
    Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = Fin.cons (α := fun _ => Q.K) 1 E ∧
    RingHom.ker (aeval E : MvPolynomial (Fin n) ℚ →ₐ[ℚ] Q.K) = P ∧ ∀ j, Q.g j = ∏ i, X i

def IsMvpolyPolyIdealExistsPred56 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsMvpolyPolyIdealMemPred2 P →
    ∃ (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n), IsMvpolyPolyPropPred220 P Q E hM

def IsMvpolyPolyIdealEqPred18 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsMvpolyPolyIdealMemPred2 P → IsMvpolyPolyPropPred220 P Q E hM → ∀ I : Fin Q.n → Fin n, Q.IsSumProdExistsPred2 1 0 (Q.matrixDetDef_90 (E ∘ I))

def IsMvpolyPolyIdealNeZeroPred6 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsMvpolyPolyPropPred220 P Q E hM → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), (∀ i, x i ≠ 0) →
      Q.IsPrimeSpectrumIdealNormIdealLtPred4 (Fin.cons (α := fun _ => F) 1 x ∘ Fin.cast (congrArg (· + 1) hM)) = IsPrimeSpectrumIdealNormIdealExistsPred18 x

def IsMvpolyPolyIdealExistsPred50 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsMvpolyPolyPropPred220 P Q E hM → ∀ (N : ℕ) (f : Fin N → Q.K) (U : Q.PolynomialRingsNs1768 f),
      ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
        IsMvpolyPolyPropPred228 P x → aeval x H ≠ 0 → ∃ φ : U.A →ₐ[ℚ] F,
          ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.matrix_linear_mem_lem_1556 _⟩ = Fin.cons (α := fun _ => F) 1 x i

def IsMvpolyPolyIdealExistsPred38 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsMvpolyPolyIdealMemPred2 P → IsMvpolyPolyPropPred220 P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (mvpolyPolyMvpolyDef_246 : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (mvpolyPolyMvpolyDef_246 I) = Q.matrixDetDef_90 (E ∘ I) * aeval E G ^ e) →
      ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ (H : MvPolynomial (Fin n) ℚ) (C : ℝ), H ∉ P ∧
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, IsMvpolyPolyPropPred228 P x →
          IsSumNeZeroPred20 x → aeval x H ≠ 0 →
            logHeight (fun I => aeval x (mvpolyPolyMvpolyDef_246 I)) / d ≤
              IsPrimeSpectrumIdealNormIdealExistsPred18 x + ε * logHeightDef_6 x + C * (1 + log |(discr F : ℝ)|)

def IsAbelianHeightsEqPred1022 : Prop :=
  IsAbelianHeightsExistsPred142 → IsMvpolyPolyIdealEqPred18 → IsMvpolyPolyIdealNeZeroPred6 → IsMvpolyPolyIdealExistsPred50 → IsMvpolyPolyIdealExistsPred38

def AbelianHeightsStruct170 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Set K), s.Finite → IntermediateField.adjoin ℚ s = ⊤ →
    ∀ E : IntermediateField ℚ K, ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ y ∈ E, D y = 0

def AbsSumStruct10 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (w x : Fin n → K), (∀ m : ℕ, 1 ≤ m → ∑ j, w j ^ m * x j = 0) →
    ∀ c : K, c ≠ 0 → ∑ j, Set.indicator {j | w j = c} x j = 0

def AbsSumStruct : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n r : ℕ) (x : Fin n → K) (deriv_sum_eq_of_coeff_lem : Basis (Fin r) K (Derivation ℚ K K)),
    ∑ i, x i = 1 → IsSumNeZeroPred20 x → IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ
        {y | ∃ I J : Fin r → Fin n, abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (x ∘ J) ≠ 0 ∧ y = abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (x ∘ I) / abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (x ∘ J)}) K

def IsAbelianHeightsEqPred332 : Prop := AbelianHeightsStruct170 → AbsSumStruct10 → AbsSumStruct

def FinrankLogSumStruct : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (E : Fin n → K) (ι : Type) [Fintype ι] (f : ι → K),
    IntermediateField.adjoin ℚ (Set.range E) = ⊤ → ∃ (G : MvPolynomial (Fin n) ℚ) (mvpolyPolyMvpolyDef_246 : ι → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 ∧ ∀ i, aeval E (mvpolyPolyMvpolyDef_246 i) = f i * aeval E G

def IsMvpolyPolyIdealExistsPred2 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsMvpolyPolyPropPred220 P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (mvpolyPolyMvpolyDef_246 : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (mvpolyPolyMvpolyDef_246 I) = Q.matrixDetDef_90 (E ∘ I) * aeval E G ^ e) →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ {y | ∃ I J : Fin Q.n → Fin n,
        Q.matrixDetDef_90 (E ∘ J) ≠ 0 ∧ y = Q.matrixDetDef_90 (E ∘ I) / Q.matrixDetDef_90 (E ∘ J)}) Q.K →
      ∀ j, ∃ (m w : ℕ) (A : Fin (m + 1) → MvPolynomial (Fin Q.n → Fin n) ℤ), (∀ t, (A t).IsHomogeneous w) ∧
        aeval (fun I => aeval E (mvpolyPolyMvpolyDef_246 I)) (A (Fin.last m)) ≠ 0 ∧
        ∑ t, aeval (fun I => aeval E (mvpolyPolyMvpolyDef_246 I)) (A t) * E j ^ (t : ℕ) = 0

def LogHeightFinrankSumStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (e : ℕ) (a : Fin (e + 1) → F) (y : F), a (Fin.last e) ≠ 0 →
    ∑ t, a t * y ^ (t : ℕ) = 0 → logHeight₁ y ≤ logHeight a + finrank ℚ F * log 2

def MvpolyPolyLogHeightStruct10 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : ℕ) (A : κ → MvPolynomial ι ℤ), (∀ t, (A t).IsHomogeneous w) →
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : ι → F),
      logHeight (fun t => aeval z (A t)) ≤ w * logHeight z + finrank ℚ F * C

def LogHeightStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : Fin n → F),
    logHeight (Fin.cons (α := fun _ => F) 1 x) ≤ ∑ j, logHeight₁ (x j)

def CombinatoricsGraphNs368 : Prop :=
  ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsMvpolyPolyIdealMemPred2 P →
    ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∃ κ A : ℝ, IsMvpolyPolyPropPred140 P H d κ A

def IsAbelianHeightsEqPred890 : Prop :=
  IsMvpolyPolyIdealExistsPred56 → IsMvpolyPolyIdealExistsPred38 → AbsSumStruct → FinrankLogSumStruct → IsMvpolyPolyIdealExistsPred2 →
    LogHeightFinrankSumStruct2 → MvpolyPolyLogHeightStruct10 → LogHeightStruct → CombinatoricsGraphNs368

def IsMvpolyPolyIdealExistsPred196 : Prop :=
  CombinatoricsGraphNs368 → ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsMvpolyPolyIdealMemPred2 P →
    ∃ κ A : ℝ, IsMvpolyPolyPropPred140 P 1 d κ A

def IsMvpolyPolyIdealExistsPred98 : Prop :=
  (∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsMvpolyPolyIdealMemPred2 P → ∃ κ A : ℝ, IsMvpolyPolyPropPred140 P 1 d κ A) →
    IsAbelianHeightsExistsPred12

def IsAbelianHeightsEqPred212 : Prop := IsAbelianHeightsExistsPred12 → IsPolynomialRingsExistsPred462

def matrixDetProdDef_4 {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) (t : Fin q × Fin q × Fin q) : ℤ :=
  (Matrix.of ![l t.1, l t.2.1, l t.2.2]).det * ∏ m ∈ Finset.univ \ {t.1, t.2.1, t.2.2}, l m ⬝ᵥ x

def logHeightDef_2 {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) : ℝ :=
  logHeight (fun t => (matrixDetProdDef_4 l x t : ℚ))

def abelianHeightsDef_654 {ι : Type} [Fintype ι] (x : ι → ℤ) : ℝ := log (Finset.univ.sup fun k => (x k).natAbs : ℕ)

def IsMvpolyPolyProdExistsPred4 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), (∀ i, l i ≠ 0) → (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → eval x G ≠ 0 →
        logHeightDef_2 l x ≤ log (naturalRadical (∏ i, l i ⬝ᵥ x).natAbs) + ε * abelianHeightsDef_654 x + C

def IsAbelianHeightsEqPred970 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyProdExistsPred4

def LogHeightStruct8 : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → ℤ), v ≠ 0 →
    logHeight (fun t => (v t : ℚ)) = abelianHeightsDef_654 v - log ((Finset.univ.gcd v : ℤ) : ℝ)

def IsAbsProdExistsPred12 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → IsCardNeZeroPred8 l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → (∀ i, IsPrimeDvdPred22 (l i ⬝ᵥ x)) →
      log (naturalRadical (∏ i, l i ⬝ᵥ x).natAbs) + log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| - log ((Finset.univ.gcd (matrixDetProdDef_4 l x) : ℤ) : ℝ)

def IsAbsProdExistsPred14 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → IsCardNeZeroPred8 l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) →
      ((q : ℝ) / 2 - 3) * abelianHeightsDef_654 x - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        abelianHeightsDef_654 (matrixDetProdDef_4 l x) - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)|

def IsAbelianHeightsEqPred414 : Prop :=
  IsMvpolyPolyProdExistsPred4 → LogHeightStruct8 → IsAbsProdExistsPred12 → IsAbsProdExistsPred14 → IsMvpolyPolyExistsPred138

def IsAbelianHeightsEqPred920 : Prop := IsMvpolyPolyExistsPred138 → IsMvpolyPolyExistsPred106

def IsAbelianHeightsEqPred32 : Prop := IsMvpolyPolyExistsPred138 → IsMvpolyPolyAbsExistsPred26

end AbelianHeightsNs338

end Corollaries

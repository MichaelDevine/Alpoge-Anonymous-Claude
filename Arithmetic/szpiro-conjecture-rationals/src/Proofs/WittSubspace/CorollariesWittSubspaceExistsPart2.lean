module
public import Proofs.AbelianHeights.CorollariesMatrixDet74
public import Proofs.MatrixLinear.CorollariesLseriesDiffLt

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def IsWittSubspaceExistsPred156 (a : ℕ → ℤ) (M : ℕ) : Prop := ∃ f : CuspForm (Gamma0 M) 2, CoreArithmeticNs2810 f a

def IsPrimeLePred100 (a : ℕ → ℤ) (M : ℕ) : Prop :=
  1 ≤ M ∧ IsWittSubspaceExistsPred156 a M ∧ ∀ p : ℕ, p.Prime → p ∣ M → ¬ IsWittSubspaceExistsPred156 a (M / p)

def IsWittSubspaceNeZeroPred36 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M : ℕ), W.Δ ≠ 0 → IsPrimeEqZeroPred6 W a → IsPrimeLePred100 a M →
    M ∣ 2 ^ 12 * 3 ^ 3 * abelianHeightsDef_422 W

def IsWittSubspaceExistsPred216 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M ∧
    CoreArithmeticNs2810 f W.LFunction ∧ IsMatrixLinearExistsPred600 f

def IsWittSubspaceExistsPred192 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), IsAbelianHeightsPropPred32 W L f ∧
      abelianHeightsDef_422 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * abelianHeightsDef_422 W ∧ 1 ≤ c ∧
      IsAbelianHeightsMemPred4 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      IsNcardAbsExistsPred38 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C * (abelianHeightsDef_422 W : ℝ) ^ (2 + δ)

open scoped Classical in
def IsLinIndepNormExistsPred6 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 →
    IsGloballyMinimal W → IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + θ + δ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) *
          core_arithmetic_eq_lem_88 (W.baseChange ℚ) P

def IsWittSubspaceEqPred1526 : Prop := IsAbelianHeightsExistsPred226 → IsWittSubspaceExistsPred216 → IsWittSubspaceExistsPred192 ∧ IsLinIndepNormExistsPred6

def IsWittSubspaceLePred40 : Prop :=
  ∀ (M N : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → 1 ≤ N → CoreArithmeticNs2810 f a →
    (∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) → IsWittSubspaceExistsPred156 a N

def IsWittSubspaceNeZeroPred50 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → CoreArithmeticNs2810 f a → a 1 ≠ 0 →
    IsMatrixLinearExistsPred600 f → IsPrimeLePred100 a M

def IsPrimeEqPred64 : Prop :=
  ∀ N p : ℕ, p.Prime → Gamma0 (p * N) ⊔ Subgroup.zpowers (matrixDetDef_74 N) = Gamma0 N

def IsPrimeDvdPred14 : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → IsPrimeLePred100 a M →
    (∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) → ¬ p ∣ M

def IsWittSubspaceEqPred138 : Prop := IsWittSubspaceLePred40 → IsPrimeEqPred64 → IsMatrixPrimeExistsPred14 → IsPrimeDvdPred14

def IsPrimeNeZeroPred8 : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → IsPrimeLePred100 a M → e ≠ 0 → (∀ n, a (p * n) = e * a n) →
    ¬ p ^ 2 ∣ M

def IsZmodEqPred10 : Prop := IsWittSubspaceLePred40 → IsPrimeEqPred64 → IsPrimeNeZeroPred8

noncomputable def sumZmodZmodDef_30 (a : ℕ → ℤ) (h : ℕ) (x : ZMod h) (τ : ℍ) : ℂ :=
  ∑' n : ℕ, if (n : ZMod h) = x then (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n else 0

def IsZmodExistsPred2 : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) (x : ZMod h), 1 ≤ M → h ^ 2 ∣ M → IsWittSubspaceExistsPred156 a M →
    ∃ g : CuspForm (Gamma1 M) 2, (g : ℍ → ℂ) = sumZmodZmodDef_30 a h x

noncomputable def sumZmodZmodDef_8 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (t : ZMod h) : ℍ → ℂ :=
  ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) •
    sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ k.val)

def IsCoeffZmodExistsPred : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) [NeZero h], 1 ≤ M → h ^ 3 ∣ M → IsWittSubspaceExistsPred156 a M →
    (∀ (x : ZMod h) (k n : ℕ), (n : ZMod h) ≠ x →
      (qExpansion 1 (sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ k))).coeff n = 0) ∧
    ∀ t : ZMod h, ∃ g : CuspForm (Gamma0 M) 2, (g : ℍ → ℂ) = sumZmodZmodDef_8 a M h t

def IsWittSubspaceEqPred1160 : Prop := IsZmodExistsPred2 → IsCoeffZmodExistsPred

def IsPrimeCoeffZmodLePred : Prop :=
  ∀ (a : ℕ → ℤ) (M h l : ℕ) [NeZero h] (e : ℤ) (t : ZMod h), 1 ≤ M → h ^ 3 ∣ M → IsWittSubspaceExistsPred156 a M →
    l.Prime → ¬ l ∣ h → (∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) →
      ∀ n, (qExpansion 1 (sumZmodZmodDef_8 a M h t)).coeff (l * n) =
        e * (qExpansion 1 (sumZmodZmodDef_8 a M h t)).coeff n -
          if l ∣ n ∧ ¬ l ∣ M then l * (qExpansion 1 (sumZmodZmodDef_8 a M h t)).coeff (n / l) else 0

def IsWittSubspaceEqPred444 : Prop := IsCoeffZmodExistsPred → IsPrimeCoeffZmodLePred

def IsPrimeZmodExistsPred12 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)], W.Δ ≠ 0 → IsPrimeEqZeroPred6 W a →
    IsPrimeLePred100 a M → p.Prime → 1 ≤ α → (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ,
      sumZmodZmodDef_30 a (p ^ α) 1 ∣[(2 : ℤ)] matrixDetDef_74 (M / p ^ α) =
        ZMod.stdAddChar (t : ZMod (p ^ α)) • sumZmodZmodDef_30 a (p ^ α) 1

def IsWittSubspaceEqPred1558 : Prop :=
  IsCoeffZmodExistsPred → IsPrimeCoeffZmodLePred → IsPrimeDvdPred14 → IsPrimeNeZeroPred8 → IsPrimeNeZeroPred34 → IsWittSubspaceLePred40 →
    IsPrimeEqPred64 → IsPrimeZmodExistsPred12

def IsMvpolyPolyWeightedHomogExistsPred16 : Prop :=
  ∀ (M : ℕ) (g : ModularForm (Gamma1 M) 4), 5 ≤ M → ∃ (A B : MvPolynomial (Fin 3) ℂ) (k : ℕ),
    A.IsWeightedHomogeneous ![4, 6, 4] k ∧ B.IsWeightedHomogeneous ![4, 6, 4] (k + 4) ∧
    (∃ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, sumDef_166 M τ] A ≠ 0) ∧
    ∀ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, sumDef_166 M τ] A * g τ =
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, sumDef_166 M τ] B

def IsWittSubspaceEqPred712 : Prop := MatrixLinearNs1166 → IsMvpolyPolyWeightedHomogExistsPred16

def IsHasSumCoprimeSumExistsPred : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (M h : ℕ) [NeZero h], h ∣ M → 2 < M / h → ∃ (b : ℕ → ℤ) (r : ℕ → ZMod h → ℚ),
    (∀ τ : ℍ, HasSum (fun n : ℕ => (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (κ * sumDef_166 M τ)) ∧
    ∀ i : ℕ, i.Coprime h → ∀ τ : ℍ, HasSum (fun n : ℕ => (∑ d : ZMod h, (r n (i * d) : ℂ) *
      ZMod.stdAddChar d) * Function.Periodic.qParam h τ ^ n)
        (κ * (sumDef_166 M ∣[(4 : ℤ)] (matrixDetDef_74 (M / h) ^ i)) τ)

def IsCoeffZmodNeZeroPred : Prop :=
  ∀ (M h : ℕ) [NeZero h] (g : CuspForm (Gamma1 M) 2) (b : ℕ → ℤ) (t : ZMod h), h ∣ M → 4 < M / h →
    g ≠ 0 → (∀ n, (qExpansion 1 g).coeff n = b n) →
    (g : ℍ → ℂ) ∣[(2 : ℤ)] matrixDetDef_74 (M / h) = ZMod.stdAddChar t • (g : ℍ → ℂ) →
      ∀ u : (ZMod h)ˣ, 2 * t * ((u : ZMod h) ^ 2 - 1) = 0

def IsWittSubspaceEqPred204 : Prop := IsMvpolyPolyWeightedHomogExistsPred16 → IsHasSumCoprimeSumExistsPred → IsCoeffZmodNeZeroPred

def IsWittSubspaceEqPred654 : Prop :=
  IsPrimeLePred22 → IsPrimeDvdPred14 → IsPrimeNeZeroPred8 → IsZmodExistsPred2 → IsPrimeZmodExistsPred12 → IsCoeffZmodNeZeroPred →
    IsWittSubspaceNeZeroPred36

def IsPrimeZmodExistsPred : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)] (f : CuspForm (Gamma0 M) 2),
    W.Δ ≠ 0 → IsPrimeEqZeroPred6 W a → IsPrimeLePred100 a M → CoreArithmeticNs2810 f a → p.Prime → 1 ≤ α →
    (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ, sumZmodZmodDef_8 a M (p ^ α) t = f ∧
      ∀ t' : ZMod (p ^ α), t' ≠ t → sumZmodZmodDef_8 a M (p ^ α) t' = 0

def IsWittSubspaceEqPred802 : Prop :=
  IsCoeffZmodExistsPred → IsPrimeCoeffZmodLePred → IsPrimeDvdPred14 → IsPrimeNeZeroPred8 → IsPrimeNeZeroPred34 → IsWittSubspaceLePred40 →
    IsPrimeEqPred64 → IsPrimeZmodExistsPred

def IsZmodNeZeroPred : Prop :=
  ∀ (a : ℕ → ℤ) (M h c : ℕ) [NeZero h] (f : CuspForm (Gamma0 M) 2) (L : PeriodPair) (t : ZMod h),
    1 ≤ M → h ^ 3 ∣ M → 1 ≤ c → CoreArithmeticNs2810 f a → a 1 ≠ 0 → IsAbelianHeightsMemPred4 (Gamma0 M) a c L →
    sumZmodZmodDef_8 a M h t = f → ∀ u : (ZMod h)ˣ, sumZmodZmodDef_8 a M h ((u : ZMod h) ^ 2 * t) ≠ 0

def IsWittSubspaceEqPred900 : Prop := ComplexAnalyticNs44 → IsZmodNeZeroPred

def IsWittSubspaceEqPred680 : Prop :=
  IsPrimeLePred22 → IsPrimeDvdPred14 → IsPrimeNeZeroPred8 → IsAbelianHeightsExistsPred252 → IsAbelianHeightsExistsPred110 → IsPrimeZmodExistsPred → IsZmodNeZeroPred →
    IsWittSubspaceNeZeroPred36

def IsWittSubspaceEqPred1276 : Prop :=
  IsAbelianHeightsExistsPred252 → AbelianHeightsNs170 → IsWittSubspaceNeZeroPred50 → IsAbelianHeightsNeZeroPred66 → IsWittSubspaceNeZeroPred36 →
    IsAbsNeZeroPred42 → IsLinIndepExistsPred4 → IsAbelianHeightsExistsPred64 → IsLinIndepNormExistsPred8 → IsWittSubspaceExistsPred216 →
      IsWittSubspaceExistsPred192 ∧ IsLinIndepNormExistsPred6

end Corollaries

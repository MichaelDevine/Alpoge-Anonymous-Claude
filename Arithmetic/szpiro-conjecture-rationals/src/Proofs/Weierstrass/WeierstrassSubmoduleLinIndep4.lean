module
public import Proofs.Weierstrass.WeierstrassMatrixDet

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def weierstrassComplexDerivDef_2 : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), weierstrassComplexDef_33 W L f →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ → ∀ Ω : ℝ,
      (Ω = integralWeierstrassDef (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤
          C * (M : ℝ) ^ (θ + δ) * auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def auxDef_12888 : Prop :=
  AuxNs1978 → AuxNs4869 → complexDerivNormDef_3 → weierstrassDef_37 → weierstrassComplexNormDef_2 → weierstrassComplexDerivDef_2

def weierstrassComplexDef_17 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), weierstrassComplexDef_33 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ subgroupDef_36 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        subgroupComplexISupDef (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C * (M : ℝ) ^ (1 + δ) * auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def auxDef_8641 : Prop :=
  AuxNs1978 → AuxNs4869 → weierstrassComplexLogDef_5 → auxDef_10300 → auxDef_9873 →
    weierstrassComplexDef_28 → weierstrassComplexDef_17

open scoped Classical in
def weierstrassSubmoduleLinIndepDef_3 : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, weierstrassFilterDef (W.baseChange ℚ) (Q i) ≤ C * aux_decl_123 (W.baseChange ℚ) P

def auxDef_1067 : Prop :=
  weierstrassComplexLogDef_3 → auxDef_3177 → auxDef_12976 → matrixDetSumDef → weierstrassSubmoduleLinIndepDef_3

open scoped Classical in
def weierstrassTendstoNhdsDef_2 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → 1 ≤ weierstrassCardDef W ∧
    (∀ P : W.toAffine.Point, Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (nhds (weierstrassFilterDef W P))) ∧
    ∀ x y h, (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point).naiveHeight =
      log (max |(x.num : ℝ)| x.den)

def weierstrassComplexDef_16 : Prop :=
  ∀ (W : WeierstrassCurve ℝ) (L : PeriodPair) (Ω : ℝ), weierstrassComplexDef_10 (W.map Complex.ofRealHom) L →
    (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) →
      integralWeierstrassDef W = if 0 < W.Δ then 2 * |Ω| else |Ω|

def auxDef_1016 : Prop := weierstrassComplexDef_18 → complexFinsetSumDef_4 → weierstrassComplexDef_16

open scoped Classical in
def weierstrassLinIndepPrimeDef_2 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ B : ℝ), weierstrassComplexDef_33 W L f →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ →
    B = C * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ n : ℕ, n ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p s) → (n : ℝ) ≤ B)

def auxDef_9038 : Prop :=
  AuxNs1978 → AuxNs4869 → weierstrassPrimeDef_13 → weierstrassDef_51 → weierstrassComplexLogDef_5 → weierstrassPrimeComplexDef_2 →
    primeLogDef_2 → complexDerivNormDef_3 → weierstrassComplexNormDef_8 → weierstrassComplexLogDef_3 → finsetCardDef_36 → weierstrassLinIndepComplexDef →
      weierstrassLinIndepPrimeDef_2

def auxDef_13600 : Prop := aux_decl_844 → weierstrassLinIndepPrimeDef_2 ∧ weierstrassSubmoduleLinIndepDef_3

end AuxNs3019

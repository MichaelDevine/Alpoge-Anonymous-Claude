module
public import Proofs.Weierstrass.WeierstrassComplexCoeff
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep4
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField16
public import Proofs.NumberField.NumberFieldMvpolyFinrank125

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 aux_sym_5167.AuxNs5392 Real Module NumberField Height UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def aux_sym_7981 (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

def complexLogDef_4 : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → complexEventuallyNhdsDef_15 w → (∀ τ : ℍ, w (aux_sym_9510 M • τ) = w τ) →
    ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)), ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
      (m : ℝ) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M)

def weierstrassComplexLogDef_4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ),
    W.Δ ≠ 0 → weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M → weierstrassPrimeDef_23 W a →
    AuxNs4803 f a → ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ 200000 * log (2 * M) ∧ subgroupDef_36 (Gamma0 M) a c L

def logDef_14 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → AuxNs4803 f a → cardDef_11 a →
    integralComplexNormDef_2 f ≤ 10 * M * (1 + log M) ^ 4

def weierstrassComplexLogDef : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    weierstrassComplexDef_33 W L f → ∃ c D : ℕ, 1 ≤ c ∧ subgroupDef_36 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      subgroupComplexISupDef (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def weierstrassComplexDef_35 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAtInternal ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    IsGloballyMinimalInternal W →
      auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) ≤ aux_sym_7981 ε K (aux_sym_5228 W)

def weierstrassLogDef_4 : Prop :=
  weierstrassComplexCoeffDef → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAtInternal ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), weierstrassComplexDef_33 W L f ∧
        M ∣ 1728 * aux_sym_5228 W ∧ 1 ≤ c ∧ subgroupDef_36 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        subgroupComplexISupDef (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * aux_sym_5228 W * (9 + log (aux_sym_5228 W)) ^ 6 *
          aux_sym_7981 ε K (aux_sym_5228 W) ^ 2

def complexDerivNormDef_2 : Prop :=
  ∀ (r M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → AuxNs4803 f a →
    cardDef_11 a → complexDerivDef_29 a G → complexDef_604 f → ‖iteratedDeriv r G 1‖ ≤
      r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)

def complexNormExpDef_12 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → AuxNs4803 f a →
    cardDef_11 a → complexDerivDef_29 a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (100 * (1 + |s.im| + log M))

def auxDef_7102 (r n : ℕ) : ℕ :=
  r.factorial * (1000 * (n + 1)) ^ r * 3 ^ ((10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1)))

def complexDerivNormDef_7 : Prop :=
  ∀ (r n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (100 * (1 + |s.im| + m))) →
      ‖iteratedDeriv r G 1‖ ≤ auxDef_7102 r n * exp (m / (n + 1))

def complexLogDef_5 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (r : ℕ) (B : ℝ) : Prop :=
  (complexDef_604 f ∧ B = r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)) ∨
    ((∀ s : ℂ, 1 < s.re → G s ≠ 0) ∧ ∃ n : ℕ, B = auxDef_7102 r n * (M : ℝ) ^ (1 / (n + 1) : ℝ))

def weierstrassSubmoduleLinIndepDef_6 : Prop :=
  ∀ (ε K c : ℝ) (t : ℕ), 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAtInternal ε K → 0 < c →
    (∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B → ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P →
      c * logDef_64 A B ≤ filterDef_7 P) →
    (∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ s : Finset (auxDef_2138 A B), (∀ P ∈ s, IsOfFinAddOrder P) →
      s.card ≤ t) →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), weierstrassComplexDef_33 W L f → complexDerivDef_29 (W.baseChange ℚ).LFunction G →
      complexLogDef_5 f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (t : ℝ) ^ 2 * (4 / 3) ^ (k * k) * (2 / c) ^ k * B * aux_sym_7981 ε K (aux_sym_5228 W) *
            integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            weierstrassFilterDef (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * aux_decl_123 (W.baseChange ℚ) P

def weierstrassComplexLogDef_8 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAtInternal ε K →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (B : ℝ),
      weierstrassComplexDef_33 W L f → complexDerivDef_29 (W.baseChange ℚ).LFunction G → complexLogDef_5 f G 0 B →
      ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ s : ℚ, G 1 = s * Ω → G 1 ≠ 0 →
        |(s.num : ℝ)| ≤ 10 ^ 9 * (1 + log M) ^ 3 * B * aux_sym_7981 ε K (aux_sym_5228 W)

def weierstrassNumberFieldPrimeDef_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ¬ weierstrassMatrixZmodDef_4 W p → finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + 40

def weierstrassNumberFieldFinrankDef_44 : Prop :=
  (∀ (d : ℕ) (A : ℝ), aux_sym_6738 d (1 / 500) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ weierstrassMatrixZmodDef_4 W p →
      ht (aux_sym_4971 W) ≤ 100 * weierstrassFinrankIdealDef W + 50 * |A| * (1 + log |(discr F : ℝ)|) + 3000) ∧
  ∀ K : ℕ, 1 ≤ K → NaturalInequalityAtInternal (1 / 500) K → ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 →
    IsCoprime W.Δ W.c₄ → 3 ^ 350 * K ^ 7 ≤ aux_sym_5228 W → p.Prime → 13 ≤ p →
      weierstrassMatrixZmodDef_4 (W.baseChange ℚ) p

def numberFieldMvpolyFinrankDef_87 (d : ℕ) (ε : ℝ) (e H : ℕ) (C : ℝ) : Prop :=
  ∃ (G : MvPolynomial (Fin 5 × Fin 2) ℤ) (e' : ℕ), e' ≤ e ∧ mvpolyDef_47 G e' ∧
    ∑ m ∈ G.support, (G.coeff m).natAbs ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin 5 → Fin 2 → F, auxDef_10038 x →
      MvPolynomial.aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (prodDef_24 x) ≤ idealLogSumDef_2 x + ε * sumDef_78 x + log |(discr F : ℝ)| + C

def mvpolyLogCoeffDef : Prop :=
  ∀ (ε C : ℝ) (e H : ℕ), 0 < ε → ε ≤ 1 / 10 ^ 4 → (∀ d ≤ 24, numberFieldMvpolyFinrankDef_87 d ε e H C) →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ G.IsWeightedHomogeneous ![2, 3, 4] w ∧
      w ≤ 2400 * e ∧ ∑ m ∈ G.support, (G.coeff m).natAbs ≤ (H + 2) ^ 600 * (e + 2) ^ (10 ^ 5 * (e + 1)) ∧
      ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
        MvPolynomial.eval ![x, y, a] G ≠ 0 →
          (1 - 6000 * ε) * ((1 / 2) * log (max |(x : ℝ)| 1) +
            (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2))) ≤
            log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + |C| + 200

end AuxNs3019

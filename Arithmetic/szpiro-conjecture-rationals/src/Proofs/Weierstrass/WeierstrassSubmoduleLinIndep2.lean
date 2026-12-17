module
public import Proofs.Weierstrass.WeierstrassPrimeComplex2
public import Proofs.Computability.Computable122
public import Proofs.Weierstrass.WeierstrassFinrankLog
public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def auxDef_7904 : ℕ := 128

def auxDef_4434 (d s k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (d * s) ^ k

def aux_sym_8982 (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  C r (2 * n + 1) * t ^ 2 * P (2 * n + 1) * R k

def aux_sym_917 (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ :=
  96 * m * l * (n + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3)

def auxDef_6267 (S : ℕ → ℕ → ℕ → ℕ) (d k n : ℕ) : ℕ :=
  2 ^ (k * (k - 1) / 2) * S k 0 n * (2 * d) ^ (k - 1)

def auxDef_1246 (d k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1)

def auxDef_12493 (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  1 + aux_sym_8982 C P R t r k n + aux_sym_917 m l C P n

def auxDef_10846 (D : ℕ → ℕ) (n : ℕ) : ℕ := D n * (2 ^ 12 * 3 ^ 3) ^ 3

def auxDef_13845 (S : ℕ → ℕ → ℕ → ℕ) (r k n : ℕ) : ℕ := S r k n * (2 ^ 12 * 3 ^ 3) ^ 2

def auxDef_3004 (K : ℕ → ℕ) : ℕ → ℕ := auxDef_4434 (auxDef_7795 (K 49)) auxDef_7904

def auxDef_1799 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  aux_sym_8982 auxDef_12780 (auxDef_3665 K) (auxDef_3004 K) (auxDef_3712 (K 49))

def auxDef_4215 (K : ℕ → ℕ) : ℕ → ℕ :=
  aux_sym_917 auxDef_9683 auxDef_4721 auxDef_12780 (auxDef_3665 K)

def auxDef_8673 (K : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  auxDef_6267 (auxDef_1799 K) (auxDef_7795 (K 49))

def auxDef_14171 (K : ℕ → ℕ) : ℕ → ℕ := auxDef_1246 (auxDef_7795 (K 49))

def auxDef_4437 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  auxDef_12493 auxDef_9683 auxDef_4721 auxDef_12780 (auxDef_3665 K) (auxDef_3004 K)
    (auxDef_3712 (K 49))

def auxDef_8856 (K : ℕ → ℕ) : ℕ → ℕ := auxDef_10846 (auxDef_9851 K)

def auxDef_7906 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := auxDef_13845 (auxDef_1799 K)

open scoped Classical in
def weierstrassComplexLogDef_9 (C : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ auxDef_2138 A B), aux_sym_2112 A B ≠ 0 ∧ aux_sym_1463 A B ∧
      log (auxDef_564 (W.map (Int.castRingHom ℂ))) ≤ C * logDef_64 A B ∧
      ∀ P, weierstrassFilterDef (W.baseChange ℚ) P = filterDef_7 (e P)

open scoped Classical in
def weierstrassLinIndepComplexDef_6 (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      log (auxDef_564 (W.map (Int.castRingHom ℂ))) ^ k ≤ C k * aux_decl_123 (W.baseChange ℚ) P

open scoped Classical in
def weierstrassLinIndepComplexDef_3 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), weierstrassComplexDef_33 W L f →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P

def weierstrassPrimeComplexDef_3 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), weierstrassComplexDef_33 W L f →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p r) → m ≠ 0 →
        (m : ℝ) ≤ C n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def weierstrassSubmoduleLinIndepDef_5 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), weierstrassComplexDef_33 W L f →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, weierstrassFilterDef (W.baseChange ℚ) (Q i) ≤ C k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def weierstrassSubmoduleLinIndepDef_2 (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, weierstrassFilterDef (W.baseChange ℚ) (Q i) ≤ C k * aux_decl_123 (W.baseChange ℚ) P

open scoped Classical in
def weierstrassLinIndepPrimeDef (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ B : ℝ), weierstrassComplexDef_33 W L f →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ →
    B = C r k n * (aux_sym_5228 W : ℝ) ^ (1 / 2 + 1 / ((n : ℝ) + 1)) *
      (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ m : ℕ, m ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p s) → (m : ℝ) ≤ B)

def weierstrassDef_68 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), weierstrassComplexDef_33 W L f ∧
      aux_sym_5228 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * aux_sym_5228 W ∧ 1 ≤ c ∧
      subgroupDef_36 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      subgroupComplexISupDef (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C n * (aux_sym_5228 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

open scoped Classical in
def weierstrassLinIndepComplexDef_2 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    complexDerivDef_29 (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (aux_sym_5228 W : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P

def auxDef_11470 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) →
    weierstrassLinIndepComplexDef_3 (auxDef_1799 K) ∧ weierstrassPrimeComplexDef_3 (auxDef_4215 K) ∧
      weierstrassSubmoduleLinIndepDef_5 (auxDef_8673 K) ∧ weierstrassLinIndepComplexDef_6 (auxDef_3004 K)

def auxDef_3983 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) →
    weierstrassLinIndepPrimeDef (auxDef_4437 K) ∧ weierstrassSubmoduleLinIndepDef_2 (auxDef_14171 K)

def auxDef_10405 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → weierstrassDef_50 →
    weierstrassDef_68 (auxDef_8856 K) ∧ weierstrassLinIndepComplexDef_2 (auxDef_7906 K)

def auxDef_4860 : Prop := weierstrassDef_67 → tendstoNhdsFilterDef_2 → weierstrassComplexLogDef_9 auxDef_7904

def auxDef_2276 : Prop :=
  ∀ d s : ℕ, weierstrassComplexLogDef_9 s → auxDef_3177 → auxDef_8933 (1 / (d : ℝ)) → matrixDetSumDef →
    weierstrassLinIndepComplexDef_6 (auxDef_4434 d s)

def auxDef_7110 : Prop :=
  ∀ (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), AuxNs1978 → AuxNs4869 →
    weierstrassDef_51 → complexDerivNormDef_10 C → weierstrassComplexNormDef_7 P → weierstrassComplexLogDef_9 s →
    finsetCardDef_10 t → weierstrassLinIndepComplexDef_6 R → weierstrassLinIndepComplexDef_3 (aux_sym_8982 C P R t)

def auxDef_6832 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ), AuxNs1978 → AuxNs4869 → weierstrassPrimeDef_13 →
    weierstrassDef_51 → weierstrassComplexLogDef_7 m → weierstrassPrimeComplexDef_2 → primeLogDef_7 l →
    complexDerivNormDef_10 C → weierstrassComplexNormDef_7 P → weierstrassPrimeComplexDef_3 (aux_sym_917 m l C P)

def auxDef_9355 : Prop :=
  ∀ (S : ℕ → ℕ → ℕ → ℕ) (d s : ℕ), weierstrassLinIndepComplexDef_3 S → weierstrassDef_37 → weierstrassComplexLogDef_9 s →
    auxDef_3177 → auxDef_8933 (1 / (d : ℝ)) → matrixDetSumDef →
    weierstrassSubmoduleLinIndepDef_5 (auxDef_6267 S d)

def auxDef_9722 : Prop :=
  ∀ d s : ℕ, weierstrassComplexLogDef_9 s → auxDef_3177 → auxDef_8933 (1 / (d : ℝ)) → matrixDetSumDef →
    weierstrassSubmoduleLinIndepDef_2 (auxDef_1246 d)

def auxDef_13133 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), AuxNs1978 → AuxNs4869 →
    weierstrassPrimeDef_13 → weierstrassDef_51 → weierstrassComplexLogDef_7 m → weierstrassPrimeComplexDef_2 → primeLogDef_7 l →
    complexDerivNormDef_10 C → weierstrassComplexNormDef_7 P → weierstrassComplexLogDef_9 s → finsetCardDef_10 t →
    weierstrassLinIndepComplexDef_6 R → weierstrassLinIndepPrimeDef (auxDef_12493 m l C P R t)

def auxDef_9243 : Prop :=
  ∀ (D : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ), weierstrassComplexDef_31 → AuxNs1978 → auxDef_12913 →
    weierstrassDef_51 → weierstrassDef_57 → weierstrassDef_22 D → weierstrassLinIndepComplexDef_3 S →
    weierstrassDef_50 → weierstrassDef_68 (auxDef_10846 D) ∧
      weierstrassLinIndepComplexDef_2 (auxDef_13845 S)

def computableDef_133 : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (fun p : ℕ × ℕ × ℕ => auxDef_1799 K p.1 p.2.1 p.2.2) ∧
    Computable (auxDef_4215 K) ∧ Computable₂ (auxDef_8673 K) ∧
    Computable (auxDef_3004 K) ∧ Computable (auxDef_14171 K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => auxDef_4437 K p.1 p.2.1 p.2.2) ∧
    Computable (auxDef_8856 K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => auxDef_7906 K p.1 p.2.1 p.2.2)

end AuxNs3019

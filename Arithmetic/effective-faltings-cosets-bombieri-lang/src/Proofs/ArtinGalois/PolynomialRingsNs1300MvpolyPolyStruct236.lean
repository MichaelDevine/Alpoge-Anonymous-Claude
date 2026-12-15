module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Corollaries.PolynomialRingsNs1300

open AbcStatement MvPolynomial

def MvpolyPolyStruct236 (m : ℕ) : Type := FractionRing (MvPolynomial (Fin m) ℚ)

instance (m : ℕ) : Field (MvpolyPolyStruct236 m) := inferInstanceAs (Field (FractionRing _))

instance (m : ℕ) : Algebra (MvPolynomial (Fin m) ℚ) (MvpolyPolyStruct236 m) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance (m : ℕ) : IsFractionRing (MvPolynomial (Fin m) ℚ) (MvpolyPolyStruct236 m) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance (m : ℕ) : CharZero (MvpolyPolyStruct236 m) :=
  (RingHom.charZero_iff (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (MvpolyPolyStruct236 m))).1
    inferInstance

def mvpolyPolyDef_706 (m : ℕ) : Fin (m + 1) → MvpolyPolyStruct236 m :=
  Fin.cons 1 fun i => algebraMap (MvPolynomial (Fin m) ℚ) (MvpolyPolyStruct236 m) (X i)

def IsSmoothForm {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ x : Fin n → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i F) = 0) → x = 0

theorem mvpoly_poly_ne_zero_lem_196 (m : ℕ) (b : Fin (m + 1)) : mvpolyPolyDef_706 m b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [mvpolyPolyDef_706]
  · simp only [mvpolyPolyDef_706, Fin.cons_succ, ne_eq]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact X_ne_zero i

def mvpolyPolyDef_1398 (m N : ℕ)
    (deriv_sum_eq_of_coeff_lem : Module.Basis (Fin m) (MvpolyPolyStruct236 m) (Derivation ℚ (MvpolyPolyStruct236 m) (MvpolyPolyStruct236 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (mvpolyPolyDef_706 m)) = ⊤)
    (h_step_hyp_2004 : aeval (mvpolyPolyDef_706 m) F ≠ 0) : Pair where
  K := MvpolyPolyStruct236 m
  M := m
  x := mvpolyPolyDef_706 m
  x_zero := rfl
  x_ne := mvpoly_poly_ne_zero_lem_196 m
  adjoin_x := hadj
  n := m
  deriv_sum_eq_of_coeff_lem := deriv_sum_eq_of_coeff_lem
  r := 1
  g := fun _ => F
  deg := fun _ => N
  homogeneous := fun _ => hF
  proper := ⟨0, h_step_hyp_2004⟩

def primeSpectrumSubmoduleCoeffDef (m e : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ) (i : Fin (m + 1)) :
    MvpolyPolyStruct236 m :=
  mvpolyPolyDef_706 m i ^ e / aeval (mvpolyPolyDef_706 m) F

def mvpolyPolyDef_402 (P : Pair) (b : Fin (P.M + 1)) (G : MvPolynomial (Fin (P.M + 1)) ℤ) : P.artin_galois_eq_lem_7100 b :=
  aeval (fun i => (⟨P.x i / P.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : P.artin_galois_eq_lem_7100 b)) G

def IsMvpolyPolyAbsExistsPred2 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothForm F →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∃ c > (0 : ℝ), ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 → eval x G ≠ 0 →
        c * ((⨆ i, |x i| : ℤ) : ℝ) ^ ((N : ℝ) - n - ε) ≤ (naturalRadical (eval x F).natAbs : ℝ)

def IsMvpolyPolyExistsPred186 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothForm F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def IsArtinGaloisEqPred1650 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyAbsExistsPred2

def IsArtinGaloisEqPred1894 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyExistsPred186

def IsArtinGaloisExistsPred450 : Prop :=
  ∀ m : ℕ, ∃ deriv_sum_eq_of_coeff_lem : Module.Basis (Fin m) (MvpolyPolyStruct236 m)
      (Derivation ℚ (MvpolyPolyStruct236 m) (MvpolyPolyStruct236 m)),
    ∀ i j : Fin m, deriv_sum_eq_of_coeff_lem j (mvpolyPolyDef_706 m i.succ) = if i = j then 1 else 0

def IsArtinGaloisEqPred224 : Prop :=
  ∀ m : ℕ, IntermediateField.adjoin ℚ (Set.range (mvpolyPolyDef_706 m)) = ⊤

def IsMvpolyPolyNeZeroPred4 : Prop :=
  ∀ (m N : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ), F.IsHomogeneous N → F ≠ 0 →
    aeval (mvpolyPolyDef_706 m) F ≠ 0

def IsMatrixDetExistsPred52 : Prop :=
  ∀ (m : ℕ) (deriv_sum_eq_of_coeff_lem : Module.Basis (Fin m) (MvpolyPolyStruct236 m)
      (Derivation ℚ (MvpolyPolyStruct236 m) (MvpolyPolyStruct236 m))),
    (∀ i j : Fin m, deriv_sum_eq_of_coeff_lem j (mvpolyPolyDef_706 m i.succ) = if i = j then 1 else 0) → ∀ b : Fin (m + 1),
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (Matrix.of fun l k => deriv_sum_eq_of_coeff_lem k (mvpolyPolyDef_706 m (b.succAbove l) / mvpolyPolyDef_706 m b)).det =
          s * (mvpolyPolyDef_706 m b)⁻¹ ^ (m + 1)

def MvpolyPolyMatrixStruct10 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (m : ℕ) (D : Fin m → Derivation ℚ K K) (t : Fin m → K)
    (P : Fin m → MvPolynomial (Fin m) ℚ), (∀ i, aeval t (P i) ≠ 0) →
      (Matrix.of fun i k => D k (aeval t (P i)) / aeval t (P i)).det =
        aeval t (Matrix.of fun i l => pderiv l (P i)).det *
          (Matrix.of fun l k => D k (t l)).det / ∏ i, aeval t (P i)

def IsMvpolyPolyIdealNeZeroPred12 : Prop :=
  ∀ (m N : ℕ) (deriv_sum_eq_of_coeff_lem : Module.Basis (Fin m) (MvpolyPolyStruct236 m)
      (Derivation ℚ (MvpolyPolyStruct236 m) (MvpolyPolyStruct236 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (mvpolyPolyDef_706 m)) = ⊤)
    (h_step_hyp_2004 : aeval (mvpolyPolyDef_706 m) F ≠ 0), IsSmoothForm F →
    ∀ (b : Fin (m + 1)) (q : PrimeSpectrum ((mvpolyPolyDef_1398 m N deriv_sum_eq_of_coeff_lem F hF hadj h_step_hyp_2004).artin_galois_eq_lem_7100 b)),
      mvpolyPolyDef_402 _ b F ∈ q.asIdeal →
        ∃ l : Fin m, mvpolyPolyDef_402 _ b (pderiv (b.succAbove l) F) ∉ q.asIdeal

def IsMvpolyPolyNeZeroPred6 : Prop :=
  ∀ (m N : ℕ) (deriv_sum_eq_of_coeff_lem : Module.Basis (Fin m) (MvpolyPolyStruct236 m)
      (Derivation ℚ (MvpolyPolyStruct236 m) (MvpolyPolyStruct236 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (mvpolyPolyDef_706 m)) = ⊤)
    (h_step_hyp_2004 : aeval (mvpolyPolyDef_706 m) F ≠ 0),
    (∀ i j : Fin m, deriv_sum_eq_of_coeff_lem j (mvpolyPolyDef_706 m i.succ) = if i = j then 1 else 0) → IsSmoothForm F →
      m + 1 ≤ N → ∀ i : Fin (m + 1),
        (mvpolyPolyDef_1398 m N deriv_sum_eq_of_coeff_lem F hF hadj h_step_hyp_2004).IsSumProdExistsPred2 1 0 (primeSpectrumSubmoduleCoeffDef m (N - (m + 1)) F i)

def IsArtinGaloisEqPred572 : Prop :=
  IsMatrixDetExistsPred52 → MvpolyPolyMatrixStruct10 → IsMvpolyPolyIdealNeZeroPred12 → IsMvpolyPolyNeZeroPred6

def IsMvpolyPolyExistsPred318 : Prop :=
  ∀ (m : ℕ) (A : Subalgebra ℚ (MvpolyPolyStruct236 m)), A.FG →
    ∃ (G : MvPolynomial (Fin (m + 1)) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ y : Fin (m + 1) → ℤ, eval y G ≠ 0 → y 0 ≠ 0 ∧ ∃ φ : A →ₐ[ℚ] ℚ,
        ∀ (i : Fin m) (h : mvpolyPolyDef_706 m i.succ ∈ A), φ ⟨_, h⟩ = (y i.succ : ℚ) / y 0

def IsMvpolyPolyNeZeroPred40 : Prop :=
  ∀ (m N : ℕ) (deriv_sum_eq_of_coeff_lem : Module.Basis (Fin m) (MvpolyPolyStruct236 m)
      (Derivation ℚ (MvpolyPolyStruct236 m) (MvpolyPolyStruct236 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (mvpolyPolyDef_706 m)) = ⊤)
    (h_step_hyp_2004 : aeval (mvpolyPolyDef_706 m) F ≠ 0) (y : Fin (m + 1) → ℤ),
    Finset.univ.gcd y = 1 → y 0 ≠ 0 → eval y F ≠ 0 →
      (mvpolyPolyDef_1398 m N deriv_sum_eq_of_coeff_lem F hF hadj h_step_hyp_2004).IsPrimeSpectrumIdealNormIdealLtPred4 (F := ℚ)
          (fun i => (y i : ℚ) / y 0) = Real.log (naturalRadical (eval y F).natAbs)

def AbelianHeightsNs326 : Prop :=
  ∀ (n e : ℕ) (y : Fin (n + 1) → ℤ) (s : ℚ), Finset.univ.gcd y = 1 → y 0 ≠ 0 → s ≠ 0 →
    Height.logHeight (fun i => ((y i : ℚ) / y 0) ^ e * s) = e * Real.log ((⨆ i, |y i| : ℤ) : ℝ)

def IsArtinGaloisEqPred1662 : Prop :=
  IsAbelianHeightsExistsPred142 → IsArtinGaloisExistsPred450 → IsArtinGaloisEqPred224 → IsMvpolyPolyNeZeroPred4 →
    IsMvpolyPolyNeZeroPred6 → IsMvpolyPolyExistsPred318 → IsMvpolyPolyNeZeroPred40 → AbelianHeightsNs326 →
      IsMvpolyPolyAbsExistsPred2

def IsArtinGaloisEqPred938 : Prop := IsMvpolyPolyAbsExistsPred2 → IsMvpolyPolyExistsPred186

end Corollaries.PolynomialRingsNs1300

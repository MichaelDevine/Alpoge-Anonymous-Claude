import Proofs.AbelianHeights.FieldFinPlaceLog

noncomputable section

namespace Arithmetic2.LevelSeven.Field

open Classical MvPolynomial Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven.ExplicitInequalities IntermediateField NumberField Height Module
open IsDedekindDomain ArtinGaloisNs780

namespace MatrixLinearNs488

def IsPolyEqPred {L : Type} [Field L] [Algebra ℂ L] (x e : L) : Prop :=
  @IsIntegral (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra e

def IsMvpolyPolyTotDegExistsPred2 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (B : ℕ) (e : L) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℂ, P.totalDegree ≤ B ∧ aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def IsPolyNatDegSumExistsPred (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y e : L) : Prop :=
  IsMvpolyPolyTotDegExistsPred2 n f x y (polynomialRingsDef_480 n) e ∧ ∃ r : Fin n → Polynomial ℂ, (∀ j, (r j).natDegree ≤ polynomialRingsDef_480 n) ∧
    e ^ n + ∑ j, Polynomial.aeval x (r j) * e ^ (j : ℕ) = 0

def IsPolyPropPred2 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L)
    (ε : Fin 4 → Fin 7 → L) : Prop :=
  ∃ (γ η : L) (E : Fin 4 → Fin 7 → Fin 4 → L), IsPolyNatDegSumExistsPred n f x y γ ∧ IsPolyNatDegSumExistsPred n f x y η ∧
    (∀ i a j, IsPolyNatDegSumExistsPred n f x y (E i a j)) ∧ ϖ ^ n = Polynomial.aeval x f * γ ∧
    ∑ i, ∑ a, ε i a = 1 + Polynomial.aeval x f * η ∧
    ∀ i a, a ≠ 0 → ε i a * matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i = ϖ * E i a 0 + Polynomial.aeval x f * E i a 1 ∧
      ε i a * ϖ ^ (a : ℕ) = matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i * E i a 2 + Polynomial.aeval x f ^ 7 * E i a 3

def IsPolyPropPred (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L) (ε : Fin 4 → Fin 7 → L) :
    Prop :=
  ∃ (A U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ) (E : Fin 4 → Fin 7 → Fin 2 → L),
    (∀ i a j, IsPolyNatDegSumExistsPred n f x y (E i a j)) ∧ A.totalDegree ≤ polynomialRingsDef_480 n ∧ U.totalDegree ≤ polynomialRingsDef_480 n ∧
    A.totalDegree + 2 * polynomialRingsDef_12 n < polynomialRingsDef_12 n * f.natDegree ∧ r.Monic ∧ r.natDegree ≤ polynomialRingsDef_480 n ∧
    aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    ∀ i a, ε i a * aeval ![x, y] A = ϖ ^ (polynomialRingsDef_12 n / sumDef_10 a) * E i a 0 + Polynomial.aeval x f ^ polynomialRingsDef_12 n * E i a 1

def IsPolyPropPred12 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) :
    Prop :=
  ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), IsPolyNatDegSumExistsPred n f x y ϖ ∧ (∀ i a, IsPolyNatDegSumExistsPred n f x y (ε i a)) ∧
    IsPolyPropPred2 n c f x y ϖ ε ∧ IsPolyPropPred n f x y ϖ ε

def IsMvpolyPolyMvpolyEqZeroPred4 (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℂ, aeval ![x, y] P = 0 → Φ ∣ P

def IsMvpolyPolyPropPred180 (n : ℕ) (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L]
    (x y : L) : Prop :=
  ∀ e, IsPolyEqPred x e → ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < Φ.totalDegree) ∧
    aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def ArtinGaloisNs86 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, IsPolyEqPred x e → ∀ m : ℕ, ∃ e' w, IsPolyEqPred x e' ∧ IsPolyEqPred x w ∧ e = e' + Polynomial.aeval x f ^ m * w ∧
    IsMvpolyPolyTotDegExistsPred2 n f x y ((m + 2 * n ^ 2) * f.natDegree + n) e'

def IsMvpolyPolyTotDegNeZeroPred (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, IsPolyEqPred x e → ∀ (G : Polynomial ℂ) (Q : MvPolynomial (Fin 2) ℂ) (B : ℕ), G ≠ 0 → Q.totalDegree ≤ B →
    aeval ![x, y] Q = Polynomial.aeval x G * (Polynomial.aeval x f ^ (2 * n ^ 2) * e) → IsMvpolyPolyTotDegExistsPred2 n f x y B e

def IsPolynomialRingsEqPred1432 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e (D : ℕ), IsPolyEqPred x e → IsMvpolyPolyTotDegExistsPred2 n f x y D e → n * (D + n) ≤ polynomialRingsDef_480 n → IsPolyNatDegSumExistsPred n f x y e

def TensorLiouvilleDerivNs (n : ℕ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ A : MvPolynomial (Fin 2) ℂ, aeval ![x, y] A ≠ 0 → ∃ (U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ),
    r.Monic ∧ aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    U.totalDegree ≤ 2 * n * (A.totalDegree + n) ∧ r.natDegree ≤ n * (A.totalDegree + n)

def IsAbsLePred118 (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∀ v, v ∈ T ↔ Place ℂ v ∧ (∃ t, IsPolynomialRingsIffPred48 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1

def IsCoreArithmeticExistsPred298 (c : Fin 4 → Fin 3 → ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∀ v ∈ T, ((cl v).2 = 0 ∨ IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin 2 → L,
    (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1

def IsPolyPropPred8 (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, IsPolyEqPred x u → IsPolyEqPred x w → ∀ m : ℕ, (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ IsPolynomialRingsIffPred48 (v w) ≤ IsPolynomialRingsIffPred48 (v u)) ∨
    (m : ℤ) * IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) ≤ IsPolynomialRingsIffPred48 (v u)) →
    ∃ b c, IsPolyEqPred x b ∧ IsPolyEqPred x c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def IsMvpolyPolyPropPred120 (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L)
    (T : Finset (Valuation L Γ)) : Prop :=
  (∀ v ∈ T, ∀ e, IsPolyEqPred x e → v e ≤ 1) ∧ (∀ v ∈ T, IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
  ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
    ∃ e, IsPolyEqPred x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ IsPolynomialRingsIffPred48 (v (e - τ v))

def IsIdealFinrankExpExistsPred (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∃ A : MvPolynomial (Fin 2) ℂ, A.totalDegree + 2 * polynomialRingsDef_12 n < polynomialRingsDef_12 n * f.natDegree ∧ aeval ![x, y] A ≠ 0 ∧
    ∀ v ∈ T, ((polynomialRingsDef_12 n / sumDef_10 (cl v).2 : ℕ) : ℤ) ≤ IsPolynomialRingsIffPred48 (v (aeval ![x, y] A))

def IsPolyPropPred4 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, IsPolyEqPred x u → IsPolyEqPred x w → ∀ m MatrixLinearNs1492 val_lt_lem_206 : ℕ, IsMvpolyPolyTotDegExistsPred2 n f x y MatrixLinearNs1492 u → IsMvpolyPolyTotDegExistsPred2 n f x y val_lt_lem_206 w → m ≤ polynomialRingsDef_12 n →
    MatrixLinearNs1492 + val_lt_lem_206 ≤ 10 ^ 5 * n ^ 6 → (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ IsPolynomialRingsIffPred48 (v w) ≤ IsPolynomialRingsIffPred48 (v u)) ∨
      (m : ℤ) * IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) ≤ IsPolynomialRingsIffPred48 (v u)) →
    ∃ b c, IsPolyNatDegSumExistsPred n f x y b ∧ IsPolyNatDegSumExistsPred n f x y c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def IsPolyPropPred6 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (T : Finset (Valuation L Γ)) (cl : Valuation L Γ → Fin 4 × Fin 7) (ϖ : L) (ε : Fin 4 → Fin 7 → L) : Prop :=
  IsPolyEqPred x ϖ ∧ IsMvpolyPolyTotDegExistsPred2 n f x y (30 * n ^ 4) ϖ ∧ IsPolyNatDegSumExistsPred n f x y ϖ ∧
  (∀ i a, IsPolyEqPred x (ε i a) ∧ IsMvpolyPolyTotDegExistsPred2 n f x y (1600 * n ^ 4) (ε i a) ∧ IsPolyNatDegSumExistsPred n f x y (ε i a)) ∧
  ∀ v ∈ T, IsPolynomialRingsIffPred48 (v ϖ) = 1 ∧ ∀ i a, (cl v = (i, a) → ε i a = 1 ∨ (polynomialRingsDef_12 n : ℤ) ≤ IsPolynomialRingsIffPred48 (v (ε i a - 1))) ∧
    (cl v ≠ (i, a) → ε i a = 0 ∨ (polynomialRingsDef_12 n : ℤ) ≤ IsPolynomialRingsIffPred48 (v (ε i a)))

theorem mvpoly_poly_supp_mem_lem_124 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem supp_coeff_mem_of_mvpoly_poly_lem_132 {R L : Type} [CommRing R] [Field L] [Algebra R L] (x y : L)
    (Q : MvPolynomial (Fin 2) R) :
    aeval ![x, y] Q = ∑ s ∈ Q.support, algebraMap R L (Q.coeff s) * (x ^ (s 0) * y ^ (s 1)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem tot_deg_le_of_mvpoly_poly_lem_28 {R : Type} [CommSemiring R] (Q : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) (hs : s ∈ Q.support) : s 0 + s 1 ≤ Q.totalDegree := by
  have := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem matrix_linear_exists_of_prime_spectrum_ideal_lem {R : Type} [CommRing R] [IsDedekindDomain R] {u w g : R} (hu : u ≠ 0)
    (hg : g ≠ 0) (h : ∀ P : IsDedekindDomain.HeightOneSpectrum R, g ∈ P.asIdeal →
      (w ≠ 0 ∧ multiplicity P.asIdeal (Ideal.span {w}) ≤ multiplicity P.asIdeal (Ideal.span {u})) ∨
      multiplicity P.asIdeal (Ideal.span {g}) ≤ multiplicity P.asIdeal (Ideal.span {u})) :
    ∃ b c, u = w * b + g * c := by
  have hgs : Ideal.span {g} ≠ ⊥ := by simpa using hg
  have hus : Ideal.span {u} ≠ ⊥ := by simpa using hu
  have hI : Ideal.span {w} ⊔ Ideal.span {g} ≠ ⊥ := ne_bot_of_le_ne_bot hgs le_sup_right
  have hdvd : Ideal.span {w} ⊔ Ideal.span {g} ∣ Ideal.span {u} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hus,
      Multiset.le_iff_count]
    intro K
    by_cases hK : K ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {w} ⊔ Ideal.span {g})
    · have hpr : Prime K := UniqueFactorizationMonoid.prime_of_normalized_factor K hK
      have h_ne_zero_hyp_120 : K ≠ ⊥ := hpr.ne_zero
      let P : IsDedekindDomain.HeightOneSpectrum R := ⟨K, Ideal.isPrime_of_prime hpr, h_ne_zero_hyp_120⟩
      change Multiset.count P.asIdeal _ ≤ Multiset.count P.asIdeal _
      rw [P.count_normalizedFactors_eq_multiplicity hI,
        P.count_normalizedFactors_eq_multiplicity hus]
      have h_eq_hyp_8700 := P.multiplicity_le_of_ideal_ge
        (le_sup_right : Ideal.span {g} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hgs
      by_cases h_step_hyp_13988 : g ∈ P.asIdeal
      · rcases h P h_step_hyp_13988 with ⟨hw, hwu⟩ | hgu
        · have hws : Ideal.span {w} ≠ ⊥ := by simpa using hw
          exact (P.multiplicity_le_of_ideal_ge
            (le_sup_left : Ideal.span {w} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hws).trans hwu
        · exact h_eq_hyp_8700.trans hgu
      · have h0 : multiplicity P.asIdeal (Ideal.span {g}) = 0 := by
          refine multiplicity_eq_zero_of_not_dvd ?_
          rw [Ideal.dvd_span_singleton]
          exact h_step_hyp_13988
        omega
    · rw [Multiset.count_eq_zero.mpr hK]
      exact Nat.zero_le _
  have hmem : u ∈ Ideal.span {w} ⊔ Ideal.span {g} :=
    Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self u)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨b, c, by rw [← hyz]; ring⟩

def matrixLinearDef_1272 : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex (0, k)
  map_zero' := rfl
  map_add' a b := by
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

def matrixLinearDef_576 : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative matrixLinearDef_1272)

theorem matrix_linear_eq_lem_11314 (k : ℤ) :
    matrixLinearDef_576 (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem matrix_linear_eq_zero_lem_668 (k : ℤ) : IsPolynomialRingsIffPred48 (matrixLinearDef_576 (WithZero.exp k)) = -k ∧
    matrixLinearDef_900 (matrixLinearDef_576 (WithZero.exp k)) = 0 := by
  rw [matrix_linear_eq_lem_11314]
  constructor
  · simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl
  · simp only [matrixLinearDef_900, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl

theorem mono_abs_ne_zero_lem : Monotone matrixLinearDef_576 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at hab ⊢
  rw [WithZero.exp_le_exp] at hab
  rw [matrix_linear_eq_lem_11314, matrix_linear_eq_lem_11314, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, hab⟩

theorem abs_lt_lem_196 {a : WithZero (Multiplicative ℤ)} (ha : a < 1) : matrixLinearDef_576 a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero]
    exact zero_lt_one
  rw [← WithZero.exp_log ha0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  rw [← map_one matrixLinearDef_576, ← WithZero.exp_zero, matrix_linear_eq_lem_11314, matrix_linear_eq_lem_11314,
    WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, ha⟩

def primeSpectrumDef_22 {R : Type} (L : Type) [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) : Valuation L Γ :=
  (P.valuation L).map matrixLinearDef_576 mono_abs_ne_zero_lem

theorem ideal_exists_of_prime_spectrum_lem_4 {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) :
    (∀ g, matrixLinearDef_900 (primeSpectrumDef_22 L P g) = 0) ∧ (∃ t, IsPolynomialRingsIffPred48 (primeSpectrumDef_22 L P t) = 1) ∧
    (∀ r : R, r ≠ 0 →
      IsPolynomialRingsIffPred48 (primeSpectrumDef_22 L P (algebraMap R L r)) = multiplicity P.asIdeal (Ideal.span {r})) ∧
    (∀ r : R, r ∈ P.asIdeal → primeSpectrumDef_22 L P (algebraMap R L r) < 1) ∧
    (∀ r : R, primeSpectrumDef_22 L P (algebraMap R L r) ≤ 1) := by
  refine ⟨fun g => ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [primeSpectrumDef_22, Valuation.map_apply]
    rcases eq_or_ne (P.valuation L g) 0 with h | h
    · rw [h, map_zero]
      simp [matrixLinearDef_900]
    · rw [← WithZero.exp_log h]
      exact (matrix_linear_eq_zero_lem_668 _).2
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L
    refine ⟨π, ?_⟩
    rw [primeSpectrumDef_22, Valuation.map_apply, hπ, (matrix_linear_eq_zero_lem_668 _).1]
    rfl
  · rw [primeSpectrumDef_22, Valuation.map_apply, P.valuation_of_algebraMap,
      P.intValuation_eq_exp_neg_multiplicity hr, (matrix_linear_eq_zero_lem_668 _).1, neg_neg]
  · rw [primeSpectrumDef_22, Valuation.map_apply]
    exact abs_lt_lem_196 ((P.valuation_lt_one_iff_mem (K := L) r).mpr hr)
  · rw [primeSpectrumDef_22, Valuation.map_apply, ← map_one matrixLinearDef_576]
    exact mono_abs_ne_zero_lem (P.valuation_le_one (K := L) r)

theorem matrix_linear_eq_lem_6794 (r : ℝ) (k : ℤ) :
    IsPolynomialRingsIffPred48 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  unfold IsPolynomialRingsIffPred48
  rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe]
  simp

theorem matrix_linear_iff_lem_152 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem matrix_linear_iff_lem_1216 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem matrix_linear_eq_lem_9350 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), a + b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp

theorem matrix_linear_eq_lem_510 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_one]
  rfl

theorem matrix_linear_eq_lem_9088 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨⟨r, k⟩, rfl⟩ : ∃ q : ℝ × ℤ, u = Multiplicative.ofAdd (toLex q) :=
    ⟨ofLex (Multiplicative.toAdd u), by simp⟩
  have hr : r = 0 := by
    unfold matrixLinearDef_900 at hl
    rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe] at hl
    simpa using hl
  subst hr
  rw [matrix_linear_eq_lem_6794]
  simp

theorem matrix_linear_eq_lem_3056 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (g : L)
    (hg : g ≠ 0) : ∃ k : ℤ, v g =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧ IsPolynomialRingsIffPred48 (v g) = k :=
  ⟨IsPolynomialRingsIffPred48 (v g), matrix_linear_eq_lem_9088 (v g) ((Valuation.ne_zero_iff v).mpr hg) (core_arithmetic_eq_lem_15176 g), rfl⟩

theorem matrix_linear_iff_lem_804 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (g : L)
    (M : ℤ) : (g = 0 ∨ M ≤ IsPolynomialRingsIffPred48 (v g)) ↔
      v g ≤ ((Multiplicative.ofAdd (toLex ((0 : ℝ), -M)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  by_cases hg : g = 0
  · subst hg
    simp
  · obtain ⟨k, hk, hk'⟩ := matrix_linear_eq_lem_3056 core_arithmetic_eq_lem_15176 g hg
    rw [hk', hk, matrix_linear_iff_lem_152]
    simp only [hg, false_or]
    omega

theorem matrix_linear_iff_lem_44 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) :
    (∀ g : L, g ≠ 0 →
      v g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -IsPolynomialRingsIffPred48 (v g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → IsPolynomialRingsIffPred48 (v (g * h)) = IsPolynomialRingsIffPred48 (v g) + IsPolynomialRingsIffPred48 (v h)) ∧
    (∀ g : L, g ≠ 0 → IsPolynomialRingsIffPred48 (v g⁻¹) = -IsPolynomialRingsIffPred48 (v g)) ∧
    (∀ g : L, g ≠ 0 → (v g ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g < 1 ↔ 0 < IsPolynomialRingsIffPred48 (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g = 1 ↔ IsPolynomialRingsIffPred48 (v g) = 0)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → (v g ≤ v h ↔ IsPolynomialRingsIffPred48 (v h) ≤ IsPolynomialRingsIffPred48 (v g))) ∧
    (∀ (M : ℤ) (g h : L), (g = 0 ∨ M ≤ IsPolynomialRingsIffPred48 (v g)) → (h = 0 ∨ M ≤ IsPolynomialRingsIffPred48 (v h)) →
      g + h = 0 ∨ M ≤ IsPolynomialRingsIffPred48 (v (g + h))) ∧
    ∀ {ι : Type} (S : Finset ι) (g : ι → L) (M : ℤ), (∀ i ∈ S, g i = 0 ∨ M ≤ IsPolynomialRingsIffPred48 (v (g i))) →
      ∑ i ∈ S, g i = 0 ∨ M ≤ IsPolynomialRingsIffPred48 (v (∑ i ∈ S, g i)) := by
  refine ⟨fun g hg => matrix_linear_eq_lem_9088 (v g) ((Valuation.ne_zero_iff v).mpr hg) (core_arithmetic_eq_lem_15176 g), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := matrix_linear_eq_lem_3056 core_arithmetic_eq_lem_15176 g hg
    obtain ⟨l, hl, hl'⟩ := matrix_linear_eq_lem_3056 core_arithmetic_eq_lem_15176 h hh
    rw [hk', hl', map_mul, hk, hl, matrix_linear_eq_lem_9350, matrix_linear_eq_lem_6794]
    ring
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := matrix_linear_eq_lem_3056 core_arithmetic_eq_lem_15176 g hg
    obtain ⟨l, hl, hl'⟩ := matrix_linear_eq_lem_3056 core_arithmetic_eq_lem_15176 g⁻¹ (inv_ne_zero hg)
    have h1 : v (g⁻¹ * g) = 1 := by rw [inv_mul_cancel₀ hg, map_one]
    rw [map_mul, hl, hk, matrix_linear_eq_lem_9350, matrix_linear_eq_lem_510, WithZero.coe_inj,
      Multiplicative.ofAdd.injective.eq_iff, toLex_inj] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    rw [hk', hl']
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := matrix_linear_eq_lem_3056 core_arithmetic_eq_lem_15176 g hg
    rw [hk', hk, matrix_linear_eq_lem_510, matrix_linear_iff_lem_152]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := matrix_linear_eq_lem_3056 core_arithmetic_eq_lem_15176 g hg
    rw [hk', hk, matrix_linear_eq_lem_510, matrix_linear_iff_lem_1216]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := matrix_linear_eq_lem_3056 core_arithmetic_eq_lem_15176 g hg
    rw [hk', hk, matrix_linear_eq_lem_510, WithZero.coe_inj, Multiplicative.ofAdd.injective.eq_iff, toLex_inj]
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := matrix_linear_eq_lem_3056 core_arithmetic_eq_lem_15176 g hg
    obtain ⟨l, hl, hl'⟩ := matrix_linear_eq_lem_3056 core_arithmetic_eq_lem_15176 h hh
    rw [hk', hl', hk, hl, matrix_linear_iff_lem_152]
    omega
  · intro M g h hg hh
    exact (matrix_linear_iff_lem_804 core_arithmetic_eq_lem_15176 _ M).2
      (v.map_add_le ((matrix_linear_iff_lem_804 core_arithmetic_eq_lem_15176 g M).1 hg) ((matrix_linear_iff_lem_804 core_arithmetic_eq_lem_15176 h M).1 hh))
  · intro ι S g M hS
    exact (matrix_linear_iff_lem_804 core_arithmetic_eq_lem_15176 _ M).2
      (v.map_sum_le fun i hi => (matrix_linear_iff_lem_804 core_arithmetic_eq_lem_15176 (g i) M).1 (hS i hi))

theorem nat_deg_eq_of_poly_coeff_lem_2 {L : Type} [Field L] (v : Valuation L Γ) (g : Polynomial L) (z : L)
    (hc : ∀ i, v (g.coeff i) ≤ 1) (hl : v g.leadingCoeff = 1) (hz : 1 < v z) :
    v (g.eval z) = v z ^ g.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : v (g.coeff g.natDegree * z ^ g.natDegree) = v z ^ g.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  rw [← hlead]
  apply Valuation.map_add_eq_of_lt_right
  rw [hlead]
  apply v.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hz)))
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  calc v (g.coeff i) * v z ^ i ≤ v z ^ i := mul_le_of_le_one_left' (hc i)
    _ < v z ^ g.natDegree := pow_lt_pow_right₀ hz hi

theorem matrix_linear_ne_zero_lem_566 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by
  simp [IsPolynomialRingsIffPred48]

theorem matrix_linear_eq_lem_3970 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
    {t : L} (matrix_linear_exists_lem_1318 : t ≠ 0) (j : ℕ) : IsPolynomialRingsIffPred48 (v (t ^ j)) = (j : ℤ) * IsPolynomialRingsIffPred48 (v t) := by
  obtain ⟨-, hA2, -⟩ := matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176
  induction j with
  | zero =>
    have h1 := hA2 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ j ih =>
    rw [pow_succ, hA2 _ _ (pow_ne_zero _ matrix_linear_exists_lem_1318) matrix_linear_exists_lem_1318, ih]
    push_cast
    ring

theorem poly_coeff_le_of_mvpoly_lem_24 {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (D : ℕ) (u : R)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D = (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C ((P.coeff m : R) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm coeff_ne_zero_of_val_lem
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply coeff_ne_zero_of_val_lem
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem poly_eq_of_mvpoly_lem_102 {K E : Type} [Field K] [Field E] [Algebra K E] (x' : K) (y : E)
    (P : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℤ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem matrix_linear_eq_lem_7578 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
    (g : L) (hg : g ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (v (g ^ n)) = n * IsPolynomialRingsIffPred48 (v g) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ((matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176).2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ n ih =>
    rw [pow_succ, (matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176).2.1 _ _ (pow_ne_zero n hg) hg, ih]
    push_cast
    ring

theorem matrix_linear_le_lem_1850 {L : Type} [Field L] {v v' : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
    (hv' : ∀ g, matrixLinearDef_900 (v' g) = 0) (h : ∀ g, v g ≤ 1 → v' g ≤ 1) (g k : L) (hg : g ≠ 0) (hk : k ≠ 0)
    (hle : IsPolynomialRingsIffPred48 (v k) ≤ IsPolynomialRingsIffPred48 (v g)) : IsPolynomialRingsIffPred48 (v' k) ≤ IsPolynomialRingsIffPred48 (v' g) := by
  obtain ⟨-, m1, core_arithmetic_le_lem_4728, l1, -⟩ := matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176
  obtain ⟨-, log_sum_prod_exists_lem, core_arithmetic_le_lem_2850, sqrtNormIntegralDef, -⟩ := matrix_linear_iff_lem_44 hv'
  have hk' : k⁻¹ ≠ 0 := inv_ne_zero hk
  have hgk : g * k⁻¹ ≠ 0 := mul_ne_zero hg hk'
  have h1 : v (g * k⁻¹) ≤ 1 := by
    rw [l1 _ hgk, m1 _ _ hg hk', core_arithmetic_le_lem_4728 _ hk]
    omega
  have h2 := (sqrtNormIntegralDef _ hgk).1 (h _ h1)
  rw [log_sum_prod_exists_lem _ _ hg hk', core_arithmetic_le_lem_2850 _ hk] at h2
  omega

theorem matrix_linear_exists_lem_46 {L : Type} [Field L] {v v' : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
    (hv' : ∀ g, matrixLinearDef_900 (v' g) = 0) (ht : ∃ t, IsPolynomialRingsIffPred48 (v t) = 1) (ht' : ∃ t, IsPolynomialRingsIffPred48 (v' t) = 1) (coeff_ne_zero_of_val_lem : v ≠ v') :
    ∃ g, v g ≤ 1 ∧ 1 < v' g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', ht'⟩ := ht'
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    simp [IsPolynomialRingsIffPred48] at ht
  have h_ne_zero_hyp_1770 : t' ≠ 0 := by
    rintro rfl
    simp [IsPolynomialRingsIffPred48] at ht'
  obtain ⟨e1, -, core_arithmetic_le_lem_4728, l1, -⟩ := matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176
  obtain ⟨e2, -, core_arithmetic_le_lem_2850, sqrtNormIntegralDef, -⟩ := matrix_linear_iff_lem_44 hv'
  have hk : 0 ≤ IsPolynomialRingsIffPred48 (v' t) := (sqrtNormIntegralDef t matrix_linear_exists_lem_1318).1 (hcon t ((l1 t matrix_linear_exists_lem_1318).2 (by omega)))
  have pos : ∀ g : L, g ≠ 0 → ∀ n : ℕ, IsPolynomialRingsIffPred48 (v g) = n → IsPolynomialRingsIffPred48 (v' g) = n * IsPolynomialRingsIffPred48 (v' t) := by
    intro g hg n hn
    have hp := pow_ne_zero n matrix_linear_exists_lem_1318
    have q : IsPolynomialRingsIffPred48 (v (t ^ n)) = n := by rw [matrix_linear_eq_lem_7578 core_arithmetic_eq_lem_15176 t matrix_linear_exists_lem_1318, ht, mul_one]
    have a1 := matrix_linear_le_lem_1850 core_arithmetic_eq_lem_15176 hv' hcon g (t ^ n) hg hp (le_of_eq (q.trans hn.symm))
    have a2 := matrix_linear_le_lem_1850 core_arithmetic_eq_lem_15176 hv' hcon (t ^ n) g hp hg (le_of_eq (hn.trans q.symm))
    rw [matrix_linear_eq_lem_7578 hv' t matrix_linear_exists_lem_1318] at a1 a2
    exact le_antisymm a2 a1
  have key : ∀ g : L, g ≠ 0 → IsPolynomialRingsIffPred48 (v' g) = IsPolynomialRingsIffPred48 (v' t) * IsPolynomialRingsIffPred48 (v g) := by
    intro g hg
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (IsPolynomialRingsIffPred48 (v g))
    · rw [pos g hg n hn, hn]
      ring
    · have hi := pos g⁻¹ (inv_ne_zero hg) n (by rw [core_arithmetic_le_lem_4728 g hg, hn, neg_neg])
      rw [core_arithmetic_le_lem_2850 g hg] at hi
      rw [hn]
      linear_combination (-1 : ℤ) * hi
  have schemes_curves_mem_lem_272 : IsPolynomialRingsIffPred48 (v' t) = 1 := by
    have := key t' h_ne_zero_hyp_1770
    rw [ht'] at this
    exact Int.eq_one_of_mul_eq_one_right hk this.symm
  apply coeff_ne_zero_of_val_lem
  apply Valuation.ext
  intro g
  by_cases hg : g = 0
  · simp [hg]
  · have e : IsPolynomialRingsIffPred48 (v' g) = IsPolynomialRingsIffPred48 (v g) := by rw [key g hg, schemes_curves_mem_lem_272, one_mul]
    rw [e1 g hg, e2 g hg, e]

theorem matrix_linear_eq_lem_9292 {L : Type} [Field L] {u : Valuation L Γ} (hu : ∀ g, matrixLinearDef_900 (u g) = 0)
    {z : L} (hz : z ≠ 0) (m : ℕ) : IsPolynomialRingsIffPred48 (u (z ^ m)) = m * IsPolynomialRingsIffPred48 (u z) := by
  induction m with
  | zero =>
    simpa using ((matrix_linear_iff_lem_44 hu).2.2.2.2.2.1 1 one_ne_zero).1 (map_one u)
  | succ k ih =>
    rw [pow_succ, (matrix_linear_iff_lem_44 hu).2.1 _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast; ring

theorem matrix_linear_eq_lem_11214 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : IsPolynomialRingsIffPred48 (v (g ^ k)) = k * IsPolynomialRingsIffPred48 (v g) := by
  have MatrixLinearNs806 := matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact (MatrixLinearNs806.2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ k ih =>
    rw [pow_succ, MatrixLinearNs806.2.1 _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem matrix_linear_eq_lem_2568 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : IsPolynomialRingsIffPred48 (v (g ^ k)) = k * IsPolynomialRingsIffPred48 (v g) := by
  obtain ⟨-, hmul, -⟩ := matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176
  induction k with
  | zero =>
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ k ih =>
    rw [pow_succ, hmul _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem matrix_linear_eq_lem_5436 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : IsPolynomialRingsIffPred48 (v (g / h)) = IsPolynomialRingsIffPred48 (v g) - IsPolynomialRingsIffPred48 (v h) := by
  obtain ⟨-, hmul, hinv, -⟩ := matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176
  rw [div_eq_mul_inv, hmul _ _ hg (inv_ne_zero hh), hinv _ hh]
  ring

def IsMatrixLinearIffPred22 (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem matrix_linear_iff_lem_422 {a b : ℤ} : IsMatrixLinearIffPred22 a ≤ IsMatrixLinearIffPred22 b ↔ a ≤ b := by
  simp [IsMatrixLinearIffPred22, Prod.Lex.toLex_le_toLex]

theorem matrix_linear_iff_lem_608 {a b : ℤ} : IsMatrixLinearIffPred22 a < IsMatrixLinearIffPred22 b ↔ a < b := by
  simp [IsMatrixLinearIffPred22, Prod.Lex.toLex_lt_toLex]

theorem matrix_linear_eq_lem_10602 (a b : ℤ) : IsMatrixLinearIffPred22 a * IsMatrixLinearIffPred22 b = IsMatrixLinearIffPred22 (a + b) := by
  simp only [IsMatrixLinearIffPred22, ← WithZero.coe_mul, ← ofAdd_add]
  rw [show toLex ((0 : ℝ), a) + toLex ((0 : ℝ), b) = toLex ((0 : ℝ) + 0, a + b) from rfl, add_zero]

theorem matrix_linear_ne_zero_lem_50 : IsMatrixLinearIffPred22 0 = 1 := rfl

theorem matrix_linear_eq_lem_9982 {γ : Γ} (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) : γ = IsMatrixLinearIffPred22 (-IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, not_false_eq_true, dite_eq_right,
    WithZero.unzero_coe] at hl ⊢
  simp only [neg_neg, IsMatrixLinearIffPred22]
  congr 1
  have hu : u = Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd u)).1, (ofLex (Multiplicative.toAdd u)).2)) := rfl
  conv_lhs => rw [hu]
  rw [hl]

theorem matrix_linear_ne_zero_lem_676 {L : Type} [Field L] {v : Valuation L Γ}
    {t : L} (ht : IsPolynomialRingsIffPred48 (v t) = 1) : t ≠ 0 := by
  rintro rfl
  simp [IsPolynomialRingsIffPred48] at ht

theorem sum_mem_lem_1516 {L : Type} [Field L] {v : Valuation L Γ} {z : L} (hz : 1 < v z) {ι : Type}
    (s : Finset ι) (b : ι → L) (k : ι → ℕ) (i0 : ι) (matrix_linear_eq_zero_lem_1390 : i0 ∈ s) (polynomial_rings_eq_lem_496 : v (b i0) = 1)
    (hb : ∀ i ∈ s, i ≠ i0 → k i < k i0 ∧ v (b i) ≤ 1) :
    v (∑ i ∈ s, b i * z ^ k i) = v z ^ k i0 := by
  rw [← Finset.add_sum_erase s _ matrix_linear_eq_zero_lem_1390]
  have hlead : v (b i0 * z ^ k i0) = v z ^ k i0 := by rw [map_mul, polynomial_rings_eq_lem_496, one_mul, map_pow]
  rw [v.map_add_eq_of_lt_left, hlead]
  rw [hlead]
  apply v.map_sum_lt' (pow_pos (zero_lt_one.trans hz) _)
  intro i hi
  obtain ⟨hk, matrix_linear_eq_lem_7622⟩ := hb i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [map_mul, map_pow]
  calc v (b i) * v z ^ k i ≤ 1 * v z ^ k i := by gcongr
    _ = v z ^ k i := one_mul _
    _ < v z ^ k i0 := pow_lt_pow_right₀ hz hk

theorem matrix_linear_le_lem_664 (n : ℕ) (a : Fin 7) : polynomialRingsDef_12 n / sumDef_10 a = 84 / sumDef_10 a * (n ^ 2 + n + 1) := by
  unfold polynomialRingsDef_12
  generalize n ^ 2 + n + 1 = R
  fin_cases a <;> simp [sumDef_10] <;> omega

theorem matrix_linear_le_lem_2472 {R S de F n : ℕ} (hR : R = n ^ 2 + n + 1) (hde : de ≤ n) (h1 : 0 < de)
    (hs : S + 168 * de < 84 * de * F) :
    R * S < (84 * R * F - 2 * (84 * R) - 1 + 2 - de) * de ∧
      84 * R * F - 2 * (84 * R) - 1 + 2 * (84 * R) < 84 * R * F ∧ 3 ≤ F := by
  have hF : 3 ≤ F := by
    by_contra h
    push Not at h
    have : 84 * de * F ≤ 84 * de * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 3 := ⟨F - 3, by omega⟩
  have e0 : 84 * R * (G + 3) = 84 * (R * G) + 252 * R := by ring
  have e1 : 84 * de * (G + 3) = 84 * (de * G) + 252 * de := by ring
  rw [e1] at hs
  rw [e0]
  have hR1 : n ≤ R := by rw [hR]; omega
  have h_lt_hyp_392 : de * de < R + de := by
    have : de * de ≤ n * n := Nat.mul_le_mul hde hde
    rw [hR]
    nlinarith
  refine ⟨?_, by omega, by omega⟩
  have e2 : 84 * (R * G) + 252 * R - 2 * (84 * R) - 1 + 2 - de =
      84 * (R * G) + 84 * R + 1 - de := by
    omega
  rw [e2]
  have h_le_hyp_7622 : de ≤ 84 * (R * G) + 84 * R + 1 := by omega
  zify [h_le_hyp_7622]
  have hS : (S : ℤ) + 1 ≤ 84 * (de * G) + 84 * de := by
    exact_mod_cast (by omega : S + 1 ≤ 84 * (de * G) + 84 * de)
  have h_lt_hyp_1130 : (de : ℤ) * de < R + de := by exact_mod_cast h_lt_hyp_392
  nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℤ) ≤ R)]

theorem matrix_linear_le_lem_1560 {n d m MatrixLinearNs1492 val_lt_lem_206 : ℕ} (hd : d ≤ 6 * n ^ 2) (hm : m ≤ polynomialRingsDef_12 n)
    (hB : MatrixLinearNs1492 + val_lt_lem_206 ≤ 10 ^ 5 * n ^ 6) :
    n * (2 * n ^ 2 * d + MatrixLinearNs1492 + val_lt_lem_206 + ((m + 2 * n ^ 2) * d + n) + n) ≤ polynomialRingsDef_480 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  unfold polynomialRingsDef_480
  unfold polynomialRingsDef_12 at hm
  have h_finrank_le_hyp_74 : m * d ≤ (84 * (n ^ 2 + n + 1)) * (6 * n ^ 2) := Nat.mul_le_mul hm hd
  have abs_exists_lem_270 : n ^ 2 * d ≤ n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ hd
  have p1 : n ≤ n ^ 6 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have p2 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have core_arithmetic_ne_zero_lem_70 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have matrix_linear_le_lem_512 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have core_arithmetic_prop_lem_2620 : 2 * n ^ 2 * d + MatrixLinearNs1492 + val_lt_lem_206 + ((m + 2 * n ^ 2) * d + n) + n ≤ 101600 * n ^ 6 := by
    nlinarith
  calc n * (2 * n ^ 2 * d + MatrixLinearNs1492 + val_lt_lem_206 + ((m + 2 * n ^ 2) * d + n) + n)
      ≤ n * (101600 * n ^ 6) := Nat.mul_le_mul_left _ core_arithmetic_prop_lem_2620
    _ ≤ (9 * n) ^ 7 := by ring_nf; nlinarith [Nat.zero_le (n ^ 7)]

theorem matrix_linear_eq_lem_6950 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [IsPolynomialRingsIffPred48, ← WithZero.coe_mul, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem matrix_linear_iff_lem_1218 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b) :
    a ≤ b ↔ IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff, hl]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem matrix_linear_iff_lem_910 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ IsPolynomialRingsIffPred48 (v h) ≤ IsPolynomialRingsIffPred48 (v g) :=
  matrix_linear_iff_lem_1218 _ _ ((Valuation.ne_zero_iff v).2 hg) ((Valuation.ne_zero_iff v).2 hh)
    ((core_arithmetic_eq_lem_15176 g).trans (core_arithmetic_eq_lem_15176 h).symm)

theorem matrix_linear_eq_zero_lem_318 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) {g h : L}
    {k : ℤ} (hg : g = 0 ∨ k ≤ IsPolynomialRingsIffPred48 (v g)) (hh : h = 0 ∨ k ≤ IsPolynomialRingsIffPred48 (v h)) :
    g + h = 0 ∨ k ≤ IsPolynomialRingsIffPred48 (v (g + h)) := by
  by_cases hg0 : g = 0
  · subst hg0
    simpa using hh
  by_cases infPlaceFinPlaceDiscrDef : h = 0
  · subst infPlaceFinPlaceDiscrDef
    simpa using hg
  by_cases hs : g + h = 0
  · exact Or.inl hs
  right
  have hg' := hg.resolve_left hg0
  have hh' := hh.resolve_left infPlaceFinPlaceDiscrDef
  rcases le_max_iff.1 (v.map_add g h) with hm | hm
  · exact hg'.trans ((matrix_linear_iff_lem_910 core_arithmetic_eq_lem_15176 hs hg0).1 hm)
  · exact hh'.trans ((matrix_linear_iff_lem_910 core_arithmetic_eq_lem_15176 hs infPlaceFinPlaceDiscrDef).1 hm)

theorem matrix_linear_le_lem_1040 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
    (h1 : IsPolynomialRingsIffPred48 (v 1) = 0) {F e e' w τ : L} {k : ℕ} (hF : v F < 1) (hw : v w ≤ 1)
    (he : e = e' + F ^ k * w) (ha : e = τ ∨ (k : ℤ) ≤ IsPolynomialRingsIffPred48 (v (e - τ))) :
    e' = τ ∨ (k : ℤ) ≤ IsPolynomialRingsIffPred48 (v (e' - τ)) := by
  have hk : F ^ k * w = 0 ∨ (k : ℤ) ≤ IsPolynomialRingsIffPred48 (v (F ^ k * w)) := by
    by_cases h0 : F ^ k * w = 0
    · exact Or.inl h0
    right
    have h_irred_hyp_62 : F ^ k ≠ 0 := left_ne_zero_of_mul h0
    have hw0 : w ≠ 0 := right_ne_zero_of_mul h0
    rw [map_mul,
      matrix_linear_eq_lem_6950 _ _ ((Valuation.ne_zero_iff v).2 h_irred_hyp_62) ((Valuation.ne_zero_iff v).2 hw0)]
    have hw' : 0 ≤ IsPolynomialRingsIffPred48 (v w) := by
      have := (matrix_linear_iff_lem_910 core_arithmetic_eq_lem_15176 hw0 one_ne_zero).1 (hw.trans_eq (map_one v).symm)
      rwa [h1] at this
    have deriv_coeff_nat_deg_le_lem_6 : ∀ j : ℕ, F ^ j ≠ 0 → (j : ℤ) ≤ IsPolynomialRingsIffPred48 (v (F ^ j)) := by
      intro j
      induction j with
      | zero => intro _; rw [pow_zero, h1]; simp
      | succ j ih =>
        intro hj
        have hF0 : F ≠ 0 := fun h => hj (by simp [h])
        have hj' : F ^ j ≠ 0 := pow_ne_zero _ hF0
        rw [pow_succ, map_mul,
          matrix_linear_eq_lem_6950 _ _ ((Valuation.ne_zero_iff v).2 hj') ((Valuation.ne_zero_iff v).2 hF0)]
        have val_fld_1424 : 1 ≤ IsPolynomialRingsIffPred48 (v F) := by
          by_contra hc
          have : v 1 ≤ v F := (matrix_linear_iff_lem_910 core_arithmetic_eq_lem_15176 one_ne_zero hF0).2 (by rw [h1]; omega)
          rw [map_one] at this
          exact absurd hF (not_lt.2 this)
        push_cast
        linarith [ih hj']
    linarith [deriv_coeff_nat_deg_le_lem_6 k h_irred_hyp_62]
  have hsub : e' - τ = (e - τ) + -(F ^ k * w) := by rw [he]; ring
  have hg : e - τ = 0 ∨ (k : ℤ) ≤ IsPolynomialRingsIffPred48 (v (e - τ)) := by
    rcases ha with h | h
    · left; rw [h, sub_self]
    · right; exact h
  have hh : -(F ^ k * w) = 0 ∨ (k : ℤ) ≤ IsPolynomialRingsIffPred48 (v (-(F ^ k * w))) := by
    rcases hk with h | h
    · left; rw [h, neg_zero]
    · right; rwa [Valuation.map_neg]
  rcases matrix_linear_eq_zero_lem_318 core_arithmetic_eq_lem_15176 hg hh with h | h
  · left
    rw [← hsub] at h
    exact sub_eq_zero.1 h
  · right
    rwa [← hsub] at h

theorem abs_le_lem_348 {n d : ℕ} (hd : d ≤ 6 * n ^ 2) : (2 + 2 * n ^ 2) * d + n ≤ 30 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (2 + 2 * n ^ 2) * d + n ≤ (2 + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 30 * n ^ 4 := by nlinarith

theorem matrix_linear_le_lem_830 {n d : ℕ} (hd : d ≤ 6 * n ^ 2) :
    (polynomialRingsDef_12 n + 2 * n ^ 2) * d + n ≤ 1600 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h3 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (polynomialRingsDef_12 n + 2 * n ^ 2) * d + n ≤ (polynomialRingsDef_12 n + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 1600 * n ^ 4 := by unfold polynomialRingsDef_12; nlinarith

theorem abs_le_lem_866 {n C : ℕ} (hC : C ≤ 1600) : n * (C * n ^ 4 + n) ≤ polynomialRingsDef_480 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h5 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : C * n ^ 5 ≤ 1600 * n ^ 5 := Nat.mul_le_mul_right _ hC
  unfold polynomialRingsDef_480
  rw [mul_pow]
  nlinarith

theorem matrix_linear_eq_lem_6650 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem matrix_linear_eq_lem_1626 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [matrixLinearDef_900]

theorem matrix_linear_iff_lem_742 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h_le_hyp_8336 : matrixLinearDef_900 γ = 0) (prop_fld_1244 : matrixLinearDef_900 δ = 0) :
    γ ≤ δ ↔ IsPolynomialRingsIffPred48 δ ≤ IsPolynomialRingsIffPred48 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [matrix_linear_eq_lem_1626] at h_le_hyp_8336 prop_fld_1244
  rw [matrix_linear_eq_lem_6650, matrix_linear_eq_lem_6650, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, h_le_hyp_8336, prop_fld_1244]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem matrix_linear_eq_lem_2676 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, matrix_linear_eq_lem_6650, matrix_linear_eq_lem_6650, matrix_linear_eq_lem_6650, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem matrix_linear_eq_zero_lem_1266 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, matrix_linear_eq_lem_6650, toAdd_one, ofLex_zero]
  rfl

def IsMatrixLinearEqZeroPred16 {L : Type} [Field L] (v : Valuation L Γ) (N : ℤ) (g : L) : Prop :=
  g = 0 ∨ N ≤ IsPolynomialRingsIffPred48 (v g)

theorem matrix_linear_prop_lem_2302 {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g : L} (h : M ≤ N)
    (hg : IsMatrixLinearEqZeroPred16 v N g) : IsMatrixLinearEqZeroPred16 v M g :=
  hg.imp id fun h' => le_trans h h'

theorem matrix_linear_le_lem_1176 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) (hle : v g ≤ v h) : IsPolynomialRingsIffPred48 (v h) ≤ IsPolynomialRingsIffPred48 (v g) :=
  (matrix_linear_iff_lem_742 ((v.ne_zero_iff).2 hg) ((v.ne_zero_iff).2 hh) (core_arithmetic_eq_lem_15176 g) (core_arithmetic_eq_lem_15176 h)).1 hle

theorem matrix_linear_prop_lem_2172 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) {N : ℤ}
    {g h : L} (hg : IsMatrixLinearEqZeroPred16 v N g) (hh : IsMatrixLinearEqZeroPred16 v N h) : IsMatrixLinearEqZeroPred16 v N (g + h) := by
  by_cases hs : g + h = 0
  · exact Or.inl hs
  by_cases hg0 : g = 0
  · rw [hg0, zero_add]; exact hh
  by_cases infPlaceFinPlaceDiscrDef : h = 0
  · rw [infPlaceFinPlaceDiscrDef, add_zero]; exact hg
  have hg' : N ≤ IsPolynomialRingsIffPred48 (v g) := hg.resolve_left hg0
  have hh' : N ≤ IsPolynomialRingsIffPred48 (v h) := hh.resolve_left infPlaceFinPlaceDiscrDef
  have hm := v.map_add g h
  rcases le_total (v g) (v h) with hle | hle
  · rw [max_eq_right hle] at hm
    exact Or.inr (le_trans hh' (matrix_linear_le_lem_1176 core_arithmetic_eq_lem_15176 hs infPlaceFinPlaceDiscrDef hm))
  · rw [max_eq_left hle] at hm
    exact Or.inr (le_trans hg' (matrix_linear_le_lem_1176 core_arithmetic_eq_lem_15176 hs hg0 hm))

theorem matrix_linear_prop_lem_1474 {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : IsMatrixLinearEqZeroPred16 v N g) : IsMatrixLinearEqZeroPred16 v N (-g) := by
  rcases hg with hg | hg
  · exact Or.inl (by rw [hg, neg_zero])
  · exact Or.inr (by rw [Valuation.map_neg]; exact hg)

theorem matrix_linear_prop_lem_2356 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) {N : ℤ}
    {g h : L} (hg : IsMatrixLinearEqZeroPred16 v N g) (hh : IsMatrixLinearEqZeroPred16 v N h) : IsMatrixLinearEqZeroPred16 v N (g - h) := by
  rw [sub_eq_add_neg]; exact matrix_linear_prop_lem_2172 core_arithmetic_eq_lem_15176 hg (matrix_linear_prop_lem_1474 hh)

theorem sum_mem_lem_584 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) {N : ℤ}
    {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, IsMatrixLinearEqZeroPred16 v N (g i)) :
    IsMatrixLinearEqZeroPred16 v N (∑ i ∈ s, g i) :=
  Finset.sum_induction g (IsMatrixLinearEqZeroPred16 v N) (fun _ _ => matrix_linear_prop_lem_2172 core_arithmetic_eq_lem_15176) (Or.inl rfl) hg

theorem matrix_linear_prop_lem_1240 {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g h : L}
    (hg : IsMatrixLinearEqZeroPred16 v M g) (hh : IsMatrixLinearEqZeroPred16 v N h) : IsMatrixLinearEqZeroPred16 v (M + N) (g * h) := by
  by_cases hg0 : g = 0
  · exact Or.inl (by rw [hg0, zero_mul])
  by_cases infPlaceFinPlaceDiscrDef : h = 0
  · exact Or.inl (by rw [infPlaceFinPlaceDiscrDef, mul_zero])
  refine Or.inr ?_
  rw [v.map_mul, matrix_linear_eq_lem_2676 ((v.ne_zero_iff).2 hg0) ((v.ne_zero_iff).2 infPlaceFinPlaceDiscrDef)]
  exact add_le_add (hg.resolve_left hg0) (hh.resolve_left infPlaceFinPlaceDiscrDef)

theorem matrix_linear_prop_lem_826 {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : IsMatrixLinearEqZeroPred16 v N g) (k : ℕ) : IsMatrixLinearEqZeroPred16 v (k * N) (g ^ k) := by
  induction k with
  | zero => exact Or.inr (by rw [pow_zero, v.map_one, matrix_linear_eq_zero_lem_1266]; simp)
  | succ k ih =>
    rw [pow_succ]
    have := matrix_linear_prop_lem_1240 ih hg
    rwa [show (k : ℤ) * N + N = ((k + 1 : ℕ) : ℤ) * N by push_cast; ring] at this

theorem matrix_linear_prop_lem_1266 {L : Type} [Field L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) {g : L}
    (hg : v g ≤ 1) : IsMatrixLinearEqZeroPred16 v 0 g := by
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  refine Or.inr ?_
  have := matrix_linear_le_lem_1176 core_arithmetic_eq_lem_15176 hg0 one_ne_zero (by rwa [v.map_one])
  rwa [v.map_one, matrix_linear_eq_zero_lem_1266] at this

theorem matrix_linear_ne_zero_lem_614 {L : Type} [Field L] {v : Valuation L Γ} {g : L} (h : IsPolynomialRingsIffPred48 (v g) ≠ 0) :
    g ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact h (by simp [IsPolynomialRingsIffPred48])

theorem matrix_linear_ne_zero_lem_82 {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {u w F : L} {m : ℕ}
    (hu : IsMatrixLinearEqZeroPred16 v N u) (hm : (m : ℤ) * IsPolynomialRingsIffPred48 (v F) ≤ N) :
    u = 0 ∨ (w ≠ 0 ∧ IsPolynomialRingsIffPred48 (v w) ≤ IsPolynomialRingsIffPred48 (v u)) ∨ (m : ℤ) * IsPolynomialRingsIffPred48 (v F) ≤ IsPolynomialRingsIffPred48 (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inr (hm.trans h))

theorem matrix_linear_ne_zero_lem_844 {L : Type} [Field L] {v : Valuation L Γ} {u w F : L} {m : ℕ}
    (hu : IsMatrixLinearEqZeroPred16 v (IsPolynomialRingsIffPred48 (v w)) u) (hw : w ≠ 0) :
    u = 0 ∨ (w ≠ 0 ∧ IsPolynomialRingsIffPred48 (v w) ≤ IsPolynomialRingsIffPred48 (v u)) ∨ (m : ℤ) * IsPolynomialRingsIffPred48 (v F) ≤ IsPolynomialRingsIffPred48 (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inl ⟨hw, h⟩)

theorem matrix_linear_eq_lem_6070 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem abs_eq_lem_556 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : IsPolynomialRingsIffPred48 (γ ^ k) = k * IsPolynomialRingsIffPred48 γ := by
  induction k with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one,
      ofLex_zero, Prod.snd_zero]
    simp
  | succ k ih =>
    rw [pow_succ, matrix_linear_eq_lem_6070 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem poly_coeff_le_of_mvpoly_lem_28 {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (u : R) (D : ℕ)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).coeff D =
      (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support, Polynomial.C ((P.coeff m : R) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      eq_intCast, Polynomial.C_mul, Polynomial.C_pow, map_intCast]
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' coeff_ne_zero_of_val_lem
      split_ifs with hD
      · exfalso
        apply coeff_ne_zero_of_val_lem
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem tot_deg_le_of_mvpoly_poly_lem_292 {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem matrix_linear_le_lem_890 {n D CoreArithmeticNs2824 : ℕ} (hD : D + 2 * polynomialRingsDef_12 n < polynomialRingsDef_12 n * CoreArithmeticNs2824) (hf : CoreArithmeticNs2824 ≤ 6 * n ^ 2) :
    1 ≤ n ∧ D ≤ 1512 * n ^ 4 ∧ D ≤ polynomialRingsDef_480 n ∧ 2 * n * (D + n) ≤ polynomialRingsDef_480 n ∧ n * (D + n) ≤ polynomialRingsDef_480 n ∧
      polynomialRingsDef_12 n ≤ 252 * n ^ 2 := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hf
      simp [hf] at hD
    · exact h
  have h3 : polynomialRingsDef_12 n ≤ 252 * n ^ 2 := by
    unfold polynomialRingsDef_12
    nlinarith
  have hA : D ≤ 1512 * n ^ 4 := by
    have : polynomialRingsDef_12 n * CoreArithmeticNs2824 ≤ 252 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul h3 hf
    nlinarith
  have h_le_hyp_3688 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_hyp_31818 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h_norm_lt_hyp_10 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_le_hyp_7018 : polynomialRingsDef_480 n = 4782969 * n ^ 7 := by unfold polynomialRingsDef_480; ring
  have hU : 2 * n * (D + n) ≤ 3026 * n ^ 5 := by
    have : D + n ≤ 1513 * n ^ 4 := by omega
    calc 2 * n * (D + n) ≤ 2 * n * (1513 * n ^ 4) := Nat.mul_le_mul_left _ this
      _ = 3026 * n ^ 5 := by ring
  refine ⟨hn, hA, ?_, ?_, ?_, h3⟩
  · rw [h_le_hyp_7018]; omega
  · rw [h_le_hyp_7018]; omega
  · rw [h_le_hyp_7018]
    have : n * (D + n) ≤ 2 * n * (D + n) := by nlinarith
    omega

theorem matrix_linear_dvd_of_poly_irred_lem {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    {q : Polynomial (Polynomial ℂ)} (hq : Irreducible q)
    (polynomial_rings_eq_lem_1442 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q = 0)
    {p : Polynomial (Polynomial ℂ)} (hp : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y p = 0) :
    q ∣ p := by
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) x).toRingHom :=
    transcendental_iff_injective.mp hx
  have IsPolyCoeffNatDegLePred6 : q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.natDegree_eq_zero] at h
    obtain ⟨r, rfl⟩ := h
    rw [Polynomial.eval₂_C] at polynomial_rings_eq_lem_1442
    have hr : r = 0 := hinj (by rw [polynomial_rings_eq_lem_1442, map_zero])
    exact hq.ne_zero (by rw [hr, Polynomial.C_0])
  have hprim : q.IsPrimitive := hq.isPrimitive IsPolyCoeffNatDegLePred6
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Polynomial ℂ))]
  have h_step_hyp_29984 : Irreducible (q.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hq
  by_contra hnd
  obtain ⟨A, B, hAB⟩ := (Irreducible.coprime_iff_not_dvd h_step_hyp_29984).mpr hnd
  have hg : ((IsFractionRing.lift hinj : FractionRing (Polynomial ℂ) →+* L).comp
      (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) = (Polynomial.aeval x).toRingHom :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hinj r
  have h1 := congrArg (Polynomial.eval₂ (IsFractionRing.lift hinj) y) hAB
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_map,
    Polynomial.eval₂_map, hg, polynomial_rings_eq_lem_1442, hp, Polynomial.eval₂_one] at h1
  simp at h1

theorem mvpoly_poly_eq_lem_2502 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : MvPolynomial (Fin 2) ℂ) :
    aeval ![x, y] Q = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y
      ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    fin_cases i
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_1]

theorem matrix_linear_prop_of_mvpoly_poly_lem_68 {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hirr : Irreducible Φ) (hx : Transcendental ℂ x) (hΦ : aeval ![x, y] Φ = 0) : IsMvpolyPolyMvpolyEqZeroPred4 Φ x y := by
  intro P hPz
  have h_irred_hyp_82 : Irreducible ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Φ) :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).symm).mpr hirr
  rw [mvpoly_poly_eq_lem_2502] at hΦ hPz
  have h := map_dvd (Polynomial.Bivariate.equivMvPolynomial ℂ) (matrix_linear_dvd_of_poly_irred_lem hx h_irred_hyp_82 hΦ hPz)
  simpa using h

theorem poly_eq_lem_214 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x y : L) :
    aeval ![x, y] (up f ℂ) = Polynomial.aeval x f := by
  have := Polynomial.aeval_algHom_apply ((MvPolynomial.aeval ![x, y]).restrictScalars ℤ)
    (X 0 : MvPolynomial (Fin 2) ℂ) f
  simpa [up] using this.symm

theorem mvpoly_poly_eq_lem_2470 {L : Type} [Field L] [Algebra ℂ L] (r : Polynomial ℂ) (x y : L) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r) = Polynomial.aeval x r := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y])
    (X 0 : MvPolynomial (Fin 2) ℂ) r
  simpa using this.symm

theorem mvpoly_poly_eq_lem_1216 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    aeval ![x, y] (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0 : MvPolynomial (Fin 2) ℂ) (X 1) i) = matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

theorem mvpoly_poly_nat_deg_le_lem_12 (r : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r).totalDegree ≤ r.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem matrix_linear_le_of_mvpoly_poly_lem_16 {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible Φ)
    (hd : Φ.totalDegree ≤ n) : 1 ≤ n := by
  by_contra h0
  have h_deriv_hyp_28 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp h_deriv_hyp_28] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hirr
    exact hirr.ne_zero rfl
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem poly_exists_of_mvpoly_lem_2 {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} {f : Polynomial ℤ} {L : Type} [Field L]
    [Algebra ℂ L] {x y e : L} (IsConvexMeasureExistsPred82 : IsMvpolyPolyMvpolyEqZeroPred4 Φ x y) (he : IsPolyNatDegSumExistsPred n f x y e) :
    ∃ P, absDef_86 n f Φ (fun _ => True) P ∧
      aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e := by
  obtain ⟨⟨P, h_eq_hyp_4996, hP⟩, r, hrd, core_arithmetic_eq_of_has_deriv_lem_2⟩ := he
  refine ⟨P, ⟨⟨h_eq_hyp_4996, fun _ => trivial⟩, r,
    fun j => ⟨(mvpoly_poly_nat_deg_le_lem_12 _).trans (hrd j), fun _ => trivial⟩, IsConvexMeasureExistsPred82 _ ?_⟩, hP⟩
  simp only [map_add, map_sum, map_mul, map_pow, hP, poly_eq_lem_214, mvpoly_poly_eq_lem_2470]
  generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
  have key : ∀ j : Fin n, Polynomial.aeval x (r j) * (φ * e) ^ (j : ℕ) * φ ^ (n - j) =
      φ ^ n * (Polynomial.aeval x (r j) * e ^ (j : ℕ)) := by
    intro j
    rw [← pow_mul_pow_sub φ j.2.le]
    ring
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, mul_pow, ← mul_add, core_arithmetic_eq_of_has_deriv_lem_2, mul_zero]

theorem matrix_linear_eq_of_mvpoly_poly_lem_22 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CoreArithmeticNs230 n c f Φ L x y) :
    IsMvpolyPolyMvpolyEqZeroPred4 Φ x y ∧ (IsPolyPropPred12 n c f x y → CoreArithmeticNs156 n c f Φ fun _ => True) := by
  have IsConvexMeasureExistsPred82 : IsMvpolyPolyMvpolyEqZeroPred4 Φ x y := matrix_linear_prop_of_mvpoly_poly_lem_68 hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1 hP.field.2.1 hP.field.2.2.2.1
  refine ⟨IsConvexMeasureExistsPred82, fun h => ?_⟩
  obtain ⟨ϖ, ε, hϖ, hε, ⟨γ, η, E, hγ, hη, hE, deriv_coeff_nat_deg_le_lem_6, hsum, hrel⟩,
    ⟨A, U, r, E', h_exp_le_hyp_114, hA, hU, hAN, hr, hrd, h_mem_hyp_3324, h_eq_hyp_1980⟩⟩ := h
  have hn := matrix_linear_le_of_mvpoly_poly_lem_16 hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1 hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.2
  obtain ⟨π, h_step_hyp_21306, hπ⟩ := poly_exists_of_mvpoly_lem_2 IsConvexMeasureExistsPred82 hϖ
  obtain ⟨g, h_mem_hyp_906, hg⟩ := poly_exists_of_mvpoly_lem_2 IsConvexMeasureExistsPred82 hγ
  obtain ⟨hh, h_log_height_hyp_20, h_step_hyp_33808⟩ := poly_exists_of_mvpoly_lem_2 IsConvexMeasureExistsPred82 hη
  choose h_step_hyp_29514 h_step_hyp_17042 h_step_hyp_20612 using fun i a => poly_exists_of_mvpoly_lem_2 IsConvexMeasureExistsPred82 (hε i a)
  choose CombinatoricsGraphGenNs h_step_hyp_24954 h_mem_hyp_2742 using fun i a j => poly_exists_of_mvpoly_lem_2 IsConvexMeasureExistsPred82 (hE i a j)
  choose ConvexMeasureNs918 h_step_hyp_12592 hNB using fun i a j => poly_exists_of_mvpoly_lem_2 IsConvexMeasureExistsPred82 (h_exp_le_hyp_114 i a j)
  refine ⟨π, g, hh, A, U, r, fun i a => ![h_step_hyp_29514 i a, CombinatoricsGraphGenNs i a 0, CombinatoricsGraphGenNs i a 1, CombinatoricsGraphGenNs i a 2, CombinatoricsGraphGenNs i a 3, ConvexMeasureNs918 i a 0,
    ConvexMeasureNs918 i a 1], ?_⟩
  dsimp only
  refine ⟨?_, ?_, ⟨hA, fun _ => trivial⟩, ⟨hU, fun _ => trivial⟩, hAN, hr,
    ⟨(mvpoly_poly_nat_deg_le_lem_12 r).trans hrd, fun _ => trivial⟩, IsConvexMeasureExistsPred82 _ ?_, IsConvexMeasureExistsPred82 _ ?_, IsConvexMeasureExistsPred82 _ ?_,
    fun i a => ⟨fun ha => ⟨IsConvexMeasureExistsPred82 _ ?_, IsConvexMeasureExistsPred82 _ ?_⟩, IsConvexMeasureExistsPred82 _ ?_⟩⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  · intro i a j
    fin_cases j <;> simp [h_step_hyp_17042, h_step_hyp_24954, h_step_hyp_12592]
  · simp only [map_sub, map_mul, mvpoly_poly_eq_lem_2470, h_mem_hyp_3324, sub_self]
  · simp only [map_sub, map_mul, map_pow, poly_eq_lem_214, hπ, hg]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    have hφ : φ ^ n = φ * φ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    linear_combination φ ^ n * deriv_coeff_nat_deg_le_lem_6 + Polynomial.aeval x f * γ * hφ
  · simp only [map_sub, map_mul, map_pow, map_sum, poly_eq_lem_214, h_step_hyp_33808, Matrix.cons_val_zero, h_step_hyp_20612]
    simp only [← Finset.mul_sum]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ * hsum
  · simp [poly_eq_lem_214, mvpoly_poly_eq_lem_1216, hπ, h_step_hyp_20612, h_mem_hyp_2742]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ 2 * (hrel i a ha).1
  · simp [poly_eq_lem_214, mvpoly_poly_eq_lem_1216, hπ, h_step_hyp_20612, h_mem_hyp_2742]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ ((a : ℕ) + 1) * (hrel i a ha).2
  · simp [poly_eq_lem_214, hπ, h_step_hyp_20612, hNB]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ (polynomialRingsDef_12 n / sumDef_10 a + 1) * h_eq_hyp_1980 i a

def mvpolyPolyMvpolyDef_454 (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Φ

theorem mvpoly_poly_eq_lem_1522 {F : Type} [Field F] [Algebra ℂ F] (Φ : MvPolynomial (Fin 2) ℂ) (x y : F) :
    Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (mvpolyPolyMvpolyDef_454 Φ) =
      MvPolynomial.aeval ![x, y] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    rw [mvpolyPolyMvpolyDef_454, MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp_all [mvpolyPolyMvpolyDef_454]
  | mul_X p i hp =>
    simp only [mvpolyPolyMvpolyDef_454, map_mul] at hp ⊢
    rw [Polynomial.eval₂_mul, hp]
    fin_cases i <;> simp

theorem poly_deriv_eq_of_mvpoly_lem_64 (Φ : MvPolynomial (Fin 2) ℂ) :
    mvpolyPolyMvpolyDef_454 (pderiv 1 Φ) = Polynomial.derivative (mvpolyPolyMvpolyDef_454 Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyMvpolyDef_454, Polynomial.algebraMap_apply]
  | add p q hp hq => simp_all [mvpolyPolyMvpolyDef_454]
  | mul_X p i hp =>
    simp only [mvpolyPolyMvpolyDef_454, map_mul, Derivation.leibniz, map_add, smul_eq_mul] at hp ⊢
    rw [Polynomial.derivative_mul, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem poly_supp_mem_of_mvpoly_lem_20 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    (mvpolyPolyMvpolyDef_454 Φ).coeff j = ∑ m ∈ Φ.support,
      if m 1 = j then Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m 0) else 0 := by
  conv_lhs => rw [mvpolyPolyMvpolyDef_454, MvPolynomial.as_sum Φ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · simp [Polynomial.smul_eq_C_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem tot_deg_le_of_mvpoly_poly_lem_44 {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem coeff_nat_deg_le_of_mvpoly_poly_lem_8 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    ((mvpolyPolyMvpolyDef_454 Φ).coeff j).natDegree ≤ Φ.totalDegree - j := by
  rw [poly_supp_mem_of_mvpoly_lem_20]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  split_ifs with h
  · have := tot_deg_le_of_mvpoly_poly_lem_44 hm
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp

theorem coeff_eq_zero_of_mvpoly_poly_lem_16 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) (hj : Φ.totalDegree < j) :
    (mvpolyPolyMvpolyDef_454 Φ).coeff j = 0 := by
  rw [poly_supp_mem_of_mvpoly_lem_20]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := tot_deg_le_of_mvpoly_poly_lem_44 hm
  rw [ite_eq_right (by omega)]

theorem poly_coeff_eq_of_mvpoly_lem_48 (Φ : MvPolynomial (Fin 2) ℂ) :
    (mvpolyPolyMvpolyDef_454 Φ).coeff Φ.totalDegree =
      Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [poly_supp_mem_of_mvpoly_lem_20]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := tot_deg_le_of_mvpoly_poly_lem_44 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm coeff_ne_zero_of_val_lem
      rw [ite_eq_right fun h => coeff_ne_zero_of_val_lem (key m hm h)]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]; simp
    · intro m hm
      rw [ite_eq_right fun h => hs (key m hm h ▸ hm)]

theorem poly_coeff_eq_of_mvpoly_lem_28 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).coeff Φ.totalDegree =
      Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := tot_deg_le_of_mvpoly_poly_lem_44 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  have term : ∀ m : Fin 2 →₀ ℕ, (MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m))).coeff Φ.totalDegree =
      if m 1 = Φ.totalDegree then Φ.coeff m else 0 := by
    intro m
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [term]
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm coeff_ne_zero_of_val_lem
      rw [ite_eq_right fun h => coeff_ne_zero_of_val_lem (key m (Finset.mem_filter.mp hm).1 h)]
    · intro h; exfalso; apply h
      refine Finset.mem_filter.mpr ⟨hs, ?_⟩
      simp [Finsupp.degree_single]
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).1
      rw [ite_eq_right fun h => hs (key m hm' h ▸ hm')]

theorem tot_deg_lt_of_mvpoly_poly_lem_4 {Φ : MvPolynomial (Fin 2) ℂ} (h : Irreducible Φ) :
    0 < Φ.totalDegree := by
  by_contra h0
  have h_deriv_hyp_28 : Φ.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h_deriv_hyp_28
  rw [h_deriv_hyp_28] at h
  by_cases ha : Φ.coeff 0 = 0
  · rw [ha, map_zero] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C)

theorem coeff_tot_deg_ne_zero_of_mvpoly_poly_lem {Φ : MvPolynomial (Fin 2) ℂ}
    (hinf : (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).natDegree = Φ.totalDegree)
    (hd : 0 < Φ.totalDegree) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  have h0 : aeval ![(1 : Polynomial ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have := Polynomial.leadingCoeff_ne_zero.mpr h0
  rwa [Polynomial.leadingCoeff, hinf, poly_coeff_eq_of_mvpoly_lem_28] at this

theorem nat_deg_tot_deg_eq_of_mvpoly_poly_lem_4 {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (mvpolyPolyMvpolyDef_454 Φ).natDegree = Φ.totalDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact coeff_eq_zero_of_mvpoly_poly_lem_16 Φ j (by exact_mod_cast hj)
  · rw [poly_coeff_eq_of_mvpoly_lem_48]; exact Polynomial.C_ne_zero.mpr hc

theorem poly_coeff_eq_of_mvpoly_lem_34 {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (mvpolyPolyMvpolyDef_454 Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [Polynomial.leadingCoeff, nat_deg_tot_deg_eq_of_mvpoly_poly_lem_4 hc, poly_coeff_eq_of_mvpoly_lem_48]

theorem poly_coeff_prop_of_mvpoly_lem {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) *
      mvpolyPolyMvpolyDef_454 Φ).Monic := by
  refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [poly_coeff_eq_of_mvpoly_lem_34 hc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

theorem det_nat_deg_le_of_poly_matrix_lem_8 {k D : ℕ} (M : Matrix (Fin k) (Fin k) (Polynomial ℂ))
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ k * D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => h _ _
    _ = k * D := by simp

theorem poly_deriv_le_of_mvpoly_lem_2 (Φ : MvPolynomial (Fin 2) ℂ) :
    ((mvpolyPolyMvpolyDef_454 Φ).resultant (Polynomial.derivative (mvpolyPolyMvpolyDef_454 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1)).natDegree ≤ (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree := by
  refine det_nat_deg_le_of_poly_matrix_lem_8 _ fun i j => ?_
  have hG : ∀ m, ((mvpolyPolyMvpolyDef_454 Φ).coeff m).natDegree ≤ Φ.totalDegree :=
    fun m => (coeff_nat_deg_le_of_mvpoly_poly_lem_8 Φ m).trans (Nat.sub_le _ _)
  have hG' : ∀ m, ((Polynomial.derivative (mvpolyPolyMvpolyDef_454 Φ)).coeff m).natDegree ≤ Φ.totalDegree := by
    intro m
    rw [Polynomial.coeff_derivative]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : ((m : Polynomial ℂ) + 1).natDegree = 0 := by
      rw [show ((m : Polynomial ℂ) + 1) = ((m + 1 : ℕ) : Polynomial ℂ) by push_cast; ring]
      exact Polynomial.natDegree_natCast _
    rw [this, add_zero]; exact hG _
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG' _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hG _
    · simp

theorem poly_eq_zero_of_mvpoly_lem_8 {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ}
    (hC : CoreArithmeticNs150 c f Φ) (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (θ : ℂ)
    (h : Polynomial.aeval θ ((mvpolyPolyMvpolyDef_454 Φ).resultant (Polynomial.derivative (mvpolyPolyMvpolyDef_454 Φ))
      Φ.totalDegree (Φ.totalDegree - 1)) = 0) : Polynomial.aeval θ f = 0 := by
  set ev : Polynomial ℂ →+* ℂ := (Polynomial.aeval θ).toRingHom with matrix_linear_eq_of_mvpoly_poly_lem_12
  set G := mvpolyPolyMvpolyDef_454 Φ with hG
  have hlc : ev G.leadingCoeff ≠ 0 := by
    rw [poly_coeff_eq_of_mvpoly_lem_34 hc, matrix_linear_eq_of_mvpoly_poly_lem_12]
    simpa using hc
  have IsPolyCoeffNatDegLePred6 : (G.map ev).natDegree = Φ.totalDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc, nat_deg_tot_deg_eq_of_mvpoly_poly_lem_4 hc]
  have h0 : (G.map ev).resultant (Polynomial.derivative (G.map ev)) Φ.totalDegree
      (Φ.totalDegree - 1) = 0 := by
    rw [Polynomial.derivative_map, Polynomial.resultant_map_map]; exact h
  rw [← IsPolyCoeffNatDegLePred6, Polynomial.resultant_eq_prod_eval _ _ _ ?_ (IsAlgClosed.splits _)] at h0
  swap
  · exact (Polynomial.natDegree_derivative_le _).trans (by rw [IsPolyCoeffNatDegLePred6])
  have h_ne_zero_hyp_1846 : (G.map ev).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc]; exact hlc
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (pow_eq_zero_iff'.mp h1).1 h_ne_zero_hyp_1846
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
  have coeff_ne_zero_of_val_lem : G.map ev ≠ 0 := fun h => h_ne_zero_hyp_1846 (by rw [h, Polynomial.leadingCoeff_zero])
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := (Polynomial.mem_roots coeff_ne_zero_of_val_lem).mp hr
  have e1 : MvPolynomial.aeval ![θ, r] Φ = 0 := by
    have := mvpoly_poly_eq_lem_1522 Φ θ r
    rw [← Polynomial.eval_map] at this
    convert this.symm.trans witt_subspace_prop_of_mvpoly_poly_lem_138 using 2
  have e2 : MvPolynomial.aeval ![θ, r] (pderiv 1 Φ) = 0 := by
    have := mvpoly_poly_eq_lem_1522 (pderiv 1 Φ) θ r
    rw [poly_deriv_eq_of_mvpoly_lem_64, ← Polynomial.eval_map, ← Polynomial.derivative_map] at this
    convert this.symm.trans hr0 using 2
  have h_step_hyp_50370 : MvPolynomial.eval ![θ, r] Φ = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e1
  have h_finrank_eq_hyp_16 : MvPolynomial.eval ![θ, r] (pderiv 1 Φ) = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e2
  exact hC θ r h_step_hyp_50370 (Or.inl h_finrank_eq_hyp_16)

theorem poly_deriv_ne_zero_of_mvpoly_lem_14 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} (hC : CoreArithmeticNs150 c f Φ) (core_arithmetic_eq_zero_lem_46 : f.map (Int.castRingHom ℂ) ≠ 0)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0)
    (hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2) :
    (mvpolyPolyMvpolyDef_454 Φ).resultant (Polynomial.derivative (mvpolyPolyMvpolyDef_454 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ≠ 0 ∧
    (mvpolyPolyMvpolyDef_454 Φ).resultant (Polynomial.derivative (mvpolyPolyMvpolyDef_454 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ∣ (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) := by
  set R := (mvpolyPolyMvpolyDef_454 Φ).resultant (Polynomial.derivative (mvpolyPolyMvpolyDef_454 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) with hR
  set linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := f.map (Int.castRingHom ℂ) with hfc
  have hmem : ∀ θ : ℂ, R.IsRoot θ → θ ∈ linear_recurrence_eq_zero_of_submodule_matrix_lem_4.roots := by
    intro θ h
    have h' : Polynomial.aeval θ R = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact h
    have := poly_eq_zero_of_mvpoly_lem_8 hC hc θ h'
    rw [Polynomial.mem_roots core_arithmetic_eq_zero_lem_46, Polynomial.IsRoot, hfc, ← algebraMap_int_eq,
      Polynomial.eval_map_algebraMap]
    exact this
  have h_step_hyp_14068 : R ≠ 0 := by
    intro h0
    obtain ⟨θ, hθ⟩ := Infinite.exists_notMem_finset linear_recurrence_eq_zero_of_submodule_matrix_lem_4.roots.toFinset
    exact hθ (Multiset.mem_toFinset.mpr (hmem θ (by rw [h0]; simp)))
  refine ⟨h_step_hyp_14068, ?_⟩
  refine Polynomial.Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) h_step_hyp_14068 ?_
  rw [Multiset.le_iff_count]
  intro θ
  by_cases hθ : θ ∈ R.roots
  · have h2 := Multiset.one_le_count_iff_mem.mpr (hmem θ ((Polynomial.mem_roots h_step_hyp_14068).mp hθ))
    rw [Polynomial.roots_pow, Multiset.count_nsmul]
    calc Multiset.count θ R.roots ≤ Multiset.card R.roots := Multiset.count_le_card _ _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ 2 * n ^ 2 := (poly_deriv_le_of_mvpoly_lem_2 Φ).trans hdn
      _ ≤ 2 * n ^ 2 * _ := Nat.le_mul_of_pos_right _ h2
  · rw [Multiset.count_eq_zero.mpr hθ]; exact Nat.zero_le _

theorem poly_eq_lem_372 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    (hgen : ℂ⟮x, y⟯ = ⊤) (MatrixLinearNs556 : Polynomial (Polynomial ℂ)) (h_measurable_hyp_90 : MatrixLinearNs556.Monic)
    (h_tendsto_hyp_40 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y MatrixLinearNs556 = 0) (H : Polynomial (Polynomial ℂ))
    (h_matrix_mem_hyp_2 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y H = 0) (e : L) (he : IsPolyEqPred x e) :
    ∃ P : Polynomial (Polynomial ℂ), Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P =
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (Polynomial.derivative H) * e := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : Polynomial (Polynomial ℂ),
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = Polynomial.aeval y P := fun P => rfl
  have : FaithfulSMul (Polynomial ℂ) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hx)
  let _ : Algebra (RatFunc ℂ) L := RatFunc.liftAlgebra ℂ L
  have : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L := RatFunc.isScalarTower_liftAlgebra ℂ L
  have hyA : IsIntegral (Polynomial ℂ) y := ⟨MatrixLinearNs556, h_measurable_hyp_90, h_tendsto_hyp_40⟩
  have h_step_hyp_17542 : IsIntegral (RatFunc ℂ) y := hyA.tower_top
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ p : Polynomial ℂ, Polynomial.aeval x p ∈ (RatFunc ℂ)⟮y⟯ := by
    intro p
    have : Polynomial.aeval x p =
        algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have htop : (RatFunc ℂ)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hgen]; trivial
    let E : IntermediateField ℂ L := ((RatFunc ℂ)⟮y⟯).toSubfield.toIntermediateField
      (fun q => by
        have h := matrix_linear_eq_of_mvpoly_poly_lem_444 (Polynomial.C q)
        rw [Polynomial.aeval_C] at h
        exact h)
    have hle : ℂ⟮x, y⟯ ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | hw
      · change w ∈ (RatFunc ℂ)⟮y⟯
        have h := matrix_linear_eq_of_mvpoly_poly_lem_444 Polynomial.X
        rwa [Polynomial.aeval_X] at h
      · rw [Set.mem_singleton_iff] at hw; subst hw
        change w ∈ (RatFunc ℂ)⟮w⟯
        exact IntermediateField.mem_adjoin_simple_self _ _
    exact hle hz
  have hadj : Algebra.adjoin (RatFunc ℂ) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_hyp_17542.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have : FiniteDimensional (RatFunc ℂ) L := (PowerBasis.ofAdjoinEqTop h_step_hyp_17542 hadj).finite
  have h_sum_hyp_218 := traceForm_dualSubmodule_adjoin (Polynomial ℂ) (RatFunc ℂ) hadj hyA
  have h_step_hyp_12326 : e ∈ (Algebra.traceForm (RatFunc ℂ) L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Polynomial ℂ) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hw' : IsIntegral (Polynomial ℂ) w := adjoin_le_integralClosure hyA hw
    have h_step_hyp_55148 : IsIntegral (Polynomial ℂ) (e * w) := IsIntegral.mul he hw'
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace h_step_hyp_55148)
  rw [h_sum_hyp_218, Submodule.mem_smul_pointwise_iff_exists] at h_step_hyp_12326
  obtain ⟨z, hz, h_step_hyp_40174⟩ := h_step_hyp_12326
  have hsep : (minpoly (RatFunc ℂ) y).Separable := Algebra.IsSeparable.isSeparable (RatFunc ℂ) y
  have coeff_ne_zero_of_val_lem := hsep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc ℂ) y)
  have h_nat_deg_hyp_70 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) hyA
  rw [h_nat_deg_hyp_70, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at coeff_ne_zero_of_val_lem h_step_hyp_40174
  have hz' : Polynomial.aeval y (Polynomial.derivative (minpoly (Polynomial ℂ) y)) * e = z := by
    rw [← h_step_hyp_40174, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, one_mul]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hyA (p := H) h_matrix_mem_hyp_2
  have h_step_hyp_32508 := minpoly.aeval (Polynomial ℂ) y
  have h_step_hyp_52890 : Polynomial.aeval y (Polynomial.derivative H) * e = Polynomial.aeval y h * z := by
    rw [hh, Polynomial.derivative_mul, map_add, map_mul, map_mul, h_step_hyp_32508, zero_mul, add_zero, ← hz']
    ring
  have hmem : Polynomial.aeval y h * z ∈ Algebra.adjoin (Polynomial ℂ) {y} :=
    Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton _ _) hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hP.trans h_step_hyp_52890.symm⟩

theorem mvpoly_poly_deg_eq_zero_lem_8 (a : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) a) = 0 := by
  refine Nat.le_zero.mp ?_
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (degreeOf_add_le _ _ _).trans (max_le hp hq)
  | monomial k r =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_pow_le _ _ _).trans ?_
    rw [degreeOf_X]; simp

theorem mvpoly_poly_lt_of_nat_deg_lem {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : Polynomial (Polynomial ℂ))
    (d : ℕ) (hQ : Q.natDegree < d) : ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < d) ∧
      aeval ![x, y] P = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y Q := by
  refine ⟨∑ j ∈ Finset.range d,
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j, ?_, ?_⟩
  · intro m hm
    have h1 : degreeOf 1 (∑ j ∈ Finset.range d,
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j) ≤ d - 1 := by
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [mvpoly_poly_deg_eq_zero_lem_8, zero_add]
      refine (degreeOf_pow_le _ _ _).trans ?_
      rw [degreeOf_X, Finset.mem_range] at *
      simp only [↓reduceIte, mul_one]
      omega
    have := monomial_le_degreeOf 1 hm
    have hd : 0 < d := by omega
    omega
  · conv_rhs => rw [Polynomial.as_sum_range' Q d hQ]
    rw [Polynomial.eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.aeval_X,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    simp

theorem matrix_linear_prop_of_mvpoly_poly_lem_536 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CoreArithmeticNs230 n c f Φ L x y) : IsMvpolyPolyPropPred180 n Φ f x y := by
  intro e he
  obtain ⟨-, hx, hgen, hΦ, -⟩ := hP.field
  have hd := tot_deg_lt_of_mvpoly_poly_lem_4 hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1
  have hc := coeff_tot_deg_ne_zero_of_mvpoly_poly_lem (hP.inf _ rfl).1 hd
  have h_tot_deg_le_hyp_42 : Φ.totalDegree ≤ n := hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.2
  have hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2 := by
    have h1 : Φ.totalDegree + (Φ.totalDegree - 1) ≤ 2 * n := by omega
    calc (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ (2 * n) * n :=
          Nat.mul_le_mul h1 h_tot_deg_le_hyp_42
      _ = 2 * n ^ 2 := by ring
  have core_arithmetic_eq_zero_lem_46 : f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    have hf : f = 0 := (Polynomial.map_eq_zero_iff (Int.castRingHom ℂ).injective_int).mp h
    exact hP.cover.1.1.ne_zero (by rw [hf, Polynomial.map_zero])
  set φ : Polynomial ℂ →+* L := (Polynomial.aeval x).toRingHom with hφ
  set G := mvpolyPolyMvpolyDef_454 Φ with hG
  set MatrixLinearNs556 := Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) * G
    with h_measurable_hyp_90
  have h_step_hyp_7300 : MatrixLinearNs556.Monic := poly_coeff_prop_of_mvpoly_lem hc
  have h_tendsto_hyp_40 : Polynomial.eval₂ φ y G = 0 := by
    rw [hφ, hG, mvpoly_poly_eq_lem_1522]; exact hΦ
  have h_poly_hyp_48 : Polynomial.eval₂ φ y MatrixLinearNs556 = 0 := by rw [h_measurable_hyp_90, Polynomial.eval₂_mul, h_tendsto_hyp_40, mul_zero]
  obtain ⟨PolynomialRingsNs244, hP1⟩ := poly_eq_lem_372 hx hgen MatrixLinearNs556 h_step_hyp_7300 h_poly_hyp_48 G h_tendsto_hyp_40 e he
  obtain ⟨h_step_hyp_14068, W, hW⟩ := poly_deriv_ne_zero_of_mvpoly_lem_14 (n := n) hP.cover.2 core_arithmetic_eq_zero_lem_46 hc hdn
  have h_supp_le_hyp_2 : G.natDegree = Φ.totalDegree := nat_deg_tot_deg_eq_of_mvpoly_poly_lem_4 hc
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
    (Polynomial.derivative G) (m := Φ.totalDegree) (n := Φ.totalDegree - 1) h_supp_le_hyp_2.le
    ((Polynomial.natDegree_derivative_le G).trans (by rw [h_supp_le_hyp_2])) (Or.inl (by omega))
  have hres := congrArg (Polynomial.eval₂ φ y) hpq
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, h_tendsto_hyp_40, zero_mul, zero_add,
    Polynomial.eval₂_C] at hres
  have hfx : Polynomial.aeval x f ^ (2 * n ^ 2) =
      φ ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2)) := by
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap]
  have key : Polynomial.aeval x f ^ (2 * n ^ 2) * e =
      Polynomial.eval₂ φ y (Polynomial.C W * q * PolynomialRingsNs244) := by
    rw [hfx, hW, map_mul, ← hres, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hP1]
    ring
  set BinaryPolynomial := Polynomial.C W * q * PolynomialRingsNs244
  have h_le_hyp_736 : MatrixLinearNs556 ≠ 1 := by
    intro h1; rw [h1, Polynomial.eval₂_one] at h_poly_hyp_48; exact one_ne_zero h_poly_hyp_48
  have hlt : (BinaryPolynomial %ₘ MatrixLinearNs556).natDegree < Φ.totalDegree :=
    (Polynomial.natDegree_modByMonic_lt BinaryPolynomial h_step_hyp_7300 h_le_hyp_736).trans_le
      ((Polynomial.natDegree_C_mul_le _ _).trans h_supp_le_hyp_2.le)
  have absDef_164 : Polynomial.eval₂ φ y (BinaryPolynomial %ₘ MatrixLinearNs556) = Polynomial.eval₂ φ y BinaryPolynomial := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div BinaryPolynomial MatrixLinearNs556]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, h_poly_hyp_48, zero_mul, add_zero]
  obtain ⟨P, hPs, hPe⟩ := mvpoly_poly_lt_of_nat_deg_lem x y (BinaryPolynomial %ₘ MatrixLinearNs556) Φ.totalDegree hlt
  exact ⟨P, hPs, by rw [hPe, absDef_164, key]⟩

theorem mvpoly_poly_supp_le_lem_24 (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h_eq_hyp_4996 : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) : ∀ (k : ℕ) (m : Fin 2 →₀ ℕ) (a : ℂ) (B : ℕ), m 1 = k →
    m 0 + m 1 ≤ B → ∃ H R : MvPolynomial (Fin 2) ℂ, monomial m a = P * H + R ∧
      R.totalDegree ≤ B ∧ ∀ m' ∈ R.support, m' 1 < D := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m a B hk hB
  by_cases hlt : m 1 < D
  · refine ⟨0, monomial m a, by ring, ?_, ?_⟩
    · exact (totalDegree_monomial_le m a).trans ((mvpoly_poly_supp_mem_lem_124 m).le.trans hB)
    · intro m' hm'
      have := support_monomial_subset hm'
      rw [Finset.mem_singleton] at this
      rw [this]; exact hlt
  · rw [not_lt] at hlt
    set c0 := P.coeff (Finsupp.single 1 D) with hc0
    set m' := m - Finsupp.single 1 D with hm'
    have hm : m = m' + Finsupp.single 1 D :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hlt)).symm
    have h_ne_zero_hyp_428 : m' 0 = m 0 := by simp [hm']
    have h_le_hyp_5130 : m' 1 = m 1 - D := by simp [hm']
    set CoreArithmeticInjNs2 := P - monomial (Finsupp.single 1 D) c0 with h_prod_le_hyp_18
    have h_step_hyp_704 : P = monomial (Finsupp.single 1 D) c0 + CoreArithmeticInjNs2 := by rw [h_prod_le_hyp_18]; ring
    have h_eq_hyp_322 : monomial m a = P * monomial m' (a / c0) -
        ∑ b ∈ CoreArithmeticInjNs2.support, monomial (m' + b) (a / c0 * CoreArithmeticInjNs2.coeff b) := by
      have h1 : CoreArithmeticInjNs2 * monomial m' (a / c0) =
          ∑ b ∈ CoreArithmeticInjNs2.support, monomial (m' + b) (a / c0 * CoreArithmeticInjNs2.coeff b) := by
        conv_lhs => rw [CoreArithmeticInjNs2.as_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [monomial_mul_monomial, add_comm b m', mul_comm (CoreArithmeticInjNs2.coeff b)]
      rw [← h1, h_step_hyp_704, add_mul, add_sub_cancel_right, monomial_mul_monomial,
        add_comm (Finsupp.single 1 D) m', ← hm, mul_div_cancel₀ a hc]
    have h_abs_hyp_36 : ∀ b ∈ CoreArithmeticInjNs2.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
        monomial (m' + b) (a / c0 * CoreArithmeticInjNs2.coeff b) = P * H + R ∧ R.totalDegree ≤ B ∧
          ∀ m'' ∈ R.support, m'' 1 < D := by
      intro b hb
      have h_le_hyp_8214 : b ≠ Finsupp.single 1 D := by
        intro h
        rw [MvPolynomial.mem_support_iff, h_prod_le_hyp_18, coeff_sub, coeff_monomial, if_pos h.symm, h, hc0,
          sub_self] at hb
        exact hb rfl
      have hbs : b ∈ P.support := by
        rw [MvPolynomial.mem_support_iff] at hb ⊢
        rwa [h_prod_le_hyp_18, coeff_sub, coeff_monomial, if_neg (Ne.symm h_le_hyp_8214), sub_zero] at hb
      have supp_coeff_le_of_mvpoly_poly_lem_80 : b 0 + b 1 ≤ D := by
        have := le_totalDegree hbs
        rw [mvpoly_poly_supp_mem_lem_124] at this
        omega
      have hb1 : b 1 < D := by
        by_contra hcon
        apply h_le_hyp_8214
        ext i
        fin_cases i
        · simp; omega
        · simp; omega
      refine ih ((m' + b) 1) ?_ _ _ B rfl ?_
      · simp only [Finsupp.add_apply]; omega
      · simp only [Finsupp.add_apply]; omega
    choose! IsDiffOnDiffNormMemPred IsAbsExistsPred146 h_mem_hyp_4030 h_step_hyp_33862 hRs using h_abs_hyp_36
    refine ⟨monomial m' (a / c0) - ∑ b ∈ CoreArithmeticInjNs2.support, IsDiffOnDiffNormMemPred b, -∑ b ∈ CoreArithmeticInjNs2.support, IsAbsExistsPred146 b, ?_, ?_, ?_⟩
    · rw [h_eq_hyp_322, Finset.sum_congr rfl h_mem_hyp_4030, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · rw [totalDegree_neg]
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => h_step_hyp_33862 b hb)
    · intro m'' h_lt_hyp_580
      rw [support_neg] at h_lt_hyp_580
      obtain ⟨b, hb, artin_galois_exists_lem_376⟩ := Finset.mem_biUnion.1 (support_sum h_lt_hyp_580)
      exact hRs b hb m'' artin_galois_exists_lem_376

theorem mvpoly_poly_supp_le_lem_42 (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h_eq_hyp_4996 : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (Q : MvPolynomial (Fin 2) ℂ) :
    ∃ H R : MvPolynomial (Fin 2) ℂ, Q = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
      ∀ m ∈ R.support, m 1 < D := by
  have h_abs_hyp_36 : ∀ b ∈ Q.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
      monomial b (Q.coeff b) = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
        ∀ m ∈ R.support, m 1 < D := by
    intro b hb
    have := le_totalDegree hb
    rw [mvpoly_poly_supp_mem_lem_124] at this
    exact mvpoly_poly_supp_le_lem_24 P D h_eq_hyp_4996 hc (b 1) b _ _ rfl this
  choose! IsDiffOnDiffNormMemPred IsAbsExistsPred146 h_mem_hyp_4030 h_step_hyp_33862 hRs using h_abs_hyp_36
  refine ⟨∑ b ∈ Q.support, IsDiffOnDiffNormMemPred b, ∑ b ∈ Q.support, IsAbsExistsPred146 b, ?_, ?_, ?_⟩
  · conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_congr rfl h_mem_hyp_4030, Finset.sum_add_distrib, ← Finset.mul_sum]
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => h_step_hyp_33862 b hb)
  · intro m hm
    obtain ⟨b, hb, artin_galois_exists_lem_376⟩ := Finset.mem_biUnion.1 (support_sum hm)
    exact hRs b hb m artin_galois_exists_lem_376

theorem mvpoly_poly_nat_deg_le_lem_42 (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [Finset.mem_range] at hi
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]; omega

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_62 (p : Polynomial ℂ) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).support) : m 1 = 0 := by
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial] at hi
  have := support_monomial_subset hi
  rw [Finset.mem_singleton] at this
  rw [this]; simp

theorem mvpoly_poly_eq_lem_2316 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (p : Polynomial ℂ) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval x p := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]; simp

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_126 (P K : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (hdvd : P ∣ K) (hK : ∀ m ∈ K.support, m 1 < D) :
    K = 0 := by
  by_contra hK0
  obtain ⟨H, rfl⟩ := hdvd
  have hP0 : P ≠ 0 := fun h => hc (by simp [h])
  have h_ne_zero_hyp_280 : H ≠ 0 := fun h => hK0 (by rw [h, mul_zero])
  have IsSumExistsPred28 : D ≤ degreeOf 1 (P * H) := by
    rw [degreeOf_mul_eq hP0 h_ne_zero_hyp_280]
    have := monomial_le_degreeOf 1 ((MvPolynomial.mem_support_iff).2 hc)
    simp at this
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hK0 (support_eq_empty.1 h))
  have h_lt_hyp_780 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hK m hm)
  have := (degreeOf_lt_iff h_lt_hyp_780).2 hK
  omega

theorem matrix_linear_prop_of_mvpoly_poly_lem_292 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : IsPolyEqPred x y)
    (Q : MvPolynomial (Fin 2) ℂ) : IsPolyEqPred x (aeval ![x, y] Q) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y at hy
  change IsIntegral (Polynomial ℂ) (aeval ![x, y] Q)
  have hx : IsIntegral (Polynomial ℂ) x := by
    have := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := Polynomial.X)
    rwa [show algebraMap (Polynomial ℂ) L Polynomial.X = x from Polynomial.aeval_X x] at this
  have core_arithmetic_eq_lem_15176 : ∀ i, IsIntegral (Polynomial ℂ) (![x, y] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
  induction Q using MvPolynomial.induction_on with
  | C q =>
    have : aeval ![x, y] (C q) = algebraMap (Polynomial ℂ) L (Polynomial.C q) := by
      rw [aeval_C]; exact (Polynomial.aeval_C x q).symm
    rw [this]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (core_arithmetic_eq_lem_15176 i)

theorem matrix_linear_prop_of_mvpoly_poly_lem_250 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (P : MvPolynomial (Fin 2) ℂ)
    (D : ℕ) (h_eq_hyp_4996 : P.totalDegree ≤ D) (hc : P.coeff (Finsupp.single 1 D) ≠ 0)
    (hP : aeval ![x, y] P = 0) : IsPolyEqPred x y := by
  obtain ⟨H, R, hQ, -, hR⟩ := mvpoly_poly_supp_le_lem_42 P D h_eq_hyp_4996 hc (X 1 ^ D)
  have h_mem_hyp_2138 : y ^ D = aeval ![x, y] R := by
    have := congrArg (aeval ![x, y]) hQ
    simpa [hP] using this
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y
  refine ⟨Polynomial.X ^ D - ∑ b ∈ R.support,
    Polynomial.C (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * Polynomial.X ^ (b 1),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro b hb
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (hR b hb))
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, h_mem_hyp_2138, Polynomial.eval₂_finsetSum, sub_eq_zero]
    conv_lhs => rw [R.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    change _ = Polynomial.aeval x (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * y ^ (b 1)
    simp [mul_assoc]

theorem matrix_linear_prop_lem_110 {L : Type} [Field L] [Algebra ℂ L] {x u v w : L} (hu : IsPolyEqPred x u)
    (core_arithmetic_eq_lem_15176 : IsPolyEqPred x v) (hw : IsPolyEqPred x w) : IsPolyEqPred x (u - v * w) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hu' : IsIntegral (Polynomial ℂ) u := hu
  have hv' : IsIntegral (Polynomial ℂ) v := core_arithmetic_eq_lem_15176
  have hw' : IsIntegral (Polynomial ℂ) w := hw
  exact hu'.sub (hv'.mul hw')

theorem coeff_tot_deg_ne_zero_of_mvpoly_poly_lem_2 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hP : CoreArithmeticNs230 n c f Φ L x y) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  set t : Polynomial ℂ := aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) with ht
  obtain ⟨IsPolyCoeffNatDegLePred6, hsep, -⟩ := hP.inf t ht
  have coeff_ne_zero_of_val_lem : t ≠ 0 := hsep.ne_zero
  have hlt : t.degree < Φ.totalDegree := by
    rw [ht, homogeneousComponent_apply, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hms, h_finrank_le_hyp_74⟩ := hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h_finrank_le_hyp_74
    have hm1 : m 1 < Φ.totalDegree := by
      by_contra hcon
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [MvPolynomial.mem_support_iff, this] at hms
      exact hms h0
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      Polynomial.algebraMap_eq]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 hm1)
  rw [Polynomial.degree_eq_natDegree coeff_ne_zero_of_val_lem, IsPolyCoeffNatDegLePred6] at hlt
  exact lt_irrefl _ hlt

theorem matrix_linear_prop_of_mvpoly_poly_lem_460 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CoreArithmeticNs230 n c f Φ L x y) (IsConvexMeasureExistsPred82 : IsMvpolyPolyMvpolyEqZeroPred4 Φ x y) (hD : IsMvpolyPolyPropPred180 n Φ f x y) :
    ArtinGaloisNs86 n f x y ∧ IsMvpolyPolyTotDegNeZeroPred n f x y := by
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := coeff_tot_deg_ne_zero_of_mvpoly_poly_lem_2 hP
  have h_eq_hyp_4996 : Φ.totalDegree ≤ Φ.totalDegree := le_rfl
  have h_diff_hyp_60 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  have h_exists_hyp_264 : Φ.totalDegree ≤ n := hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.2
  have hy : IsPolyEqPred x y := matrix_linear_prop_of_mvpoly_poly_lem_250 Φ _ h_eq_hyp_4996 hc0 h_diff_hyp_60
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    intro h; apply hP.cover.1.1.ne_zero; rw [h, Polynomial.map_zero]
  refine ⟨?_, ?_⟩
  · intro e he m
    obtain ⟨P0, h_step_hyp_62980, hP0⟩ := hD e he
    set matrixMatrixDef_222 := f.map (Int.castRingHom ℂ) with hfq
    have hfx : Polynomial.aeval x matrixMatrixDef_222 = Polynomial.aeval x f := by
      rw [hfq, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    have h_ne_zero_hyp_1300 : matrixMatrixDef_222 ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 core_arithmetic_eq_zero_lem_46
    set g := matrixMatrixDef_222 ^ (m + 2 * n ^ 2) with hg
    have hg0 : g ≠ 0 := pow_ne_zero _ h_ne_zero_hyp_1300
    have hgd : g.natDegree = (m + 2 * n ^ 2) * f.natDegree := by
      rw [hg, Polynomial.natDegree_pow, hfq,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
    set W : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) * X 1 ^ (b 1)
      with hW
    set P' : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) * X 1 ^ (b 1)
      with hP'
    have hsplit : P0 = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g * W + P' := by
      conv_lhs => rw [P0.as_sum]
      rw [hW, hP', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have log_height_le_lem_26 : (Polynomial.X ^ (b 0) : Polynomial ℂ) =
          g * (Polynomial.X ^ (b 0) / g) + Polynomial.X ^ (b 0) % g :=
        (EuclideanDomain.div_add_mod _ _).symm
      have hX : (X 0 : MvPolynomial (Fin 2) ℂ) ^ (b 0) =
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g *
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) := by
        rw [← map_mul, ← map_add, ← log_height_le_lem_26, map_pow, Polynomial.aeval_X]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, hX]
      ring
    have h_integrable_hyp_114 : IsPolyEqPred x (aeval ![x, y] W) := matrix_linear_prop_of_mvpoly_poly_lem_292 hy W
    have hgx : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g) =
        Polynomial.aeval x f ^ m * Polynomial.aeval x f ^ (2 * n ^ 2) := by
      rw [mvpoly_poly_eq_lem_2316, hg, map_pow, hfx, ← pow_add]
    have hfm : IsPolyEqPred x (Polynomial.aeval x f ^ m) := by
      have := matrix_linear_prop_of_mvpoly_poly_lem_292 hy (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (matrixMatrixDef_222 ^ m))
      rwa [mvpoly_poly_eq_lem_2316, map_pow, hfx] at this
    refine ⟨e - Polynomial.aeval x f ^ m * aeval ![x, y] W, aeval ![x, y] W,
      matrix_linear_prop_lem_110 he hfm h_integrable_hyp_114, h_integrable_hyp_114, by ring, P', ?_, ?_⟩
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
      refine (totalDegree_mul _ _).trans ?_
      refine (add_le_add ((totalDegree_mul _ _).trans
        (add_le_add (totalDegree_C _).le (mvpoly_poly_nat_deg_le_lem_42 _))) (totalDegree_X_pow _ _).le).trans ?_
      have h1 : (Polynomial.X ^ (b 0) % g).natDegree ≤ g.natDegree := by
        by_cases hr : Polynomial.X ^ (b 0) % g = 0
        · rw [hr, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · exact Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt _ hg0).le
      have h2 := h_step_hyp_62980 b hb
      rw [hgd] at h1
      generalize (m + 2 * n ^ 2) * f.natDegree = K at h1 ⊢
      omega
    · have := congrArg (aeval ![x, y]) hsplit
      rw [hP0, map_add, map_mul, hgx] at this
      linear_combination -this
  · intro e he G Q B hG hQ hQe
    obtain ⟨P0, h_step_hyp_62980, hP0⟩ := hD e he
    obtain ⟨H, R, hQR, h_step_hyp_33862, hRs⟩ := mvpoly_poly_supp_le_lem_42 Φ _ h_eq_hyp_4996 hc0 Q
    have h_step_hyp_12148 := mvpoly_poly_eq_lem_2316 x y G
    have hK : R - Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G * P0 = 0 := by
      apply matrix_linear_eq_zero_of_mvpoly_poly_lem_126 Φ _ Φ.totalDegree hc0
      · apply IsConvexMeasureExistsPred82
        have := congrArg (aeval ![x, y]) hQR
        rw [map_add, map_mul, h_diff_hyp_60, zero_mul, zero_add, hQe] at this
        rw [map_sub, map_mul, h_step_hyp_12148, hP0, ← this, sub_self]
      · intro m hm
        rcases Finset.mem_union.1 (support_sub (Fin 2) _ _ hm) with h | h
        · exact hRs m h
        · obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h)
          rw [Finsupp.add_apply, matrix_linear_eq_zero_of_mvpoly_poly_lem_62 G u hu, zero_add]
          exact h_step_hyp_62980 v core_arithmetic_eq_lem_15176
    have h_eq_hyp_8782 := sub_eq_zero.1 hK
    have h_ne_zero_hyp_712 : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G ≠ 0 := by
      intro h0
      apply hG
      have : Polynomial.aeval x G = 0 := by rw [← h_step_hyp_12148, h0, map_zero]
      exact (transcendental_iff_injective.1 hP.field.2.1) (this.trans (map_zero _).symm)
    refine ⟨P0, ?_, hP0⟩
    by_cases h_ne_zero_hyp_780 : P0 = 0
    · rw [h_ne_zero_hyp_780, totalDegree_zero]; exact Nat.zero_le _
    · have := totalDegree_mul_of_isDomain h_ne_zero_hyp_712 h_ne_zero_hyp_780
      rw [← h_eq_hyp_8782] at this
      omega

def IsPolyCoeffLePred2 (t : ℕ) : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C)
    (Polynomial.C Polynomial.X * Polynomial.X ^ t)

theorem coeff_le_of_poly_lem_2 (t : ℕ) (g : Polynomial (Polynomial ℂ)) (N j : ℕ) :
    ((IsPolyCoeffLePred2 t g).coeff N).coeff j =
      if j * t ≤ N then (g.coeff j).coeff (N - j * t) else 0 := by
  have h2 : IsPolyCoeffLePred2 t g = ∑ k ∈ g.support, Polynomial.C (Polynomial.X ^ k) *
      (Polynomial.X ^ (k * t) * (g.coeff k).map Polynomial.C) := by
    rw [IsPolyCoeffLePred2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, Polynomial.coe_mapRingHom]
    ring
  have h3 : ∀ k, ((Polynomial.C (Polynomial.X ^ k) * (Polynomial.X ^ (k * t) *
      (g.coeff k).map Polynomial.C) : Polynomial (Polynomial ℂ)).coeff N).coeff j =
      if k = j ∧ k * t ≤ N then (g.coeff k).coeff (N - k * t) else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    by_cases h5 : k = j
    · subst h5
      by_cases h4 : k * t ≤ N
      · simp [h4, Polynomial.coeff_map]
      · simp [h4]
    · rw [if_neg (fun h : k = j ∧ k * t ≤ N => h5 h.1)]
      split_ifs with core_arithmetic_eq_lem_23628 h7
      · rw [Polynomial.coeff_map, Polynomial.coeff_C, if_neg (by omega)]
      · simp
      · rfl
  rw [h2, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun k _ => h3 k]
  by_cases hj : j ∈ g.support
  · rw [Finset.sum_eq_single j (fun k _ hk => if_neg fun h => hk h.1) (fun h => absurd hj h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk => if_neg fun h : k = j ∧ k * t ≤ N => hj (h.1 ▸ hk)]
    rw [Polynomial.notMem_support_iff.mp hj]; simp

theorem nat_deg_le_of_poly_coeff_lem_2 (t W : ℕ) (g : Polynomial (Polynomial ℂ))
    (h : ∀ j, (g.coeff j).natDegree + j * t ≤ W ∨ g.coeff j = 0) :
    (IsPolyCoeffLePred2 t g).natDegree ≤ W := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  ext j
  rw [coeff_le_of_poly_lem_2, Polynomial.coeff_zero]
  split_ifs with h_step_hyp_17044
  · rcases h j with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [h, Polynomial.coeff_zero]
  · rfl

theorem coeff_nat_deg_le_of_poly_lem_16 (t : ℕ) (g : Polynomial (Polynomial ℂ)) (j : ℕ) (hj : g.coeff j ≠ 0) :
    (g.coeff j).natDegree + j * t ≤ (IsPolyCoeffLePred2 t g).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  intro h0
  have := coeff_le_of_poly_lem_2 t g ((g.coeff j).natDegree + j * t) j
  rw [h0, Polynomial.coeff_zero, if_pos (by omega), Nat.add_sub_cancel] at this
  exact hj (Polynomial.leadingCoeff_eq_zero.mp this.symm)

theorem matrix_linear_ne_zero_of_poly_lem_4 (t : ℕ) (g : Polynomial (Polynomial ℂ)) (hg : g ≠ 0) :
    IsPolyCoeffLePred2 t g ≠ 0 := by
  intro h0
  apply hg
  ext j k
  have := coeff_le_of_poly_lem_2 t g (k + j * t) j
  rw [h0, if_pos (by omega), Nat.add_sub_cancel] at this
  simpa using this.symm

theorem det_nat_deg_le_of_poly_matrix_lem_6 {m : ℕ} (N : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℂ)))
    (W : ℕ) (h : ∀ i j, (N i j).natDegree ≤ W) : N.det.natDegree ≤ m * W := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i : Fin m, W := Finset.sum_le_sum fun i _ => h _ _
    _ = m * W := by simp

theorem poly_eq_zero_of_matrix_lem_2 {L : Type} [Field L] [Algebra ℂ L] (x y z : L) {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (hM : ∀ j : Fin m, z * y ^ (j : ℕ) = ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ)) :
    M.charpoly.eval₂ (Polynomial.aeval x).toRingHom z = 0 := by
  set M' := M.map (Polynomial.aeval x).toRingHom with hM'
  set v : Fin m → L := fun i => y ^ (i : ℕ) with hv'
  have core_arithmetic_eq_lem_15176 : M'.mulVec v = z • v := by
    ext j
    show ∑ i, (Polynomial.aeval x) (M j i) * y ^ (i : ℕ) = z * y ^ (j : ℕ)
    exact (hM j).symm
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, (M' ^ k).mulVec v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, core_arithmetic_eq_lem_15176, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have key : ∀ p : Polynomial L,
      (Polynomial.aeval M' p).mulVec v = (Polynomial.aeval z p) • v := by
    intro p
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, deriv_coeff_nat_deg_le_lem_6, smul_smul, smul_eq_mul]
  have h0 := key M'.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 ⟨0, hm⟩
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, v, pow_zero, mul_one] at h1
  rw [hM', Matrix.charpoly_map, Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  simpa using h1.symm

def IsPolyNatDegSumExistsPred2 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) (z : L) : Prop :=
  ∃ g : Fin m → Polynomial ℂ, (∀ i, (g i).natDegree ≤ N) ∧
    z = ∑ i, Polynomial.aeval x (g i) * y ^ (i : ℕ)

theorem matrix_linear_prop_lem_2116 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) :
    IsPolyNatDegSumExistsPred2 x y m N 0 :=
  ⟨0, fun i => by simp, by simp⟩

theorem matrix_linear_prop_lem_2550 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z w : L}
    (hz : IsPolyNatDegSumExistsPred2 x y m N z) (hw : IsPolyNatDegSumExistsPred2 x y m N w) :
    IsPolyNatDegSumExistsPred2 x y m N (z + w) := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨g', hg', rfl⟩ := hw
  refine ⟨g + g', fun i => (Polynomial.natDegree_add_le _ _).trans (max_le (hg i) (hg' i)), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem matrix_linear_prop_lem_2598 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z : L} (q : ℂ)
    (hz : IsPolyNatDegSumExistsPred2 x y m N z) : IsPolyNatDegSumExistsPred2 x y m N (algebraMap ℂ L q * z) := by
  obtain ⟨g, hg, rfl⟩ := hz
  refine ⟨fun i => Polynomial.C q * g i,
    fun i => (Polynomial.natDegree_C_mul_le _ _).trans (hg i), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem sum_mem_lem_992 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {ι : Type}
    (s : Finset ι) (F : ι → L) (h : ∀ i ∈ s, IsPolyNatDegSumExistsPred2 x y m N (F i)) :
    IsPolyNatDegSumExistsPred2 x y m N (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => matrix_linear_prop_lem_2550) (matrix_linear_prop_lem_2116 x y m N) h

theorem matrix_linear_le_of_sum_lem_16 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    ∀ b a N, a + b ≤ N → IsPolyNatDegSumExistsPred2 x y m N (x ^ a * y ^ b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a N hab
  by_cases hb : b < m
  · refine ⟨fun i => if (i : ℕ) = b then Polynomial.X ^ a else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [Polynomial.natDegree_X_pow]; omega
      · simp
    · rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp
      · intro i _ hi
        dsimp only
        rw [if_neg (fun h => hi (Fin.ext h))]
        simp
      · simp
  · replace hb : m ≤ b := Nat.le_of_not_lt hb
    have : x ^ a * y ^ b =
        ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (a + s 0) * y ^ (b - m + s 1)) := by
      have hb' : y ^ b = y ^ (b - m) * y ^ m := by rw [← pow_add, Nat.sub_add_cancel hb]
      rw [hb', hy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_add, pow_add]
      ring
    rw [this]
    refine sum_mem_lem_992 _ _ fun s hs => matrix_linear_prop_lem_2598 _ (ih _ ?_ _ _ ?_)
    · have := (hS s hs).2
      omega
    · have := (hS s hs).1
      omega

theorem matrix_linear_prop_of_mvpoly_poly_lem_370 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (Q : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hQ : Q.totalDegree ≤ N) :
    IsPolyNatDegSumExistsPred2 x y m N (aeval ![x, y] Q) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_132]
  exact sum_mem_lem_992 _ _ fun s hs => matrix_linear_prop_lem_2598 _
    (matrix_linear_le_of_sum_lem_16 x y m S cf hS hy _ _ _ ((tot_deg_le_of_mvpoly_poly_lem_28 Q s hs).trans hQ))

theorem poly_coeff_eq_of_mvpoly_lem_38 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ).coeff
      Φ.totalDegree = Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  set e := Φ.totalDegree
  set H := homogeneousComponent e Φ
  have h_abs_hyp_36 : ∀ s ∈ H.support, (Polynomial.C (H.coeff s) *
      (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e =
      if s = Finsupp.single 1 e then Φ.coeff (Finsupp.single 1 e) else 0 := by
    intro s hs
    have IsPolyCoeffNatDegLePred6 : s 0 + s 1 = e := by
      have h1 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_homogeneousComponent] at h1
      split_ifs at h1 with h2
      · rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      · exact absurd rfl h1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h3 : s = Finsupp.single 1 e
    · subst h3
      rw [if_pos rfl, if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
      simp
    · rw [if_neg h3, if_neg]
      · simp
      · intro h4
        apply h3
        ext i
        fin_cases i <;> simp <;> omega
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  have h_integral_hyp_50 : ∀ s ∈ H.support, ((algebraMap ℂ (Polynomial ℂ)) (H.coeff s) *
      ∏ i, (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) i ^ s i).coeff e =
      (Polynomial.C (H.coeff s) * (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e := by
    intro s _
    congr 1
    simp [Fin.prod_univ_two]
  rw [Finset.sum_congr rfl h_integral_hyp_50, Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_ite_eq']
  split_ifs with h5
  · rfl
  · have : H.coeff (Finsupp.single 1 e) = 0 := MvPolynomial.notMem_support_iff.mp h5
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)] at this
    simp [this]

theorem tot_deg_sum_exists_of_mvpoly_poly_lem {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : CoreArithmeticNs230 n c f Φ L x y) :
    0 < Φ.totalDegree ∧ Φ.totalDegree ≤ n ∧
      ∃ (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ),
        (∀ t ∈ S, t 0 + t 1 ≤ Φ.totalDegree ∧ t 1 < Φ.totalDegree) ∧
        y ^ Φ.totalDegree = ∑ t ∈ S, algebraMap ℂ L (cf t) * (x ^ (t 0) * y ^ (t 1)) := by
  have hde : 0 < Φ.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 := hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0] at h1
    by_cases hc : Φ.coeff 0 = 0
    · rw [hc, MvPolynomial.C_0] at h1
      exact not_irreducible_zero h1
    · exact h1.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  refine ⟨hde, hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.2, ?_⟩
  have val_fld_4140 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    rw [← poly_coeff_eq_of_mvpoly_lem_38]
    intro h0
    have h1 := (hP.inf _ rfl).1
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
        Polynomial ℂ) ≠ 0 := by
      intro h3
      rw [h3, Polynomial.natDegree_zero] at h1
      omega
    apply h2
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, h1]
    exact h0
  set e := Φ.totalDegree with he
  set t0 : Fin 2 →₀ ℕ := Finsupp.single 1 e with matrix_linear_exists_lem_1318
  have hmem : t0 ∈ Φ.support := MvPolynomial.mem_support_iff.mpr val_fld_4140
  have hrel := hP.field.2.2.2.1
  rw [supp_coeff_mem_of_mvpoly_poly_lem_132, ← Finset.add_sum_erase _ _ hmem] at hrel
  have h_step_hyp_49946 : t0 0 = 0 := by simp [t0]
  have matrix_linear_le_lem_662 : t0 1 = e := by simp [t0]
  rw [h_step_hyp_49946, matrix_linear_le_lem_662, pow_zero, one_mul] at hrel
  have hl : algebraMap ℂ L (Φ.coeff t0) ≠ 0 := (map_ne_zero _).mpr val_fld_4140
  refine ⟨Φ.support.erase t0, fun u => -(Φ.coeff u) / Φ.coeff t0, ?_, ?_⟩
  · intro u hu
    have h1 := tot_deg_le_of_mvpoly_poly_lem_28 Φ u (Finset.mem_of_mem_erase hu)
    refine ⟨h1, lt_of_le_of_ne (by omega) fun h2 => Finset.ne_of_mem_erase hu ?_⟩
    ext i
    fin_cases i
    · simp [t0]
      omega
    · simp [t0, h2]
  · have h3 := eq_neg_of_add_eq_zero_left hrel
    have key : y ^ e = -(algebraMap ℂ L (Φ.coeff t0))⁻¹ * ∑ u ∈ Φ.support.erase t0,
        algebraMap ℂ L (Φ.coeff u) * (x ^ (u 0) * y ^ (u 1)) := by
      rw [neg_mul, ← mul_neg, ← h3, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_div₀, map_neg]
    ring

theorem poly_sum_eq_of_mvpoly_lem {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (P : MvPolynomial (Fin 2) ℂ) :
    ∃ M : Matrix (Fin m) (Fin m) (Polynomial ℂ), (∀ i j, (M i j).natDegree ≤ P.totalDegree + m) ∧
      ∀ j : Fin m, aeval ![x, y] P * y ^ (j : ℕ) =
        ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ) := by
  have h : ∀ j : Fin m,
      IsPolyNatDegSumExistsPred2 x y m (P.totalDegree + m) (aeval ![x, y] P * y ^ (j : ℕ)) := by
    intro j
    have h1 : aeval ![x, y] P * y ^ (j : ℕ) = aeval ![x, y] (P * MvPolynomial.X 1 ^ (j : ℕ)) := by
      simp
    rw [h1]
    refine matrix_linear_prop_of_mvpoly_poly_lem_370 x y m S cf hS hy _ _ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add le_rfl ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    rw [MvPolynomial.totalDegree_X, mul_one]
    exact j.2.le
  choose g hg1 hg2 using h
  exact ⟨g, fun j i => hg1 j i, hg2⟩

theorem poly_nat_deg_le_of_matrix_lem {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (t : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ t) (φ : Polynomial ℂ) :
    (IsPolyCoeffLePred2 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X))).natDegree ≤
      m * (φ.natDegree + t) := by
  set ψ : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C φ * Polynomial.X) with hψ
  have h1 : IsPolyCoeffLePred2 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X)) =
      ((IsPolyCoeffLePred2 t).comp ψ) M.charmatrix.det := rfl
  rw [h1, RingHom.map_det]
  apply det_nat_deg_le_of_poly_matrix_lem_6
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, map_sub]
  have hX : ((IsPolyCoeffLePred2 t).comp ψ Polynomial.X).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, IsPolyCoeffLePred2, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_mul_le.trans
      (add_le_add Polynomial.natDegree_map_le (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hC : ((IsPolyCoeffLePred2 t).comp ψ (Polynomial.C (M i j))).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, IsPolyCoeffLePred2, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_le.trans ((hM i j).trans (Nat.le_add_left _ _))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hC)
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact hX
  · rw [Matrix.diagonal_apply_ne _ hij, map_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem mvpoly_poly_nat_deg_le_lem_38 (g : Polynomial ℂ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) g).totalDegree ≤ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

theorem matrix_linear_prop_of_sum_lem_2 {n : ℕ} {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) : TensorLiouvilleDerivNs n x y := by
  intro A hA
  obtain ⟨M, hM1, hM2⟩ := poly_sum_eq_of_mvpoly_lem x y m S cf hS hy A
  set t := A.totalDegree + m with ht
  set IsCoreArithmeticLePred128 := aeval ![x, y] A with h_le_hyp_11758
  have hχ := poly_eq_zero_of_matrix_lem_2 x y IsCoreArithmeticLePred128 hm M hM2
  have h_step_hyp_18768 : M.charpoly.Monic := Matrix.charpoly_monic M
  have IsPolyCoeffNatDegLePred6 : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hwt := poly_nat_deg_le_of_matrix_lem M t hM1 1
  rw [Polynomial.C_1, one_mul, Polynomial.comp_X, Polynomial.natDegree_one, zero_add] at hwt
  have matrix_linear_eq_lem_10524 : ∀ k, (M.charpoly.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : M.charpoly.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := coeff_nat_deg_le_of_poly_lem_16 t M.charpoly k hk
      omega
  set j := M.charpoly.natTrailingDegree with hj
  have hj0 : M.charpoly.coeff j ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr h_step_hyp_18768.ne_zero
  obtain ⟨h, hh⟩ : Polynomial.X ^ j ∣ M.charpoly := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hch : ∀ k, h.coeff k = M.charpoly.coeff (k + j) := by
    intro k
    rw [hh, Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom IsCoreArithmeticLePred128 h = 0 := by
    rw [hh, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hχ
    exact (mul_eq_zero.mp hχ).resolve_left (pow_ne_zero _ hA)
  rw [← Polynomial.X_mul_divX_add h, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at matrix_linear_eq_of_mvpoly_poly_lem_12
  set h0 := h.coeff 0 with infPlaceFinPlaceDiscrDef
  have h_ne_zero_hyp_946 : h0 ≠ 0 := by rw [infPlaceFinPlaceDiscrDef, hch, zero_add]; exact hj0
  have hlc : h0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_ne_zero_hyp_946
  set ι : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)).toRingHom with hι
  have hcomp : (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom.comp ι =
      (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [ι]
    · simp [ι]
  refine ⟨MvPolynomial.C (-h0.leadingCoeff⁻¹) * (h.divX).eval₂ ι A,
    Polynomial.C h0.leadingCoeff⁻¹ * h0, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  · have h1 : aeval ![x, y] ((h.divX).eval₂ ι A) =
        Polynomial.eval₂ (Polynomial.aeval x).toRingHom IsCoreArithmeticLePred128 h.divX := by
      have := Polynomial.hom_eval₂ h.divX ι
        (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom A
      rw [hcomp] at this
      exact this
    rw [map_mul, h1, MvPolynomial.aeval_C, map_mul, Polynomial.aeval_C]
    have h2 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom IsCoreArithmeticLePred128 h.divX * IsCoreArithmeticLePred128 =
        -Polynomial.aeval x h0 := by
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left matrix_linear_eq_of_mvpoly_poly_lem_12
    rw [mul_assoc, h2]
    simp only [map_neg, map_inv₀]
    ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hi1 : (h.divX).coeff i = M.charpoly.coeff (i + 1 + j) := by
      rw [Polynomial.coeff_divX, hch]
    have norm_le_lem_352 : i + 1 + j ≤ m := by
      rw [← IsPolyCoeffNatDegLePred6]
      apply Polynomial.le_natDegree_of_ne_zero
      rw [← hi1]
      exact Polynomial.mem_support_iff.mp hi
    have h_step_hyp_55344 : (ι ((h.divX).coeff i)).totalDegree ≤ m * t :=
      (mvpoly_poly_nat_deg_le_lem_38 _).trans (hi1 ▸ matrix_linear_eq_lem_10524 _)
    have h_le_hyp_7962 : (A ^ i).totalDegree ≤ m * t := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      exact Nat.mul_le_mul (by omega) (by omega)
    have h_le_hyp_4972 : m * t ≤ n * (A.totalDegree + n) := Nat.mul_le_mul hmn (by omega)
    nlinarith
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h3 : h0.natDegree ≤ m * t := by
      rw [infPlaceFinPlaceDiscrDef, hch, zero_add]
      exact matrix_linear_eq_lem_10524 j
    exact h3.trans (Nat.mul_le_mul hmn (by omega))

theorem matrix_linear_prop_of_poly_sum_lem {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hx : Transcendental ℂ x)
    (hf : f.map (Int.castRingHom ℂ) ≠ 0) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    IsPolynomialRingsEqPred1432 n f x y := by
  intro e D he hN hD
  obtain ⟨P, hP1, hP2⟩ := hN
  have hn : 1 ≤ n := by omega
  have h_exists_hyp_264 : D ≤ polynomialRingsDef_480 n := le_trans (by nlinarith) hD
  refine ⟨⟨P, hP1.trans h_exists_hyp_264, hP2⟩, ?_⟩
  obtain ⟨M, hM1, hM2⟩ := poly_sum_eq_of_mvpoly_lem x y m S cf hS hy P
  set t := P.totalDegree + m with ht
  set φ : Polynomial ℂ := (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) with hφ
  have h_ne_zero_hyp_34 : φ ≠ 0 := pow_ne_zero _ hf
  have h_step_hyp_52698 : Polynomial.aeval x φ = Polynomial.aeval x f ^ (2 * n ^ 2) := by
    rw [hφ, map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have h_step_hyp_18768 : M.charpoly.Monic := Matrix.charpoly_monic M
  have IsPolyCoeffNatDegLePred6 : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set g := M.charpoly.comp (Polynomial.C φ * Polynomial.X) with hg
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) L) :=
    transcendental_iff_injective.mp hx
  have _ : Module.IsTorsionFree (Polynomial ℂ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have IsSumExistsPred28 : Polynomial.aeval e g = 0 := by
    rw [hg, Polynomial.aeval_comp]
    have h1 : Polynomial.aeval e (Polynomial.C φ * Polynomial.X) = aeval ![x, y] P := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hP2]
      show Polynomial.aeval x φ * e = _
      rw [h_step_hyp_52698]
    rw [h1, Polynomial.aeval_def]
    exact poly_eq_zero_of_matrix_lem_2 x y _ hm M hM2
  have hgm : g.coeff m = φ ^ m := by
    have h1 : M.charpoly.coeff m = 1 := by
      have := h_step_hyp_18768.coeff_natDegree
      rwa [IsPolyCoeffNatDegLePred6] at this
    rw [hg, Polynomial.comp_C_mul_X_coeff, h1, one_mul]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hgm
    exact pow_ne_zero _ h_ne_zero_hyp_34 hgm.symm
  have h_nat_deg_le_hyp_24 : g.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N h_eq_hyp_1912
      rw [hg, Polynomial.comp_C_mul_X_coeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgm]
      exact pow_ne_zero _ h_ne_zero_hyp_34
  have artin_galois_exists_of_submodule_matrix_lem : minpoly (Polynomial ℂ) e ∣ g := minpoly.isIntegrallyClosed_dvd he IsSumExistsPred28
  have h_step_hyp_3144 : (minpoly (Polynomial ℂ) e).Monic := minpoly.monic he
  set μ := minpoly (Polynomial ℂ) e with hμ
  obtain ⟨q, hq⟩ := artin_galois_exists_of_submodule_matrix_lem
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hg0 hq
  have h_sum_hyp_12 : g.natDegree = μ.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul h_step_hyp_3144.ne_zero polynomial_rings_eq_lem_1442]
  have h_step_hyp_38404 : q.leadingCoeff = φ ^ m := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, h_step_hyp_3144.leadingCoeff, one_mul] at this
    rw [← this, Polynomial.leadingCoeff, h_nat_deg_le_hyp_24, hgm]
  have mvpoly_poly_ideal_exists_lem_42 := poly_nat_deg_le_of_matrix_lem M t hM1 φ
  rw [← hg, hq, map_mul, Polynomial.natDegree_mul (matrix_linear_ne_zero_of_poly_lem_4 t _ h_step_hyp_3144.ne_zero)
    (matrix_linear_ne_zero_of_poly_lem_4 t _ polynomial_rings_eq_lem_1442)] at mvpoly_poly_ideal_exists_lem_42
  have h_norm_le_hyp_68 := coeff_nat_deg_le_of_poly_lem_16 t q q.natDegree (by
    rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr polynomial_rings_eq_lem_1442)
  rw [← Polynomial.leadingCoeff, h_step_hyp_38404, Polynomial.natDegree_pow] at h_norm_le_hyp_68
  have h_ideal_norm_ideal_le_hyp_8 : m = μ.natDegree + q.natDegree := by rw [← h_nat_deg_le_hyp_24, h_sum_hyp_12]
  have h_nat_deg_le_hyp_102 : (IsPolyCoeffLePred2 t μ).natDegree ≤ μ.natDegree * t := by
    have e1 : m * (φ.natDegree + t) = m * φ.natDegree + μ.natDegree * t + q.natDegree * t := by
      rw [h_ideal_norm_ideal_le_hyp_8]; ring
    nlinarith
  have h_step_hyp_51492 : ∀ k, (μ.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : μ.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := coeff_nat_deg_le_of_poly_lem_16 t μ k hk
      have : μ.natDegree * t ≤ m * t := Nat.mul_le_mul_right _ (by omega)
      omega
  have h_step_hyp_28162 : μ.natDegree ≤ n := by omega
  set p := Polynomial.X ^ (n - μ.natDegree) * μ with hp
  have hpmon : p.Monic := (Polynomial.monic_X_pow _).mul h_step_hyp_3144
  have hpdeg : p.natDegree = n := by
    rw [hp, (Polynomial.monic_X_pow _).natDegree_mul h_step_hyp_3144, Polynomial.natDegree_X_pow]
    omega
  have hpe : Polynomial.aeval e p = 0 := by
    rw [hp, map_mul, minpoly.aeval, mul_zero]
  refine ⟨fun k => p.coeff k, fun k => ?_, ?_⟩
  · show (p.coeff k).natDegree ≤ polynomialRingsDef_480 n
    rw [hp, Polynomial.coeff_X_pow_mul']
    have hmt : m * t ≤ polynomialRingsDef_480 n := le_trans (Nat.mul_le_mul hmn (by omega)) hD
    split_ifs
    · exact (h_step_hyp_51492 _).trans hmt
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · have hpn : p.coeff n = 1 := by rw [← hpdeg]; exact hpmon.coeff_natDegree
    rw [Polynomial.aeval_eq_sum_range, hpdeg, Finset.sum_range_succ, hpn, one_smul] at hpe
    have h2 : ∀ k ∈ Finset.range n,
        p.coeff k • e ^ k = Polynomial.aeval x (p.coeff k) * e ^ k := fun k _ =>
      Algebra.smul_def _ _
    rw [Finset.sum_congr rfl h2] at hpe
    rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.aeval x (p.coeff k) * e ^ k) n, add_comm]
    exact hpe

theorem matrix_linear_prop_of_mvpoly_poly_lem_466 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CoreArithmeticNs230 n c f Φ L x y) : IsPolynomialRingsEqPred1432 n f x y ∧ TensorLiouvilleDerivNs n x y := by
  obtain ⟨hde, hdn, S, cf, hS, hy⟩ := tot_deg_sum_exists_of_mvpoly_poly_lem hP
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr core_arithmetic_eq_zero_lem_46
  exact ⟨matrix_linear_prop_of_poly_sum_lem x y _ hde hdn hP.field.2.1 hf S cf hS hy,
    matrix_linear_prop_of_sum_lem_2 x y _ hde hdn S cf hS hy⟩

theorem poly_prop_lem_24 {L : Type} [Field L] [Algebra ℂ L] [Algebra (Polynomial ℂ) L] {x y : L}
    (halg : ∀ g : (Polynomial ℂ), algebraMap (Polynomial ℂ) L g = Polynomial.aeval x g)
    (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (hy : IsAlgebraic ℂ⟮x⟯ y) :
    IsDedekindDomain (integralClosure (Polynomial ℂ) L) ∧
      IsFractionRing (integralClosure (Polynomial ℂ) L) L := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let _ : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (e.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).toAlgebra
  let e' : RatFunc ℂ ≃ₐ[(Polynomial ℂ)] ℂ⟮x⟯ :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective e.toRingHom (EquivLike.bijective e))
      (fun g => rfl)
  have : IsFractionRing (Polynomial ℂ) ℂ⟮x⟯ := IsLocalization.isLocalization_of_algEquiv _ e'
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L := IsScalarTower.of_algebraMap_eq (fun g => by
    rw [halg, RingHom.algebraMap_toAlgebra]
    show Polynomial.aeval x g = ((e (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) : ℂ⟮x⟯) : L)
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    simp)
  have : FiniteDimensional ℂ⟮x⟯ L := by
    have h1 : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional hy.isIntegral
    have h2 : ℂ⟮x⟯⟮y⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z ∈ ℂ⟮x, y⟯ := hxy ▸ trivial
      have hle : ℂ⟮x, y⟯ ≤ (ℂ⟮x⟯⟮y⟯).restrictScalars ℂ := by
        rw [adjoin_le_iff]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with h | h
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact IntermediateField.algebraMap_mem (ℂ⟮x⟯⟮y⟯) ⟨x, mem_adjoin_simple_self ℂ x⟩
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact mem_adjoin_simple_self _ _
      exact (mem_restrictScalars ℂ).mp (hle hz)
    rw [h2] at h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := ℂ⟮x⟯) (E := L)).toLinearEquiv
  exact ⟨integralClosure.isDedekindDomain (Polynomial ℂ) ℂ⟮x⟯ L,
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial ℂ) ℂ⟮x⟯ L _⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_88 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {P : MvPolynomial (Fin 2) ℂ}
    (hx : Transcendental ℂ x) (hP : P ≠ 0) (h0 : MvPolynomial.aeval ![x, y] P = 0) :
    IsAlgebraic ℂ⟮x⟯ y := by
  let schemesCurvesDef_372 : ℂ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℂ x⟩
  let ρ : MvPolynomial (Fin 2) ℂ →+* Polynomial (ℂ⟮x⟯) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C schemesCurvesDef_372, Polynomial.X]
  have key : ∀ (t : L) (Q : MvPolynomial (Fin 2) ℂ),
      Polynomial.eval₂ (algebraMap ℂ⟮x⟯ L) t (ρ Q) =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, t] Q := by
    intro t Q
    have h := MvPolynomial.eval₂_comp_left (Polynomial.eval₂RingHom (algebraMap ℂ⟮x⟯ L) t)
      (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C schemesCurvesDef_372, Polynomial.X] Q
    rw [Polynomial.coe_eval₂RingHom] at h
    refine h.trans ?_
    congr 1
    · exact RingHom.ext fun c => by simp
    · funext i
      fin_cases i <;> simp [schemesCurvesDef_372]
  refine ⟨ρ P, ?_, ?_⟩
  · intro hQ
    apply hP
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let pr : (Polynomial ℂ) := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (v 1)] P
    have e1 : Polynomial.aeval x pr =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, algebraMap ℂ L (v 1)] P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.aeval x).toRingHom Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    have h1 : Polynomial.aeval x pr = 0 := by
      rw [e1, ← key, hQ, Polynomial.eval₂_zero]
    have h2 : pr = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact hx ⟨pr, coeff_ne_zero_of_val_lem, h1⟩
    have e2 : Polynomial.eval (v 0) pr = MvPolynomial.eval v P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom (v 0)) Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      show _ = MvPolynomial.eval₂ (RingHom.id ℂ) v P
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    rw [← e2, h2, Polynomial.eval_zero]
  · rw [Polynomial.aeval_def, key, ← MvPolynomial.aeval_def]
    exact h0


theorem matrix_linear_prop_of_mvpoly_poly_lem_392 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CoreArithmeticNs230 n c f Φ L x y) (hT : IsAbsLePred118 f x T) : IsPolyPropPred8 f x T := by
  intro u w hu hw m h_diff_on_diff_eventually_hyp
  let alg : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hx : Transcendental ℂ x := hP.field.2.1
  obtain ⟨h_step_hyp_23908, h_step_hyp_16372⟩ :=
    poly_prop_lem_24 (L := L) (y := y) (fun g => rfl) hx hP.field.2.2.1
      (matrix_linear_prop_of_mvpoly_poly_lem_88 hx hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1.ne_zero hP.field.2.2.2.1)
  have hfx : Polynomial.aeval x f =
      algebraMap (Polynomial ℂ) L (f.map (algebraMap ℤ ℂ)) :=
    (Polynomial.aeval_map_algebraMap ℂ x f).symm
  have hfint : IsPolyEqPred x (Polynomial.aeval x f) := by
    rw [hfx]
    exact isIntegral_algebraMap
  by_cases hu0 : u = 0
  · exact ⟨0, 0, isIntegral_zero, isIntegral_zero, by simp [hu0]⟩
  let U : integralClosure (Polynomial ℂ) L := ⟨u, hu⟩
  let W : integralClosure (Polynomial ℂ) L := ⟨w, hw⟩
  let G : integralClosure (Polynomial ℂ) L := ⟨_, hfint⟩
  have h_le_hyp_6554 : U ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    intro h
    have h0 : Polynomial.aeval x f = 0 := congrArg Subtype.val h
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
      rintro rfl
      have hs := hP.cover.1.1
      rw [Polynomial.map_zero] at hs
      exact Polynomial.not_separable_zero hs
    have hm0 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).mpr core_arithmetic_eq_zero_lem_46
    exact hx ⟨_, hm0, (Polynomial.aeval_map_algebraMap ℂ x f).trans h0⟩
  obtain ⟨b, c, hbc⟩ := matrix_linear_exists_of_prime_spectrum_ideal_lem h_le_hyp_6554 (pow_ne_zero m h_ne_zero_hyp_1506) (w := W) (fun P h_eq_hyp_2758 => by
    have h_ideal_mem_hyp_34 : G ∈ P.asIdeal := P.isPrime.mem_of_pow_mem m h_eq_hyp_2758
    obtain ⟨hlg, ⟨t, ht⟩, matrix_linear_eq_lem_1488, hlt, -⟩ := ideal_exists_of_prime_spectrum_lem_4 (L := L) P
    have h_step_hyp_43026 : primeSpectrumDef_22 L P ∈ T := by
      refine (hT _).mpr ⟨⟨hlg, fun q => ?_⟩, ⟨t, ht⟩, hlt G h_ideal_mem_hyp_34⟩
      rcases eq_or_ne q 0 with rfl | hq
      · rw [map_zero, map_zero]
        simp [IsPolynomialRingsIffPred48]
      have h_step_hyp_59610 : IsPolyEqPred x (algebraMap ℂ L q) := by
        rw [← Polynomial.aeval_C x q]
        exact isIntegral_algebraMap
      have h_step_hyp_42602 : IsPolyEqPred x (algebraMap ℂ L q⁻¹) := by
        rw [← Polynomial.aeval_C x q⁻¹]
        exact isIntegral_algebraMap
      let Q : integralClosure (Polynomial ℂ) L := ⟨_, h_step_hyp_59610⟩
      let Q' : integralClosure (Polynomial ℂ) L := ⟨_, h_step_hyp_42602⟩
      have h_step_hyp_2524 : Q * Q' = 1 := by
        apply Subtype.ext
        change algebraMap ℂ L q * algebraMap ℂ L q⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hq, map_one]
      have h_ne_zero_hyp_604 : Q ≠ 0 := fun h => by
        rw [h, zero_mul] at h_step_hyp_2524
        exact zero_ne_one h_step_hyp_2524
      have h1 := matrix_linear_eq_lem_1488 Q h_ne_zero_hyp_604
      change IsPolynomialRingsIffPred48 (primeSpectrumDef_22 L P (algebraMap ℂ L q)) = _ at h1
      rw [h1, Nat.cast_eq_zero]
      refine multiplicity_eq_zero_of_not_dvd ?_
      rw [Ideal.dvd_span_singleton]
      exact fun h => P.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.of_mul_eq_one _ h_step_hyp_2524))
    rcases h_diff_on_diff_eventually_hyp _ h_step_hyp_43026 with h | ⟨hw0, hwu⟩ | hfu
    · exact absurd h hu0
    · have h_prod_ne_zero_hyp_6 : W ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
      refine Or.inl ⟨h_prod_ne_zero_hyp_6, ?_⟩
      have e1 := matrix_linear_eq_lem_1488 W h_prod_ne_zero_hyp_6
      have e2 := matrix_linear_eq_lem_1488 U h_le_hyp_6554
      change IsPolynomialRingsIffPred48 (primeSpectrumDef_22 L P w) = _ at e1
      change IsPolynomialRingsIffPred48 (primeSpectrumDef_22 L P u) = _ at e2
      rw [e1, e2] at hwu
      exact_mod_cast hwu
    · refine Or.inr ?_
      have e1 := matrix_linear_eq_lem_1488 G h_ne_zero_hyp_1506
      have e2 := matrix_linear_eq_lem_1488 U h_le_hyp_6554
      change IsPolynomialRingsIffPred48 (primeSpectrumDef_22 L P (Polynomial.aeval x f)) = _ at e1
      change IsPolynomialRingsIffPred48 (primeSpectrumDef_22 L P u) = _ at e2
      rw [e1, e2] at hfu
      rw [← Ideal.span_singleton_pow, FiniteMultiplicity.multiplicity_pow P.prime
        (FiniteMultiplicity.of_prime_left P.prime (by simpa using h_ne_zero_hyp_1506))]
      exact_mod_cast hfu)
  refine ⟨b, c, b.2, c.2, ?_⟩
  have h := congrArg Subtype.val hbc
  simpa using h

theorem matrix_linear_eq_lem_780 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (q : ℂ) (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 :=
  ((matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176.1).2.2.2.2.2.1 _ ((map_ne_zero (algebraMap ℂ L)).mpr hq)).mpr (core_arithmetic_eq_lem_15176.2 q)

theorem matrix_linear_le_lem_2006 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (matrix_linear_eq_lem_780 core_arithmetic_eq_lem_15176 q hq).le

theorem poly_eq_lem_44 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x f = ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

theorem poly_eq_lem_6 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem separable_prop_of_poly_lem_2 {f : Polynomial ℤ} (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable := by
  have h := hf.map (f := algebraMap ℚ ℂ)
  rwa [Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] at h

theorem matrix_linear_le_of_poly_separable_lem {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (e : L) (he : IsPolyEqPred x e) : v e ≤ 1 := by
  classical
  have hq := matrix_linear_le_lem_2006 core_arithmetic_eq_lem_15176
  have hx : v x ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have hfq : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
    have key := nat_deg_eq_of_poly_coeff_lem_2 v ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)) x
      (fun i => by rw [Polynomial.coeff_map]; exact hq _)
      (by
        rw [Polynomial.leadingCoeff_map]
        exact matrix_linear_eq_lem_780 core_arithmetic_eq_lem_15176 _ (Polynomial.leadingCoeff_ne_zero.mpr hfq)) hcon
    rw [← poly_eq_lem_44] at key
    have h1 : (1 : Γ) ≤ v x ^ ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).natDegree :=
      one_le_pow_of_one_le' hcon.le _
    rw [← key] at h1
    exact absurd hfx (not_lt.mpr h1)
  have hP : ∀ P : Polynomial ℂ, v (Polynomial.aeval x P) ≤ 1 := by
    intro P
    rw [Polynomial.aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i _
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hq _) (pow_le_one' hx _)
  obtain ⟨p, matrix_linear_eq_lem_7668, hpe⟩ := he
  have h_eq_hyp_3314 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 := hpe
  by_contra hcon
  rw [not_le] at hcon
  have key := nat_deg_eq_of_poly_coeff_lem_2 v (p.map (Polynomial.aeval x).toRingHom) e
    (fun i => by rw [Polynomial.coeff_map]; exact hP _)
    (by rw [(matrix_linear_eq_lem_7668.map _).leadingCoeff, map_one]) hcon
  rw [← Polynomial.eval₂_eq_eval_map, h_eq_hyp_3314, map_zero] at key
  exact (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hcon))) key.symm

theorem poly_ne_zero_lem_22 {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    {c : Polynomial ℂ} (hc : c ≠ 0) : Polynomial.aeval x c ≠ 0 :=
  fun h => hc (transcendental_iff.mp hx c h)

theorem poly_eq_lem_182 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hx : Transcendental ℂ x) (core_arithmetic_eq_lem_15176 : Place ℂ v) {a b : Polynomial ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsPolynomialRingsIffPred48 (v (Polynomial.aeval x (a * b))) =
      IsPolynomialRingsIffPred48 (v (Polynomial.aeval x a)) + IsPolynomialRingsIffPred48 (v (Polynomial.aeval x b)) := by
  rw [map_mul]
  exact (matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176.1).2.1 _ _ (poly_ne_zero_lem_22 hx ha) (poly_ne_zero_lem_22 hx hb)

theorem poly_eq_zero_lem_36 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {c : Polynomial ℂ} (hc : IsUnit c) : IsPolynomialRingsIffPred48 (v (Polynomial.aeval x c)) = 0 := by
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hc
  rw [Polynomial.aeval_C]
  exact core_arithmetic_eq_lem_15176.2 r

theorem poly_le_of_separable_lem {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (q : Polynomial ℂ) : v (Polynomial.aeval x q) ≤ 1 :=
  matrix_linear_le_of_poly_separable_lem hf core_arithmetic_eq_lem_15176 hfx (Polynomial.aeval x q)
    (@isIntegral_algebraMap (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra q)

theorem poly_le_of_coprime_lem {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) {a b : Polynomial ℂ} (hab : IsCoprime a b)
    (ha : 0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x a))) : IsPolynomialRingsIffPred48 (v (Polynomial.aeval x b)) ≤ 0 := by
  by_contra hb
  push Not at hb
  obtain ⟨u, w, h⟩ := hab
  have hA := matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176.1
  have coeff_ne_zero_of_val_lem : ∀ q : Polynomial ℂ, 0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x q)) →
      Polynomial.aeval x q ≠ 0 := by
    intro q hq h0
    rw [h0, map_zero, matrix_linear_ne_zero_lem_566] at hq
    exact lt_irrefl 0 hq
  have key : ∀ q r : Polynomial ℂ, 0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x q)) →
      v (Polynomial.aeval x (r * q)) < 1 := by
    intro q r hq
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (poly_le_of_separable_lem hf core_arithmetic_eq_lem_15176 hfx r))
      ((hA.2.2.2.2.1 _ (coeff_ne_zero_of_val_lem q hq)).mpr hq)
  have h1 := Valuation.map_add_lt v (key a u ha) (key b w hb)
  have h2 : Polynomial.aeval x (u * a) + Polynomial.aeval x (w * b) = 1 := by
    rw [← map_add, h, map_one]
  rw [h2, map_one] at h1
  exact lt_irrefl _ h1

theorem poly_dvd_of_separable_lem {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hx : Transcendental ℂ x)
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (hfx : v (Polynomial.aeval x f) < 1) (c : Polynomial ℂ) :
    IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) ∣ IsPolynomialRingsIffPred48 (v (Polynomial.aeval x c)) := by
  have hA := matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176.1
  have h_ne_zero_hyp_1302 := poly_eq_lem_6 f x
  have hF0 : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
  have hpos : 0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x (f.map (Int.castRingHom ℂ)))) := by
    rw [h_ne_zero_hyp_1302]
    exact (hA.2.2.2.2.1 _ (by rw [← h_ne_zero_hyp_1302]; exact poly_ne_zero_lem_22 hx hF0)).mp hfx
  have hex : ∀ g : Polynomial ℂ, 0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x g)) →
      ∃ p, Prime p ∧ p ∣ g ∧ 0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x p)) := by
    intro g
    refine UniqueFactorizationMonoid.induction_on_prime (P := fun g : Polynomial ℂ =>
      0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x g)) → ∃ p, Prime p ∧ p ∣ g ∧
        0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x p))) g ?_ ?_ ?_
    · intro h
      rw [map_zero, map_zero, matrix_linear_ne_zero_lem_566] at h
      exact absurd h (lt_irrefl 0)
    · intro u hu h
      rw [poly_eq_zero_lem_36 core_arithmetic_eq_lem_15176 hu] at h
      exact absurd h (lt_irrefl 0)
    · intro a q ha hq ih h
      rw [poly_eq_lem_182 hx core_arithmetic_eq_lem_15176 hq.ne_zero ha] at h
      by_cases hq' : 0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x q))
      · exact ⟨q, hq, dvd_mul_right q a, hq'⟩
      · obtain ⟨p, hp, hpa, hp'⟩ := ih (by omega)
        exact ⟨p, hp, dvd_mul_of_dvd_right hpa q, hp'⟩
  obtain ⟨p, hp, ⟨g, hg⟩, hpp⟩ := hex _ hpos
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hF0 hg
  have hpg : ¬ p ∣ g := by
    rintro ⟨k, rfl⟩
    exact hp.not_isUnit (hf.squarefree p ⟨k, by rw [hg]; ring⟩)
  have hg1 := poly_le_of_coprime_lem hf core_arithmetic_eq_lem_15176 hfx
    ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpg) hpp
  have hg2 := (hA.2.2.2.1 _ (poly_ne_zero_lem_22 hx hg0)).mp (poly_le_of_separable_lem hf core_arithmetic_eq_lem_15176 hfx g)
  rw [← h_ne_zero_hyp_1302, hg, poly_eq_lem_182 hx core_arithmetic_eq_lem_15176 hp.ne_zero hg0,
    show IsPolynomialRingsIffPred48 (v (Polynomial.aeval x g)) = 0 by omega, add_zero]
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun c : Polynomial ℂ =>
    IsPolynomialRingsIffPred48 (v (Polynomial.aeval x p)) ∣ IsPolynomialRingsIffPred48 (v (Polynomial.aeval x c))) c ?_ ?_ ?_
  · show IsPolynomialRingsIffPred48 (v (Polynomial.aeval x p)) ∣ IsPolynomialRingsIffPred48 (v (Polynomial.aeval x 0))
    rw [map_zero, map_zero, matrix_linear_ne_zero_lem_566]
    exact dvd_zero _
  · intro u hu
    show IsPolynomialRingsIffPred48 (v (Polynomial.aeval x p)) ∣ IsPolynomialRingsIffPred48 (v (Polynomial.aeval x u))
    rw [poly_eq_zero_lem_36 core_arithmetic_eq_lem_15176 hu]
    exact dvd_zero _
  · intro a q ha hq ih
    show IsPolynomialRingsIffPred48 (v (Polynomial.aeval x p)) ∣ IsPolynomialRingsIffPred48 (v (Polynomial.aeval x (q * a)))
    rw [poly_eq_lem_182 hx core_arithmetic_eq_lem_15176 hq.ne_zero ha]
    refine dvd_add ?_ ih
    by_cases hpq : p ∣ q
    · obtain ⟨r, rfl⟩ := hpq
      have hr : IsUnit r := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
      rw [poly_eq_lem_182 hx core_arithmetic_eq_lem_15176 hp.ne_zero hr.ne_zero, poly_eq_zero_lem_36 core_arithmetic_eq_lem_15176 hr, add_zero]
    · have h1 := poly_le_of_coprime_lem hf core_arithmetic_eq_lem_15176 hfx
        ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpq) hpp
      have h2 := (hA.2.2.2.1 _ (poly_ne_zero_lem_22 hx hq.ne_zero)).mp (poly_le_of_separable_lem hf core_arithmetic_eq_lem_15176 hfx q)
      rw [show IsPolynomialRingsIffPred48 (v (Polynomial.aeval x q)) = 0 by omega]
      exact dvd_zero _

theorem matrix_linear_dvd_of_poly_lem {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ IsPolynomialRingsIffPred48 (v (Polynomial.aeval x c))) (q : ℂ⟮x⟯) (hq : q ≠ 0) :
    (k : ℤ) ∣ IsPolynomialRingsIffPred48 (v (q : L)) := by
  obtain ⟨-, hA2, val_fld_2980, -⟩ := matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := x) (q : L)).1 q.2
  have hq' : (q : L) ≠ 0 := by simpa using hq
  have hs : Polynomial.aeval x s ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, div_zero]
  have hr : Polynomial.aeval x r ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, zero_div]
  rw [hrs, div_eq_mul_inv, hA2 _ _ hr (inv_ne_zero hs), val_fld_2980 _ hs]
  exact dvd_add (hk r) (dvd_neg.2 (hk s))

theorem finrank_le_of_poly_lem {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (hfin : FiniteDimensional ℂ⟮x⟯ L) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ IsPolynomialRingsIffPred48 (v (Polynomial.aeval x c))) (t : L) (ht : IsPolynomialRingsIffPred48 (v t) = 1) :
    k ≤ finrank ℂ⟮x⟯ L := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.zero_le _
  obtain ⟨-, hA2, -, -, -, -, -, -, h_step_hyp_146⟩ := matrix_linear_iff_lem_44 core_arithmetic_eq_lem_15176
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at ht
    simp [IsPolynomialRingsIffPred48] at ht
  have hli : LinearIndependent ℂ⟮x⟯ (fun j : Fin k => t ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    simp only [IntermediateField.smul_def, smul_eq_mul] at hg
    let o : Fin k → ℤ := fun j => IsPolynomialRingsIffPred48 (v ((g j : L) * t ^ (j : ℕ)))
    have h_nonempty_hyp_44 : (Finset.univ.filter (fun j => g j ≠ 0)).Nonempty := by
      obtain ⟨i, hi⟩ := coeff_ne_zero_of_val_lem
      exact ⟨i, by simp [hi]⟩
    obtain ⟨i0, h_mem_hyp_3172, matrix_linear_eq_zero_lem_1390⟩ := (Finset.univ.filter (fun j => g j ≠ 0)).exists_min_image o h_nonempty_hyp_44
    have h_norm_le_hyp_164 : g i0 ≠ 0 := by simpa using h_mem_hyp_3172
    have h_ne_zero_hyp_422 : (g i0 : L) ≠ 0 := by simpa using h_norm_le_hyp_164
    have h_step_hyp_30152 : ∀ j, g j ≠ 0 → ∃ m : ℤ, o j = k * m + ((j : ℕ) : ℤ) := by
      intro j hj
      have hj' : (g j : L) ≠ 0 := by simpa using hj
      obtain ⟨m, hm⟩ := matrix_linear_dvd_of_poly_lem core_arithmetic_eq_lem_15176 k hk (g j) hj
      refine ⟨m, ?_⟩
      simp only [o]
      rw [hA2 _ _ hj' (pow_ne_zero _ matrix_linear_exists_lem_1318), hm, matrix_linear_eq_lem_3970 core_arithmetic_eq_lem_15176 matrix_linear_exists_lem_1318, ht, mul_one]
    have hgt : ∀ j ∈ Finset.univ.erase i0, g j = 0 ∨ o i0 + 1 ≤ o j := by
      intro j hj
      by_cases h_ne_zero_hyp_298 : g j = 0
      · exact Or.inl h_ne_zero_hyp_298
      right
      have hle := matrix_linear_eq_zero_lem_1390 j (by simp [h_ne_zero_hyp_298])
      have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
      rcases lt_or_eq_of_le hle with h | h
      · omega
      · exfalso
        obtain ⟨m0, hm0⟩ := h_step_hyp_30152 i0 h_norm_le_hyp_164
        obtain ⟨m1, hm1⟩ := h_step_hyp_30152 j h_ne_zero_hyp_298
        rw [hm0, hm1] at h
        have h0 : ((i0 : ℕ) : ℤ) < k := by exact_mod_cast i0.2
        have h1 : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have h_deriv_hyp_28 : (0 : ℤ) ≤ ((i0 : ℕ) : ℤ) := Int.natCast_nonneg _
        have h_eq_hyp_8490 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
        have hd : m0 - m1 = 0 := by
          by_contra hd
          rcases lt_or_gt_of_ne hd with hd | hd
          · have : (k : ℤ) * (m0 - m1) ≤ -k := by nlinarith
            nlinarith
          · have : (k : ℤ) ≤ k * (m0 - m1) := by nlinarith
            nlinarith
        have h_step_hyp_58120 : m0 = m1 := by linarith
        rw [h_step_hyp_58120] at h
        exact hji (Fin.ext (by omega))
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (g j : L) * t ^ (j : ℕ))
      (Finset.mem_univ i0)
    have h_prod_mem_hyp_4 := h_step_hyp_146 (Finset.univ.erase i0) (fun j => (g j : L) * t ^ (j : ℕ)) (o i0 + 1) (by
      intro j hj
      rcases hgt j hj with h | h
      · left
        simp [h]
      · exact Or.inr h)
    rw [← hsplit] at hg
    rcases h_prod_mem_hyp_4 with h | h
    · rw [h, add_zero] at hg
      exact mul_ne_zero h_ne_zero_hyp_422 (pow_ne_zero _ matrix_linear_exists_lem_1318) hg
    · have heq := eq_neg_of_add_eq_zero_left hg
      have ho : o i0 = IsPolynomialRingsIffPred48 (v (∑ j ∈ Finset.univ.erase i0, (g j : L) * t ^ (j : ℕ))) := by
        simp only [o]
        rw [heq, Valuation.map_neg]
      linarith
  simpa using hli.fintype_card_le_finrank

theorem poly_coeff_le_of_mvpoly_lem_16 {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (u : R) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
        algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc, Polynomial.algebraMap_apply]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm coeff_ne_zero_of_val_lem
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply coeff_ne_zero_of_val_lem
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem poly_eq_of_mvpoly_lem_112 {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E] [Algebra K E]
    [IsScalarTower ℂ K E] (x' : K) (y : E) (P : MvPolynomial (Fin 2) ℂ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℂ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem finrank_tot_deg_le_of_mvpoly_poly_lem_4 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : CoreArithmeticNs230 n c f Φ L x y) : FiniteDimensional ℂ⟮x⟯ L ∧ finrank ℂ⟮x⟯ L ≤ Φ.totalDegree := by
  obtain ⟨-, -, hxy, hΦ, -⟩ := hP.field
  have h_step_hyp_18768 : ∀ m ∈ Φ.support, m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have h_lt_hyp_780 : 0 < Φ.totalDegree := by
    rcases Nat.eq_zero_or_pos Φ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, aeval_C] at hΦ
      have hc : Φ.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℂ L).injective).mp hΦ
      have : Φ = 0 := by rw [hC, hc, map_zero]
      exact hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1.ne_zero this
    · exact h0
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    intro h0
    have hhom : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support,
        m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with IsPolyCoeffNatDegLePred6
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at IsPolyCoeffNatDegLePred6; omega
      · exact absurd rfl hm
    obtain ⟨-, matrix_linear_eq_lem_10524⟩ := poly_coeff_le_of_mvpoly_lem_16 (homogeneousComponent Φ.totalDegree Φ) Φ.totalDegree
      (1 : ℂ) hhom
    have htop : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) =
        aeval ![Polynomial.C (1 : ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) := by
      rw [map_one]
    have hnd := (hP.inf _ rfl).1
    have coeff_ne_zero_of_val_lem : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hnd; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr coeff_ne_zero_of_val_lem
    rw [Polynomial.leadingCoeff, hnd, htop, matrix_linear_eq_lem_10524, coeff_homogeneousComponent,
      Finsupp.degree_single, if_pos rfl, h0] at hlc
    exact hlc (by simp)
  obtain ⟨h_step_hyp_24324, h_step_hyp_34278⟩ := poly_coeff_le_of_mvpoly_lem_16 Φ Φ.totalDegree (AdjoinSimple.gen ℂ x) h_step_hyp_18768
  have h_ne_zero_hyp_604 : aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ ≠ 0 := fun h => by
    rw [h, Polynomial.coeff_zero] at h_step_hyp_34278
    exact hc0 ((map_eq_zero_iff _ (algebraMap ℂ ℂ⟮x⟯).injective).mp h_step_hyp_34278.symm)
  have h_step_hyp_55972 :
      Polynomial.aeval y (aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ) = 0 := by
    rw [poly_eq_of_mvpoly_lem_112, AdjoinSimple.algebraMap_gen]
    exact hΦ
  have hint : IsIntegral ℂ⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, h_ne_zero_hyp_604, h_step_hyp_55972⟩
  have IsPolyCoeffNatDegLePred6 : (minpoly ℂ⟮x⟯ y).natDegree ≤ Φ.totalDegree :=
    (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℂ⟮x⟯ y h_ne_zero_hyp_604 h_step_hyp_55972)).trans h_step_hyp_24324
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by
      rw [hxy]
      exact IntermediateField.mem_top
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hz
    exact hz
  have hfd := IntermediateField.adjoin.finiteDimensional hint
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop] at hfd hfr
  rw [IntermediateField.finrank_top'] at hfr
  exact ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, hfr ▸ IsPolyCoeffNatDegLePred6⟩

theorem poly_prop_lem_16 {L : Type} [Field L] [Algebra ℂ L] {x : L}
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    @IsAlgebraic (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra g := by
  letI matrixLinearDef_988 : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x)).toRingHom.toAlgebra
  letI iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have matrix_linear_eq_lem_10524 : ∀ p : Polynomial ℂ,
      algebraMap ℂ⟮x⟯ L (algebraMap (Polynomial ℂ) ℂ⟮x⟯ p) = Polynomial.aeval x p := by
    intro p
    show ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x) p : ℂ⟮x⟯) : L) = _
    convert IntermediateField.AdjoinSimple.coe_aeval_gen_apply (F := ℂ) (α := x) p
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (matrix_linear_eq_lem_10524 p).symm
  have : Algebra.IsAlgebraic (Polynomial ℂ) ℂ⟮x⟯ := ⟨fun k => by
    obtain ⟨r, s, hk⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (α := x) (k : L)).1 k.2
    by_cases hs : Polynomial.aeval x s = 0
    · have core_arithmetic_exists_lem_758 : k = 0 := Subtype.ext (by simp [hk, hs])
      rw [core_arithmetic_exists_lem_758]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C s * Polynomial.X - Polynomial.C r, ?_, ?_⟩
      · intro h
        apply hs
        have h1 := congrArg (fun q => Polynomial.coeff q 1) h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, ite_true] at h1
        simp at h1
        simp [h1]
      · apply (algebraMap ℂ⟮x⟯ L).injective
        simp only [Polynomial.aeval_C,
          Polynomial.aeval_X, map_sub, map_mul, matrix_linear_eq_lem_10524, map_zero]
        have hk' : algebraMap ℂ⟮x⟯ L k = Polynomial.aeval x r / Polynomial.aeval x s := hk
        rw [hk']
        field_simp
        ring⟩
  have := hfin
  have hg : IsAlgebraic ℂ⟮x⟯ g := (IsIntegral.of_finite ℂ⟮x⟯ g).isAlgebraic
  exact hg.restrictScalars (Polynomial ℂ)

theorem matrix_linear_ne_zero_lem_868 {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    ∃ a s : L, IsPolyEqPred x a ∧ IsPolyEqPred x s ∧ s ≠ 0 ∧ g = a / s := by
  let iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  obtain ⟨y, hy, hint⟩ := (poly_prop_lem_16 hfin g).exists_integral_multiple
  have hyx : Polynomial.aeval x y ≠ 0 := fun h =>
    hy ((transcendental_iff_injective.1 hx) (by simpa using h))
  refine ⟨y • g, Polynomial.aeval x y, hint, ?_, hyx, ?_⟩
  · show IsIntegral (Polynomial ℂ) (algebraMap (Polynomial ℂ) L y)
    exact isIntegral_algebraMap
  · rw [Algebra.smul_def]
    show g = Polynomial.aeval x y * g / Polynomial.aeval x y
    field_simp


theorem matrix_linear_ne_zero_of_mvpoly_poly_lem_18 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CoreArithmeticNs230 n c f Φ L x y) (hT : IsAbsLePred118 f x T) :
    Polynomial.aeval x f ≠ 0 ∧ (∀ v ∈ T, ∀ e, IsPolyEqPred x e → v e ≤ 1) ∧
      (∀ v ∈ T, IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
      ∀ g : L, ∃ a s : L, IsPolyEqPred x a ∧ IsPolyEqPred x s ∧ s ≠ 0 ∧ g = a / s := by
  have hx : Transcendental ℂ x := hP.field.2.1
  have hsep := separable_prop_of_poly_lem_2 hP.cover.1.1
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h0
    apply hx
    refine ⟨f.map (Int.castRingHom ℂ), hsep.ne_zero, ?_⟩
    rw [poly_eq_lem_6]
    exact h0
  obtain ⟨hfin, hrank⟩ := finrank_tot_deg_le_of_mvpoly_poly_lem_4 hP
  refine ⟨hfx, fun v core_arithmetic_eq_lem_15176 e he => matrix_linear_le_of_poly_separable_lem hsep ((hT v).1 core_arithmetic_eq_lem_15176).1 ((hT v).1 core_arithmetic_eq_lem_15176).2.2 e he, ?_,
    matrix_linear_ne_zero_lem_868 hx hfin⟩
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨matrix_linear_eq_lem_8968, ⟨t, ht⟩, hlt⟩ := (hT v).1 core_arithmetic_eq_lem_15176
  have hA := matrix_linear_iff_lem_44 matrix_linear_eq_lem_8968.1
  have hpos : 0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) := (hA.2.2.2.2.1 _ hfx).1 hlt
  have hk := finrank_le_of_poly_lem matrix_linear_eq_lem_8968.1 hfin (IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f))).toNat
    (fun c => by
      rw [Int.toNat_of_nonneg hpos.le]
      exact poly_dvd_of_separable_lem hsep hx matrix_linear_eq_lem_8968 hlt c) t ht
  omega

theorem matrix_linear_eq_of_poly_lem_2 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : IsAbsLePred118 f x T) {u : Valuation L Γ} (hu : u ∈ T) (c : ℂ)
    (hc : c ≠ 0) : u (algebraMap ℂ L c) = 1 := by
  obtain ⟨⟨hlg, matrix_linear_eq_lem_1488⟩, -, -⟩ := (hT u).1 hu
  exact ((matrix_linear_iff_lem_44 hlg).2.2.2.2.2.1 _ ((map_ne_zero _).2 hc)).2 (matrix_linear_eq_lem_1488 c)

theorem matrix_linear_le_of_poly_lem {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : IsAbsLePred118 f x T) {u : Valuation L Γ} (hu : u ∈ T) (q : ℕ) :
    u (q : L) ≤ 1 := by
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  · rw [show (q : L) = algebraMap ℂ L (q : ℂ) by simp]
    exact (matrix_linear_eq_of_poly_lem_2 hT hu _ (by exact_mod_cast h)).le

theorem matrix_linear_prop_lem_1640 {L : Type} [Field L] [Algebra ℂ L] {x a s : L} (ha : IsPolyEqPred x a)
    (hs : IsPolyEqPred x s) (q : ℕ) : IsPolyEqPred x (a + (q : L) * s) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold IsPolyEqPred at ha hs ⊢
  have hq : IsIntegral (Polynomial ℂ) (q : L) := by
    have h := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := (q : Polynomial ℂ))
    have e : algebraMap (Polynomial ℂ) L (q : Polynomial ℂ) = (q : L) := map_natCast _ _
    rwa [e] at h
  exact IsIntegral.add ha (IsIntegral.mul hq hs)


theorem matrix_linear_exists_of_poly_lem_2 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : IsAbsLePred118 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : IsPolyPropPred8 f x T) (hI : ∀ v ∈ T, ∀ e, IsPolyEqPred x e → v e ≤ 1)
    (h_eq_hyp_7502 : ∀ g : L, ∃ a s : L, IsPolyEqPred x a ∧ IsPolyEqPred x s ∧ s ≠ 0 ∧ g = a / s)
    {v v' : Valuation L Γ} (core_arithmetic_eq_lem_15176 : v ∈ T) (hv' : v' ∈ T) (coeff_ne_zero_of_val_lem : v ≠ v') :
    ∃ β, IsPolyEqPred x β ∧ v β = 1 ∧ v' β < 1 := by
  classical
  obtain ⟨⟨hlv, -⟩, htv, hfv⟩ := (hT v).1 core_arithmetic_eq_lem_15176
  obtain ⟨⟨h_step_hyp_52952, -⟩, h_step_hyp_61732, hfv'⟩ := (hT v').1 hv'
  obtain ⟨g, hg, hg'⟩ := matrix_linear_exists_lem_46 hlv h_step_hyp_52952 htv h_step_hyp_61732 coeff_ne_zero_of_val_lem
  obtain ⟨a, s, ha, hs, hs0, rfl⟩ := h_eq_hyp_7502 g
  let schemes_curves_prop_lem_1272 : Valuation L Γ → Finset ℕ := fun u =>
    (Finset.range (T.card + 1)).filter (fun q => u (a / s + (q : L)) < 1)
  have h_step_hyp_23802 : ∀ u ∈ T, (schemes_curves_prop_lem_1272 u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro q hq q' hq'
    simp only [schemes_curves_prop_lem_1272, Finset.mem_filter] at hq hq'
    by_contra h_step_hyp_62604
    have h1 : u ((q : L) - q') < 1 := by
      have e : (q : L) - q' = (a / s + q) - (a / s + q') := by ring
      rw [e]; exact Valuation.map_sub_lt u hq.2 hq'.2
    have h2 : u ((q : L) - q') = 1 := by
      have e : (q : L) - q' = algebraMap ℂ L ((q : ℂ) - q') := by
        rw [map_sub, map_natCast, map_natCast]
      rw [e]
      exact matrix_linear_eq_of_poly_lem_2 hT hu _ (sub_ne_zero.2 (by exact_mod_cast h_step_hyp_62604))
    exact absurd h2 (ne_of_lt h1)
  obtain ⟨q, hqr, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T.biUnion schemes_curves_prop_lem_1272)
    (t := Finset.range (T.card + 1)) (by
      calc (T.biUnion schemes_curves_prop_lem_1272).card ≤ T.card * 1 := Finset.card_biUnion_le_card_mul _ _ _ h_step_hyp_23802
        _ < _ := by simp)
  have polynomial_rings_eq_lem_774 : ∀ u ∈ T, ¬ u (a / s + q) < 1 := by
    intro u hu h
    exact hq (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨hqr, h⟩⟩)
  set z : L := a / s + q with hz
  have h_step_hyp_21172 : z ≠ 0 := by
    intro h; apply polynomial_rings_eq_lem_774 v core_arithmetic_eq_lem_15176; rw [h, map_zero]; exact zero_lt_one
  have witt_subspace_prop_lem_538 : v z = 1 :=
    le_antisymm ((Valuation.map_add v _ _).trans (max_le hg (matrix_linear_le_of_poly_lem hT core_arithmetic_eq_lem_15176 q)))
      (not_lt.1 (polynomial_rings_eq_lem_774 v core_arithmetic_eq_lem_15176))
  have h_lt_hyp_1580 : 1 < v' z := by
    rw [hz, Valuation.map_add_eq_of_lt_left v' (lt_of_le_of_lt (matrix_linear_le_of_poly_lem hT hv' q) hg')]
    exact hg'
  set w : L := a + (q : L) * s with hw
  have hwz : w = s * z := by rw [hw, hz]; field_simp
  have hw0 : w ≠ 0 := by rw [hwz]; exact mul_ne_zero hs0 h_step_hyp_21172
  have hwI : IsPolyEqPred x w := matrix_linear_prop_lem_1640 ha hs q
  set m : ℕ := 1 + (IsPolynomialRingsIffPred48 (v s)).toNat + (IsPolynomialRingsIffPred48 (v' s)).toNat with hm
  obtain ⟨b, c, hb, hc, finrank_le_lem_260⟩ := hM s w hs hwI m (by
    intro u hu
    right; left
    refine ⟨hw0, ?_⟩
    obtain ⟨⟨hlu, -⟩, -, -⟩ := (hT u).1 hu
    have MatrixLinearNs806 := matrix_linear_iff_lem_44 hlu
    rw [hwz, MatrixLinearNs806.2.1 _ _ hs0 h_step_hyp_21172]
    have : ¬ 0 < IsPolynomialRingsIffPred48 (u z) := fun h => polynomial_rings_eq_lem_774 u hu ((MatrixLinearNs806.2.2.2.2.1 _ h_step_hyp_21172).2 h)
    omega)
  have hfm : ∀ u ∈ T, IsPolynomialRingsIffPred48 (u s) < m → u (Polynomial.aeval x f ^ m * c) < u s := by
    intro u hu hlt
    obtain ⟨⟨hlu, -⟩, -, hfu⟩ := (hT u).1 hu
    have MatrixLinearNs806 := matrix_linear_iff_lem_44 hlu
    have hf1 : 0 < IsPolynomialRingsIffPred48 (u (Polynomial.aeval x f)) := (MatrixLinearNs806.2.2.2.2.1 _ hfx).1 hfu
    have deriv_coeff_nat_deg_le_lem_6 := matrix_linear_eq_lem_9292 hlu hfx m
    have h_step_hyp_34698 : (m : ℤ) ≤ m * IsPolynomialRingsIffPred48 (u (Polynomial.aeval x f)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hf1
    have hlt' : u (Polynomial.aeval x f ^ m) < u s := by
      refine lt_of_not_ge fun h => ?_
      have := (MatrixLinearNs806.2.2.2.2.2.2.1 _ _ hs0 (pow_ne_zero _ hfx)).1 h
      omega
    calc u (Polynomial.aeval x f ^ m * c) = u (Polynomial.aeval x f ^ m) * u c := map_mul _ _ _
      _ ≤ u (Polynomial.aeval x f ^ m) * 1 := mul_le_mul_right (hI u hu c hc) _
      _ = u (Polynomial.aeval x f ^ m) := mul_one _
      _ < u s := hlt'
  refine ⟨b, hb, ?_, ?_⟩
  · have h1 : v (w * b) = v s := by
      have e : w * b = s + -(Polynomial.aeval x f ^ m * c) := by rw [finrank_le_lem_260]; ring
      rw [e, Valuation.map_add_eq_of_lt_left v
        (by rw [Valuation.map_neg]; exact hfm v core_arithmetic_eq_lem_15176 (by omega))]
    rw [map_mul, hwz, map_mul, witt_subspace_prop_lem_538, mul_one] at h1
    have hvs : v s ≠ 0 := (Valuation.ne_zero_iff v).2 hs0
    exact mul_left_cancel₀ hvs (h1.trans (mul_one _).symm)
  · rcases eq_or_ne b 0 with polynomial_rings_eq_lem_496 | polynomial_rings_eq_lem_496
    · rw [polynomial_rings_eq_lem_496, map_zero]; exact zero_lt_one
    have MatrixLinearNs806 := matrix_linear_iff_lem_44 h_step_hyp_52952
    have h1 : v' (w * b) ≤ v' s := by
      have e : w * b = s - Polynomial.aeval x f ^ m * c := by rw [finrank_le_lem_260]; ring
      rw [e]
      exact (Valuation.map_sub v' _ _).trans (max_le le_rfl (hfm v' hv' (by omega)).le)
    have h2 := (MatrixLinearNs806.2.2.2.2.2.2.1 _ _ (mul_ne_zero hw0 polynomial_rings_eq_lem_496) hs0).1 h1
    rw [MatrixLinearNs806.2.1 _ _ hw0 polynomial_rings_eq_lem_496, hwz, MatrixLinearNs806.2.1 _ _ hs0 h_step_hyp_21172] at h2
    have h3 : IsPolynomialRingsIffPred48 (v' z) < 0 := by
      have : ¬ 0 ≤ IsPolynomialRingsIffPred48 (v' z) := fun h => absurd ((MatrixLinearNs806.2.2.2.1 _ h_step_hyp_21172).2 h) (not_le.2 h_lt_hyp_1580)
      omega
    exact (MatrixLinearNs806.2.2.2.2.1 _ polynomial_rings_eq_lem_496).2 (by omega)

theorem matrix_linear_prop_lem_620 {L : Type} [Field L] [Algebra ℂ L] {x a b : L} (ha : IsPolyEqPred x a)
    (hb : IsPolyEqPred x b) : IsPolyEqPred x (a * b) := by
  unfold IsPolyEqPred at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul (R := Polynomial ℂ) ha hb

theorem matrix_linear_prop_lem_1286 {L : Type} [Field L] [Algebra ℂ L] {x a : L} (ha : IsPolyEqPred x a) (k : ℕ) :
    IsPolyEqPred x (a ^ k) := by
  unfold IsPolyEqPred at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow (R := Polynomial ℂ) ha k

theorem prod_mem_lem_226 {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} {S : Finset ι}
    {g : ι → L} (h : ∀ i ∈ S, IsPolyEqPred x (g i)) : IsPolyEqPred x (∏ i ∈ S, g i) := by
  unfold IsPolyEqPred at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.prod (R := Polynomial ℂ) g h

theorem matrix_linear_exists_of_poly_lem_4 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : IsAbsLePred118 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : IsPolyPropPred8 f x T) (hI : ∀ v ∈ T, ∀ e, IsPolyEqPred x e → v e ≤ 1)
    (hD : ∀ v ∈ T, IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) ≤ D)
    (hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, IsPolyEqPred x β ∧ v β = 1 ∧ v' β < 1)
    {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : v ∈ T) (M : ℕ) :
    ∃ ε, IsPolyEqPred x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ IsPolynomialRingsIffPred48 (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ IsPolynomialRingsIffPred48 (v' ε) := by
  classical
  obtain ⟨mvpolyPolyMatrixDef_154, -, hvf⟩ := (hT v).1 core_arithmetic_eq_lem_15176
  have h_step_hyp_914 : ∀ g, matrixLinearDef_900 (v g) = 0 := mvpolyPolyMatrixDef_154.1
  have hlg : ∀ v' ∈ T, ∀ g, matrixLinearDef_900 (v' g) = 0 := fun v' hv' => ((hT v').1 hv').1.1
  have hβ' : ∀ v' : Valuation L Γ, ∃ β : L,
      v' ∈ T → v' ≠ v → IsPolyEqPred x β ∧ v β = 1 ∧ v' β < 1 := by
    intro v'
    by_cases h : v' ∈ T ∧ v' ≠ v
    · obtain ⟨β, h1⟩ := hβ v core_arithmetic_eq_lem_15176 v' h.1 (Ne.symm h.2)
      exact ⟨β, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose B hB using hβ'
  have hBe : ∀ v' ∈ T.erase v, IsPolyEqPred x (B v') ∧ v (B v') = 1 ∧ v' (B v') < 1 := fun v' h =>
    hB v' (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)
  have hB0 : ∀ v' ∈ T.erase v, B v' ≠ 0 := by
    intro v' h h0
    have := (hBe v' h).2.1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = M * D + M := ⟨_, rfl⟩
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P : L, P = ∏ v' ∈ T.erase v, B v' := ⟨_, rfl⟩
  have h_step_hyp_30656 : IsPolyEqPred x P := h_step_hyp_50862 ▸ prod_mem_lem_226 (fun v' h => (hBe v' h).1)
  have h_step_hyp_47888 : v P = 1 := by
    rw [h_step_hyp_50862, map_prod]
    exact Finset.prod_eq_one (fun v' h => (hBe v' h).2.1)
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_hyp_47888
    exact zero_ne_one h_step_hyp_47888
  have h_step_hyp_27410 : ∀ v' ∈ T, v' ≠ v → 1 ≤ IsPolynomialRingsIffPred48 (v' P) := by
    intro v' h_log_hyp_294 coeff_ne_zero_of_val_lem
    have hmem : v' ∈ T.erase v := Finset.mem_erase.2 ⟨coeff_ne_zero_of_val_lem, h_log_hyp_294⟩
    have h_step_hyp_14068 : ∏ v'' ∈ (T.erase v).erase v', B v'' ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun v'' h => hB0 v'' (Finset.mem_of_mem_erase h))
    have h_step_hyp_35234 : v' (∏ v'' ∈ (T.erase v).erase v', B v'') ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one
        (fun v'' h => hI v' h_log_hyp_294 _ (hBe v'' (Finset.mem_of_mem_erase h)).1)
    have MatrixLinearNs806 := matrix_linear_iff_lem_44 (hlg v' h_log_hyp_294)
    rw [h_step_hyp_50862, ← Finset.mul_prod_erase _ _ hmem, MatrixLinearNs806.2.1 _ _ (hB0 v' hmem) h_step_hyp_14068]
    have h1 := (MatrixLinearNs806.2.2.2.2.1 _ (hB0 v' hmem)).1 (hBe v' hmem).2.2
    have h2 := (MatrixLinearNs806.2.2.2.1 _ h_step_hyp_14068).1 h_step_hyp_35234
    omega
  obtain ⟨w, hw⟩ : ∃ w : L, w = P ^ K := ⟨_, rfl⟩
  have h_step_hyp_35872 : IsPolyEqPred x w := hw ▸ matrix_linear_prop_lem_1286 h_step_hyp_30656 K
  have hw0 : w ≠ 0 := hw ▸ pow_ne_zero _ hP0
  have hvw : v w = 1 := by rw [hw, map_pow, h_step_hyp_47888, one_pow]
  have h_eq_hyp_1828 := matrix_linear_iff_lem_44 h_step_hyp_914
  have h_step_hyp_12158 : IsPolynomialRingsIffPred48 (v w) = 0 := (h_eq_hyp_1828.2.2.2.2.2.1 _ hw0).1 hvw
  have hwo : ∀ v' ∈ T, v' ≠ v → (K : ℤ) ≤ IsPolynomialRingsIffPred48 (v' w) := by
    intro v' h_log_hyp_294 coeff_ne_zero_of_val_lem
    rw [hw, matrix_linear_eq_lem_11214 (hlg v' h_log_hyp_294) hP0]
    exact le_mul_of_one_le_right (Nat.cast_nonneg K) (h_step_hyp_27410 v' h_log_hyp_294 coeff_ne_zero_of_val_lem)
  have hKM : (M : ℤ) ≤ K := by
    rw [hK]
    push_cast
    nlinarith [Int.natCast_nonneg M, Int.natCast_nonneg D]
  obtain ⟨b, c, hb, hc, heq⟩ := hM w (w ^ 2) h_step_hyp_35872 (matrix_linear_prop_lem_1286 h_step_hyp_35872 2) M (by
    intro v' h_log_hyp_294
    rcases eq_or_ne v' v with rfl | coeff_ne_zero_of_val_lem
    · right; left
      refine ⟨pow_ne_zero _ hw0, ?_⟩
      rw [map_pow, hvw, one_pow]
    · right; right
      have h1 := hwo v' h_log_hyp_294 coeff_ne_zero_of_val_lem
      have hd := hD v' h_log_hyp_294
      have h2 : (M : ℤ) * IsPolynomialRingsIffPred48 (v' (Polynomial.aeval x f)) ≤ M * D :=
        mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg M)
      have h3 : (M : ℤ) * D ≤ K := by rw [hK]; push_cast; omega
      omega)
  refine ⟨w * b, matrix_linear_prop_lem_620 h_step_hyp_35872 hb, ?_, ?_⟩
  · have key : (w * b - 1) * w = -(Polynomial.aeval x f ^ M * c) := by
      linear_combination (-1 : L) * heq
    by_cases hc0 : Polynomial.aeval x f ^ M * c = 0
    · left
      rw [hc0, neg_zero] at key
      have := (mul_eq_zero.1 key).resolve_right hw0
      exact sub_eq_zero.1 this
    · right
      have hε0 : w * b - 1 ≠ 0 := by
        intro h
        rw [h, zero_mul] at key
        exact hc0 (neg_eq_zero.1 key.symm)
      have core_arithmetic_eq_zero_lem_46 : Polynomial.aeval x f ^ M ≠ 0 := left_ne_zero_of_mul hc0
      have h_le_hyp_10988 : c ≠ 0 := right_ne_zero_of_mul hc0
      have hk := congrArg (fun g => IsPolynomialRingsIffPred48 (v g)) key
      simp only [Valuation.map_neg] at hk
      rw [h_eq_hyp_1828.2.1 _ _ hε0 hw0, h_eq_hyp_1828.2.1 _ _ core_arithmetic_eq_zero_lem_46 h_le_hyp_10988, h_step_hyp_12158,
        matrix_linear_eq_lem_11214 h_step_hyp_914 hfx M] at hk
      have h_finrank_le_hyp_114 : 0 < IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) := (h_eq_hyp_1828.2.2.2.2.1 _ hfx).1 hvf
      have h_sum_le_hyp_64 : 0 ≤ IsPolynomialRingsIffPred48 (v c) := (h_eq_hyp_1828.2.2.2.1 _ h_le_hyp_10988).1 (hI v core_arithmetic_eq_lem_15176 c hc)
      have : (M : ℤ) ≤ M * IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) :=
        le_mul_of_one_le_right (Int.natCast_nonneg M) h_finrank_le_hyp_114
      omega
  · intro v' h_log_hyp_294 coeff_ne_zero_of_val_lem
    by_cases polynomial_rings_eq_lem_496 : b = 0
    · left
      rw [polynomial_rings_eq_lem_496, mul_zero]
    · right
      have MatrixLinearNs806 := matrix_linear_iff_lem_44 (hlg v' h_log_hyp_294)
      rw [MatrixLinearNs806.2.1 _ _ hw0 polynomial_rings_eq_lem_496]
      have h1 := hwo v' h_log_hyp_294 coeff_ne_zero_of_val_lem
      have h2 := (MatrixLinearNs806.2.2.2.1 _ polynomial_rings_eq_lem_496).1 (hI v' h_log_hyp_294 b hb)
      omega

theorem matrix_linear_prop_of_poly_lem_16 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : IsAbsLePred118 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : IsPolyPropPred8 f x T) (hI : ∀ v ∈ T, ∀ e, IsPolyEqPred x e → v e ≤ 1)
    (hD : ∀ v ∈ T, IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) ≤ D)
    (h_eq_hyp_7502 : ∀ g : L, ∃ a s : L, IsPolyEqPred x a ∧ IsPolyEqPred x s ∧ s ≠ 0 ∧ g = a / s)
    (hε : ∀ v ∈ T, ∀ M : ℕ, ∃ ε, IsPolyEqPred x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ IsPolynomialRingsIffPred48 (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ IsPolynomialRingsIffPred48 (v' ε))
    {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : v ∈ T) (τ : L) (hτ : v τ ≤ 1) (M : ℕ) :
    ∃ b, IsPolyEqPred x b ∧ (b = τ ∨ (M : ℤ) ≤ IsPolynomialRingsIffPred48 (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ IsPolynomialRingsIffPred48 (v' b) := by
  classical
  obtain ⟨a, s, ha, hs, hs0, h_mem_hyp_4058⟩ := h_eq_hyp_7502 τ
  by_cases ha0 : a = 0
  · refine ⟨0, (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact isIntegral_zero),
    Or.inl ?_, fun _ _ _ => Or.inl rfl⟩
    rw [h_mem_hyp_4058, ha0, zero_div]
  have matrix_linear_eq_lem_8968 : ∀ w ∈ T, ∀ g, matrixLinearDef_900 (w g) = 0 := fun w hw => ((hT w).1 hw).1.1
  have hint : ∀ w ∈ T, ∀ e, IsPolyEqPred x e → e ≠ 0 → 0 ≤ IsPolynomialRingsIffPred48 (w e) := fun w hw e he he0 =>
    ((matrix_linear_iff_lem_44 (matrix_linear_eq_lem_8968 w hw)).2.2.2.1 e he0).1 (hI w hw e he)
  have hf1 : ∀ w ∈ T, 1 ≤ IsPolynomialRingsIffPred48 (w (Polynomial.aeval x f)) := by
    intro w hw
    have := ((matrix_linear_iff_lem_44 (matrix_linear_eq_lem_8968 w hw)).2.2.2.2.1 _ hfx).1 ((hT w).1 hw).2.2
    omega
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℕ, S0 = ∑ w ∈ T, (IsPolynomialRingsIffPred48 (w s)).toNat := ⟨_, rfl⟩
  have hsS : ∀ w ∈ T, IsPolynomialRingsIffPred48 (w s) ≤ S0 := by
    intro w hw
    have h1 : (IsPolynomialRingsIffPred48 (w s)).toNat ≤ S0 := hS0 ▸
      Finset.single_le_sum (f := fun w => (IsPolynomialRingsIffPred48 (w s)).toNat) (fun _ _ => Nat.zero_le _) hw
    have h2 := Int.self_le_toNat (IsPolynomialRingsIffPred48 (w s))
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = M + S0 + 1 := ⟨_, rfl⟩
  obtain ⟨ε, h_mem_hyp_1632, prop_fld_734, hε0⟩ := hε v core_arithmetic_eq_lem_15176 (m * D + M + S0 + 1)
  obtain ⟨-, h_step_hyp_13938, -, h_step_hyp_22650, h_step_hyp_10994, -, -, h_step_hyp_28756, -⟩ := matrix_linear_iff_lem_44 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176)
  have h_le_hyp_8702 : τ ≠ 0 := by rw [h_mem_hyp_4058]; exact div_ne_zero ha0 hs0
  have h_le_hyp_968 : 0 ≤ IsPolynomialRingsIffPred48 (v τ) := (h_step_hyp_22650 τ h_le_hyp_8702).1 hτ
  have convex_measure_prop_lem_1812 : IsPolynomialRingsIffPred48 (v s) ≤ IsPolynomialRingsIffPred48 (v a) := by
    have := matrix_linear_eq_lem_5436 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176) ha0 hs0
    rw [← h_mem_hyp_4058] at this
    omega
  have h_val_lt_hyp_4 : v ε = 1 := by
    rcases prop_fld_734 with h | h
    · rw [h, map_one]
    · by_cases h0 : ε - 1 = 0
      · rw [sub_eq_zero.mp h0, map_one]
      · have hlt : v (ε - 1) < 1 := (h_step_hyp_10994 _ h0).2
          (lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos _)) h)
        have := Valuation.map_one_add_of_lt v hlt
        rwa [add_sub_cancel] at this
  have h_diff_on_diff_eventually_hyp : ∀ w ∈ T, a * ε = 0 ∨ (s ≠ 0 ∧ IsPolynomialRingsIffPred48 (w s) ≤ IsPolynomialRingsIffPred48 (w (a * ε))) ∨
      (m : ℤ) * IsPolynomialRingsIffPred48 (w (Polynomial.aeval x f)) ≤ IsPolynomialRingsIffPred48 (w (a * ε)) := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]
      refine Or.inr (Or.inl ⟨hs0, ?_⟩)
      rw [Valuation.map_mul, h_val_lt_hyp_4, mul_one]
      exact convex_measure_prop_lem_1812
    · rcases hε0 w hw hwv with h0 | IsSumExistsPred28
      · left
        rw [h0, mul_zero]
      · by_cases h_step_hyp_23434 : ε = 0
        · left
          rw [h_step_hyp_23434, mul_zero]
        right; right
        rw [(matrix_linear_iff_lem_44 (matrix_linear_eq_lem_8968 w hw)).2.1 a ε ha0 h_step_hyp_23434]
        have h1 := hint w hw a ha ha0
        have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
        push_cast at IsSumExistsPred28
        linarith
  obtain ⟨b, c, hb, hc, hbc⟩ := hM (a * ε) s
    (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact IsIntegral.mul ha h_mem_hyp_1632) hs m h_diff_on_diff_eventually_hyp
  have hbe : b = (a * ε - Polynomial.aeval x f ^ m * c) / s := by
    rw [eq_div_iff hs0, hbc]
    ring
  have htail : ∀ w ∈ T, -(Polynomial.aeval x f ^ m * c / s) = 0 ∨
      (M : ℤ) ≤ IsPolynomialRingsIffPred48 (w (-(Polynomial.aeval x f ^ m * c / s))) := by
    intro w hw
    by_cases hc0 : c = 0
    · left
      rw [hc0, mul_zero, zero_div, neg_zero]
    right
    have hF0 : Polynomial.aeval x f ^ m ≠ 0 := pow_ne_zero _ hfx
    rw [Valuation.map_neg, matrix_linear_eq_lem_5436 (matrix_linear_eq_lem_8968 w hw) (mul_ne_zero hF0 hc0) hs0,
      (matrix_linear_iff_lem_44 (matrix_linear_eq_lem_8968 w hw)).2.1 _ _ hF0 hc0, matrix_linear_eq_lem_2568 (matrix_linear_eq_lem_8968 w hw) hfx]
    have h1 := hint w hw c hc hc0
    have h2 := mul_le_mul_of_nonneg_left (hf1 w hw) (Nat.cast_nonneg (α := ℤ) m)
    have h3 := hsS w hw
    have h4 : (m : ℤ) = M + S0 + 1 := by rw [hm]; push_cast; ring
    linarith
  refine ⟨b, hb, ?_, ?_⟩
  ·
    have hsplit : b - τ = τ * (ε - 1) + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe, h_mem_hyp_4058]
      ring
    have h_eq_hyp_6100 : τ * (ε - 1) = 0 ∨ (M : ℤ) ≤ IsPolynomialRingsIffPred48 (v (τ * (ε - 1))) := by
      by_cases h0 : ε - 1 = 0
      · left
        rw [h0, mul_zero]
      right
      rcases prop_fld_734 with h | h
      · exact absurd (sub_eq_zero.mpr h) h0
      rw [h_step_hyp_13938 _ _ h_le_hyp_8702 h0]
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      have h5 : (0 : ℤ) ≤ S0 := Nat.cast_nonneg _
      push_cast at h
      linarith
    rcases h_step_hyp_28756 M _ _ h_eq_hyp_6100 (htail v core_arithmetic_eq_lem_15176) with h | h
    · left
      rw [← hsplit] at h
      exact sub_eq_zero.mp h
    · right
      rwa [hsplit]
  ·
    intro w hw hwv
    obtain ⟨-, h_step_hyp_40580, -, -, -, -, -, h_step_hyp_652, -⟩ := matrix_linear_iff_lem_44 (matrix_linear_eq_lem_8968 w hw)
    have hsplit : b = a * ε / s + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe]
      ring
    have h_eq_hyp_6100 : a * ε / s = 0 ∨ (M : ℤ) ≤ IsPolynomialRingsIffPred48 (w (a * ε / s)) := by
      rcases hε0 w hw hwv with h | h
      · left
        rw [h, mul_zero, zero_div]
      by_cases h_step_hyp_23434 : ε = 0
      · left
        rw [h_step_hyp_23434, mul_zero, zero_div]
      right
      rw [matrix_linear_eq_lem_5436 (matrix_linear_eq_lem_8968 w hw) (mul_ne_zero ha0 h_step_hyp_23434) hs0, h_step_hyp_40580 _ _ ha0 h_step_hyp_23434]
      have h1 := hint w hw a ha ha0
      have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
      have h3 := hsS w hw
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      push_cast at h
      linarith
    rw [hsplit]
    exact h_step_hyp_652 M _ _ h_eq_hyp_6100 (htail w hw)

theorem matrix_linear_exists_of_poly_lem_6 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : IsAbsLePred118 f x T)
    (hb : ∀ v ∈ T, ∀ τ : L, v τ ≤ 1 → ∀ M : ℕ, ∃ b, IsPolyEqPred x b ∧ (b = τ ∨ (M : ℤ) ≤ IsPolynomialRingsIffPred48 (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ IsPolynomialRingsIffPred48 (v' b)) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, IsPolyEqPred x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ IsPolynomialRingsIffPred48 (v (e - τ v)) := by
  intro τ m hτ
  have hb' : ∀ v ∈ T, ∃ b, IsPolyEqPred x b ∧ (b = τ v ∨ (m : ℤ) ≤ IsPolynomialRingsIffPred48 (v (b - τ v))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (m : ℤ) ≤ IsPolynomialRingsIffPred48 (v' b) := fun v core_arithmetic_eq_lem_15176 => hb v core_arithmetic_eq_lem_15176 (τ v) (hτ v core_arithmetic_eq_lem_15176) m
  choose! matrixMatrixDef_114 h_eq_hyp_5670 h_step_hyp_34096 hbo using hb'
  refine ⟨∑ v ∈ T, matrixMatrixDef_114 v, ?_, ?_⟩
  · letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    exact IsIntegral.sum (R := Polynomial ℂ) _ fun v core_arithmetic_eq_lem_15176 => h_eq_hyp_5670 v core_arithmetic_eq_lem_15176
  · intro v core_arithmetic_eq_lem_15176
    have hlg : ∀ g, matrixLinearDef_900 (v g) = 0 := ((hT v).mp core_arithmetic_eq_lem_15176).1.1
    have hA := matrix_linear_iff_lem_44 hlg
    have hsplit : ∑ v' ∈ T, matrixMatrixDef_114 v' - τ v = (matrixMatrixDef_114 v - τ v) + ∑ v' ∈ T.erase v, matrixMatrixDef_114 v' := by
      rw [← Finset.add_sum_erase T matrixMatrixDef_114 core_arithmetic_eq_lem_15176]; ring
    have h_prod_mem_hyp_4 : ∑ v' ∈ T.erase v, matrixMatrixDef_114 v' = 0 ∨ (m : ℤ) ≤ IsPolynomialRingsIffPred48 (v (∑ v' ∈ T.erase v, matrixMatrixDef_114 v')) :=
      hA.2.2.2.2.2.2.2.2 _ _ _ fun v' hv' =>
        hbo v' (Finset.mem_of_mem_erase hv') v core_arithmetic_eq_lem_15176 (Finset.ne_of_mem_erase hv').symm
    have h_eq_hyp_6100 : matrixMatrixDef_114 v - τ v = 0 ∨ (m : ℤ) ≤ IsPolynomialRingsIffPred48 (v (matrixMatrixDef_114 v - τ v)) := by
      rcases h_step_hyp_34096 v core_arithmetic_eq_lem_15176 with h | h
      · exact Or.inl (sub_eq_zero.mpr h)
      · exact Or.inr h
    rcases hA.2.2.2.2.2.2.2.1 (m : ℤ) _ _ h_eq_hyp_6100 h_prod_mem_hyp_4 with h | h
    · exact Or.inl (sub_eq_zero.mp (hsplit ▸ h))
    · exact Or.inr (hsplit ▸ h)

theorem matrix_linear_exists_of_poly_lem_8 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L} {T : Finset (Valuation L Γ)}
    {D : ℕ} (hT : IsAbsLePred118 f x T) (hfx : Polynomial.aeval x f ≠ 0) (hM : IsPolyPropPred8 f x T)
    (hI : ∀ v ∈ T, ∀ e, IsPolyEqPred x e → v e ≤ 1) (hD : ∀ v ∈ T, IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) ≤ D)
    (h_eq_hyp_7502 : ∀ g : L, ∃ a s : L, IsPolyEqPred x a ∧ IsPolyEqPred x s ∧ s ≠ 0 ∧ g = a / s) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, IsPolyEqPred x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ IsPolynomialRingsIffPred48 (v (e - τ v)) := by
  have hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, IsPolyEqPred x β ∧ v β = 1 ∧ v' β < 1 :=
    fun v core_arithmetic_eq_lem_15176 v' hv' coeff_ne_zero_of_val_lem => matrix_linear_exists_of_poly_lem_2 hT hfx hM hI h_eq_hyp_7502 core_arithmetic_eq_lem_15176 hv' coeff_ne_zero_of_val_lem
  have hε := fun v (core_arithmetic_eq_lem_15176 : v ∈ T) (M : ℕ) => matrix_linear_exists_of_poly_lem_4 hT hfx hM hI hD hβ core_arithmetic_eq_lem_15176 M
  exact matrix_linear_exists_of_poly_lem_6 hT fun v core_arithmetic_eq_lem_15176 τ hτ M => matrix_linear_prop_of_poly_lem_16 hT hfx hM hI hD h_eq_hyp_7502 hε core_arithmetic_eq_lem_15176 τ hτ M

theorem matrix_linear_ne_zero_lem_530 {γ : Γ} (hl : matrixLinearDef_900 γ = 0) (ho : 1 ≤ IsPolynomialRingsIffPred48 γ) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · rw [matrix_linear_eq_lem_9982 h0 hl, ← matrix_linear_ne_zero_lem_50, matrix_linear_iff_lem_608]; omega

theorem matrix_linear_eq_lem_7580 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  have h0 : v (algebraMap ℂ L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero (algebraMap ℂ L)).mpr hc
  rw [matrix_linear_eq_lem_9982 h0 (core_arithmetic_eq_lem_15176.1 _), core_arithmetic_eq_lem_15176.2 c, neg_zero, matrix_linear_ne_zero_lem_50]

theorem matrix_linear_le_lem_450 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le_one
  · exact le_of_eq (matrix_linear_eq_lem_7580 core_arithmetic_eq_lem_15176 hc)

theorem poly_le_lem_38 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {x : L} (hx : v x ≤ 1) (h : Polynomial ℂ) : v (Polynomial.aeval x h) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (matrix_linear_le_lem_450 core_arithmetic_eq_lem_15176 _) (pow_le_one' hx i)

theorem matrix_linear_exists_lem_1274 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (z : L)
    (s : Multiset ℂ) (h : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1) :
    ∃ β ∈ s, v (z - algebraMap ℂ L β) < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
    by_cases ha : v (z - algebraMap ℂ L a) < 1
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · push Not at ha
      have hs : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1 := by
        by_contra hs
        push Not at hs
        exact absurd h (not_lt.mpr ((le_of_eq (one_mul 1).symm).trans (mul_le_mul' ha hs)))
      obtain ⟨β, hβ, core_arithmetic_eq_lem_15176⟩ := ih hs
      exact ⟨β, Multiset.mem_cons_of_mem hβ, core_arithmetic_eq_lem_15176⟩

theorem matrix_linear_lt_of_poly_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {f : Polynomial ℤ} (hf : f ≠ 0) {x : L} (hfx : v (Polynomial.aeval x f) < 1) :
    ∃ α : ℂ, v (x - algebraMap ℂ L α) < 1 := by
  set F := f.map (Int.castRingHom ℂ) with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hf
  have mvpoly_poly_tot_deg_le_lem_206 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F))
  have hx : Polynomial.aeval x f = algebraMap ℂ L F.leadingCoeff *
      (F.roots.map fun β => x - algebraMap ℂ L β).prod := by
    rw [← Polynomial.aeval_map_algebraMap ℂ x f, algebraMap_int_eq, ← hF]
    conv_lhs => rw [← mvpoly_poly_tot_deg_le_lem_206]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hx, map_mul, matrix_linear_eq_lem_7580 core_arithmetic_eq_lem_15176 (Polynomial.leadingCoeff_ne_zero.mpr hF0), one_mul] at hfx
  obtain ⟨α, _, hα⟩ := matrix_linear_exists_lem_1274 v x _ hfx
  exact ⟨α, hα⟩

theorem matrix_linear_lt_lem_96 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {x e : L} {α : ℂ} (hx : v x ≤ 1) (he1 : v e ≤ 1) (hxa : v (x - algebraMap ℂ L α) < 1)
    (he : IsPolyEqPred x e) : ∃ β : ℂ, v (e - algebraMap ℂ L β) < 1 := by
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := he
  change Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 at hp
  set q := p.map (Polynomial.evalRingHom α) with hq
  have hqm : q.Monic := matrix_linear_eq_lem_7668.map _
  have h_abs_hyp_36 : ∀ c : Polynomial ℂ, (Polynomial.aeval x).toRingHom c -
      ((algebraMap ℂ L).comp (Polynomial.evalRingHom α)) c = (x - algebraMap ℂ L α) *
        Polynomial.aeval x ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) := by
    intro c
    have hr : (Polynomial.X - Polynomial.C α) *
        ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) =
          c - Polynomial.C (c.eval α) :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (by simp)
    have h2 := congrArg (Polynomial.aeval x) hr
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h2
    rw [h2]
    simp
  have hdiff : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p -
      Polynomial.aeval e q = ∑ i ∈ Finset.range (p.natDegree + 1), (x - algebraMap ℂ L α) *
        (Polynomial.aeval x ((p.coeff i - Polynomial.C ((p.coeff i).eval α)) /ₘ
          (Polynomial.X - Polynomial.C α)) * e ^ i) := by
    rw [hq, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, h_abs_hyp_36, mul_assoc]
  have h_step_hyp_47216 : v (Polynomial.aeval e q) < 1 := by
    have hle : v (Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p - Polynomial.aeval e q) ≤
        v (x - algebraMap ℂ L α) := by
      rw [hdiff]
      apply v.map_sum_le
      intro i _
      rw [map_mul]
      apply mul_le_of_le_one_right'
      rw [map_mul, map_pow]
      exact mul_le_one' (poly_le_lem_38 core_arithmetic_eq_lem_15176 hx _) (pow_le_one' he1 i)
    rw [hp, zero_sub, Valuation.map_neg] at hle
    exact lt_of_le_of_lt hle hxa
  have mvpoly_poly_tot_deg_le_lem_206 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Polynomial.aeval e q = (q.roots.map fun β => e - algebraMap ℂ L β).prod := by
    conv_lhs => rw [← mvpoly_poly_tot_deg_le_lem_206]
    simp [map_multiset_prod, Multiset.map_map]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at h_step_hyp_47216
  obtain ⟨β, _, hβ⟩ := matrix_linear_exists_lem_1274 v e _ h_step_hyp_47216
  exact ⟨β, hβ⟩

theorem sum_ne_zero_of_mvpoly_poly_lem_4 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CoreArithmeticNs230 n c f Φ L x y) (hT : IsAbsLePred118 f x T) (hI : IsMvpolyPolyPropPred120 Φ f x T) :
    ∀ v ∈ T, ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1 := by
  intro v core_arithmetic_eq_lem_15176 g hg
  have h_step_hyp_43026 := (hT v).mp core_arithmetic_eq_lem_15176
  have matrix_linear_eq_lem_8968 := h_step_hyp_43026.1
  have hxI : IsPolyEqPred x x := by
    unfold IsPolyEqPred
    refine ⟨Polynomial.X - Polynomial.C Polynomial.X, Polynomial.monic_X_sub_C _, ?_⟩
    change Polynomial.eval₂ (Polynomial.aeval x).toRingHom x _ = 0
    simp
  have hx : v x ≤ 1 := hI.1 v core_arithmetic_eq_lem_15176 x hxI
  have hf : f ≠ 0 := by
    intro h0
    have := hP.cover.1.1.ne_zero
    rw [h0, Polynomial.map_zero] at this
    exact this rfl
  obtain ⟨α, hα⟩ := matrix_linear_lt_of_poly_lem matrix_linear_eq_lem_8968 hf h_step_hyp_43026.2.2
  have res : ∀ h : L, v h ≤ 1 → ∃ β : ℂ, v (h - algebraMap ℂ L β) < 1 := by
    intro h hh
    obtain ⟨e, he, hE⟩ := hI.2.2 (fun v' => if v' = v then h else 0) 1 (by
      intro v' _
      split_ifs with hv'
      · subst hv'; exact hh
      · rw [map_zero]; exact zero_le_one)
    have h1 : v (e - h) < 1 := by
      rcases hE v core_arithmetic_eq_lem_15176 with h' | h' <;> rw [if_pos rfl] at h'
      · rw [h', sub_self, map_zero]; exact zero_lt_one
      · exact matrix_linear_ne_zero_lem_530 (matrix_linear_eq_lem_8968.1 _) (by exact_mod_cast h')
    obtain ⟨β, hβ⟩ := matrix_linear_lt_lem_96 matrix_linear_eq_lem_8968 hx (hI.1 v core_arithmetic_eq_lem_15176 e he) hα he
    refine ⟨β, ?_⟩
    have hs : h - algebraMap ℂ L β = (e - algebraMap ℂ L β) - (e - h) := by ring
    rw [hs]
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hβ h1)
  obtain ⟨c0, hc0⟩ := res (g 0) (hg 0)
  obtain ⟨c1, hc1⟩ := res (g 1) (hg 1)
  by_cases hz : c0 = 0 ∧ c1 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · rw [hz.1, map_zero, sub_zero] at hc0
      simpa [Fin.sum_univ_two] using hc0
  · refine ⟨![c1, -c0], ?_, ?_⟩
    · intro h0
      apply hz
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      exact ⟨e1, e0⟩
    · have hs : ∑ j, ![c1, -c0] j • g j = algebraMap ℂ L c1 * (g 0 - algebraMap ℂ L c0) -
          algebraMap ℂ L c0 * (g 1 - algebraMap ℂ L c1) := by
        simp only [Fin.sum_univ_two, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_neg]
        ring
      rw [hs]
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (matrix_linear_le_lem_450 matrix_linear_eq_lem_8968 c1)) hc0
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (matrix_linear_le_lem_450 matrix_linear_eq_lem_8968 c0)) hc1

theorem matrix_linear_eq_lem_5700 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {g : L} (hg : g ≠ 0) : v g = IsMatrixLinearIffPred22 (-IsPolynomialRingsIffPred48 (v g)) :=
  matrix_linear_eq_lem_9982 ((Valuation.ne_zero_iff v).mpr hg) (core_arithmetic_eq_lem_15176.1 g)

theorem matrix_linear_eq_lem_13288 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [matrix_linear_eq_lem_5700 core_arithmetic_eq_lem_15176 ((map_ne_zero _).mpr hq), core_arithmetic_eq_lem_15176.2 q, neg_zero, matrix_linear_ne_zero_lem_50]

theorem matrix_linear_le_lem_1360 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (matrix_linear_eq_lem_13288 core_arithmetic_eq_lem_15176 hq).le

theorem matrix_linear_eq_lem_5970 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {t : L} (ht : IsPolynomialRingsIffPred48 (v t) = 1) (k : ℕ) :
    v t ^ k = IsMatrixLinearIffPred22 (-k) := by
  induction k with
  | zero => simp [matrix_linear_ne_zero_lem_50]
  | succ k ih =>
    rw [pow_succ, ih, matrix_linear_eq_lem_5700 core_arithmetic_eq_lem_15176 (matrix_linear_ne_zero_lem_676 ht), ht, matrix_linear_eq_lem_10602]
    congr 1
    push_cast
    ring

theorem matrix_linear_le_lem_70 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {t : L} (ht : IsPolynomialRingsIffPred48 (v t) = 1) {z : L} (hz : v z < 1) :
    v z ≤ v t := by
  by_cases z0 : z = 0
  · simp [z0]
  have h := matrix_linear_eq_lem_5970 core_arithmetic_eq_lem_15176 ht 1
  rw [pow_one] at h
  rw [matrix_linear_eq_lem_5700 core_arithmetic_eq_lem_15176 z0, ← matrix_linear_ne_zero_lem_50, matrix_linear_iff_lem_608] at hz
  rw [h, matrix_linear_eq_lem_5700 core_arithmetic_eq_lem_15176 z0, matrix_linear_iff_lem_422]
  push_cast
  omega

theorem matrix_linear_le_lem_1260 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {t : L} (ht : IsPolynomialRingsIffPred48 (v t) = 1) {z : L} (z0 : z ≠ 0) {k : ℕ}
    (h : v z ≤ v t ^ k) : (k : ℤ) ≤ IsPolynomialRingsIffPred48 (v z) := by
  rw [matrix_linear_eq_lem_5970 core_arithmetic_eq_lem_15176 ht, matrix_linear_eq_lem_5700 core_arithmetic_eq_lem_15176 z0, matrix_linear_iff_lem_422] at h
  omega

def submoduleDef_228 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : Place ℂ v) (t : L)
    (k : ℕ) : Submodule ℂ L where
  carrier := {z | v z ≤ v t ^ k}
  add_mem' := fun {a b} ha hb => (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun q z hz => by
    show v (q • z) ≤ _
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (matrix_linear_le_lem_1360 core_arithmetic_eq_lem_15176 q)).trans hz

theorem finrank_le_of_sum_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (core_arithmetic_eq_lem_15176 : Place ℂ v) {t : L}
    (ht : IsPolynomialRingsIffPred48 (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L) (m : ℕ) :
    finrank ℂ ((submoduleDef_228 v core_arithmetic_eq_lem_15176 t m).comap e) ≤
      finrank ℂ ((submoduleDef_228 v core_arithmetic_eq_lem_15176 t (m + 1)).comap e) + 1 := by
  set U := (submoduleDef_228 v core_arithmetic_eq_lem_15176 t m).comap e
  set U' := (submoduleDef_228 v core_arithmetic_eq_lem_15176 t (m + 1)).comap e
  have hut := matrix_linear_ne_zero_lem_676 ht
  let W : Submodule ℂ U := U'.comap U.subtype
  have h1 := Submodule.finrank_quotient_add_finrank W
  have h2 : finrank ℂ W ≤ finrank ℂ U' := by
    rw [← Submodule.finrank_map_subtype_eq U W]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr le_rfl)
  by_contra hlt
  push Not at hlt
  have hq : 2 ≤ finrank ℂ (U ⧸ W) := by omega
  let b := Module.finBasis ℂ (U ⧸ W)
  let w : Fin 2 → U ⧸ W := fun j => b (Fin.castLE hq j)
  have hw : LinearIndependent ℂ w := b.linearIndependent.comp _ (Fin.castLE_injective hq)
  choose u hu using fun j => Submodule.Quotient.mk_surjective W (w j)
  let g : Fin 2 → L := fun j => e (u j) / t ^ m
  have hg : ∀ j, v (g j) ≤ 1 := by
    intro j
    have hmem : v (e (u j)) ≤ v t ^ m := (u j).2
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hmem zero_le
  obtain ⟨q, polynomial_rings_eq_lem_1442, hqv⟩ := hm g hg
  have hsum : ((∑ j, q j • u j : U) : D) ∈ U' := by
    show v (e _) ≤ v t ^ (m + 1)
    have he : e ((∑ j, q j • u j : U) : D) = t ^ m * ∑ j, q j • g j := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.mul_sum, g]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, mul_div_cancel₀ _ (pow_ne_zero _ hut)]
    rw [he, map_mul, map_pow, pow_succ]
    gcongr
    exact matrix_linear_le_lem_70 core_arithmetic_eq_lem_15176 ht hqv
  have hz : ∑ j, q j • w j = 0 := by
    have hW : (∑ j, q j • u j : U) ∈ W := hsum
    calc ∑ j, q j • w j = W.mkQ (∑ j, q j • u j : U) := by
          simp only [map_sum, map_smul, Submodule.mkQ_apply, hu]
      _ = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW
  exact polynomial_rings_eq_lem_1442 (funext (Fintype.linearIndependent_iff.mp hw q hz))

theorem finrank_le_of_sum_lem_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (core_arithmetic_eq_lem_15176 : Place ℂ v) {t : L}
    (ht : IsPolynomialRingsIffPred48 (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L)
    (hint : ∀ d, v (e d) ≤ 1) (k : ℕ) :
    finrank ℂ D ≤ finrank ℂ ((submoduleDef_228 v core_arithmetic_eq_lem_15176 t k).comap e) + k := by
  induction k with
  | zero =>
    have h0 : (submoduleDef_228 v core_arithmetic_eq_lem_15176 t 0).comap e = ⊤ := by
      ext d
      simp only [Submodule.mem_comap, Submodule.mem_top, iff_true]
      show v (e d) ≤ v t ^ 0
      rw [pow_zero]
      exact hint d
    rw [h0, finrank_top]
    simp
  | succ k ih =>
    have h := finrank_le_of_sum_lem core_arithmetic_eq_lem_15176 ht hm e k
    omega

theorem finrank_sum_le_of_submodule_lem_4 {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] {ι : Type}
    (T : Finset ι) (P : ι → Submodule ℂ D) (c : ι → ℕ)
    (h : ∀ i ∈ T, finrank ℂ D ≤ finrank ℂ (P i) + c i) :
    finrank ℂ D ≤ finrank ℂ ↥(T.inf P) + ∑ i ∈ T, c i := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, finrank_top]
    simp
  | @insert a T ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (P a) (T.inf P)
    have h4 := Submodule.finrank_le (P a ⊔ T.inf P)
    omega

theorem matrix_linear_le_of_poly_nat_deg_lem {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {f : Polynomial ℤ} (hf : 0 < f.natDegree) {x : L} (h : v (Polynomial.aeval x f) < 1) :
    v x ≤ 1 := by
  by_contra hx
  push Not at hx
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf
  have hd := sum_mem_lem_1516 hx (Finset.range (f.natDegree + 1)) (fun i => (f.coeff i : L)) id
    f.natDegree (by simp) ?_ ?_
  · rw [Polynomial.aeval_eq_sum_range] at h
    simp only [zsmul_eq_mul, id] at h hd
    rw [hd] at h
    exact absurd h (not_lt.mpr (one_le_pow₀ hx.le))
  · show v ((f.coeff f.natDegree : ℤ) : L) = 1
    rw [← map_intCast (algebraMap ℂ L)]
    refine matrix_linear_eq_lem_13288 core_arithmetic_eq_lem_15176 ?_
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr core_arithmetic_eq_zero_lem_46
  · intro i hi _
    simp only [Finset.mem_range] at hi
    refine ⟨by simp only [id]; omega, ?_⟩
    show v ((f.coeff i : ℤ) : L) ≤ 1
    rw [← map_intCast (algebraMap ℂ L)]
    exact matrix_linear_le_lem_1360 core_arithmetic_eq_lem_15176 _

theorem supp_coeff_mem_of_mvpoly_poly_lem_130 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (x y : L) :
    aeval ![x, y] Φ = ∑ m ∈ Φ.support, (algebraMap ℂ L (Φ.coeff m) * x ^ m 0) * y ^ m 1 := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

theorem matrix_linear_le_of_mvpoly_poly_lem_28 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (core_arithmetic_eq_lem_15176 : Place ℂ v)
    {Φ : MvPolynomial (Fin 2) ℂ} {x y : L} (hx : v x ≤ 1) (h0 : aeval ![x, y] Φ = 0)
    (hm : Finsupp.single 1 Φ.totalDegree ∈ Φ.support) : v y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hd := sum_mem_lem_1516 hy Φ.support (fun m => algebraMap ℂ L (Φ.coeff m) * x ^ m 0)
    (fun m => m 1) (Finsupp.single 1 Φ.totalDegree) hm ?_ ?_
  · have hpos : 0 < v y ^ Φ.totalDegree := pow_pos (zero_lt_one.trans hy) _
    rw [← supp_coeff_mem_of_mvpoly_poly_lem_130, h0, map_zero, Finsupp.single_eq_same] at hd
    exact hpos.ne hd
  · have h_step_hyp_49946 : (Finsupp.single (1 : Fin 2) Φ.totalDegree) 0 = 0 := by simp
    simp only [h_step_hyp_49946, pow_zero, mul_one]
    exact matrix_linear_eq_lem_13288 core_arithmetic_eq_lem_15176 (MvPolynomial.mem_support_iff.mp hm)
  · intro m hm' coeff_ne_zero_of_val_lem
    have htd := le_totalDegree hm'
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
    refine ⟨?_, ?_⟩
    · show m 1 < (Finsupp.single 1 Φ.totalDegree) 1
      rw [Finsupp.single_eq_same]
      by_contra hc
      apply coeff_ne_zero_of_val_lem
      ext i
      fin_cases i <;> simp <;> omega
    · rw [map_mul, map_pow]
      exact mul_le_one' (matrix_linear_le_lem_1360 core_arithmetic_eq_lem_15176 _) (pow_le_one' hx _)

theorem supp_tot_deg_mem_of_mvpoly_poly_lem {Φ : MvPolynomial (Fin 2) ℂ}
    (h : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (hde : 0 < Φ.totalDegree) : Finsupp.single 1 Φ.totalDegree ∈ Φ.support := by
  by_contra hn
  have core_arithmetic_eq_lem_7230 : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support, m 1 < Φ.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with IsPolyCoeffNatDegLePred6
    · have h_supp_mem_hyp_68 : m ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hm
      have htd := le_totalDegree h_supp_mem_hyp_68
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
      by_contra hc
      apply hn
      convert h_supp_mem_hyp_68
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hm
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [aeval_def, eval₂_eq']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have := core_arithmetic_eq_lem_7230 m hm
    calc _ ≤ (algebraMap ℂ (Polynomial ℂ)
            ((homogeneousComponent Φ.totalDegree Φ).coeff m)).natDegree
          + (Polynomial.X ^ m 1 : Polynomial ℂ).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + m 1 := add_le_add (by simp) (Polynomial.natDegree_X_pow_le _)
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem deg_le_of_mvpoly_poly_lem_20 (Φ Q : MvPolynomial (Fin 2) ℂ) (hΦ : Φ ≠ 0) (hQ : Q ≠ 0) :
    degreeOf 1 Φ ≤ degreeOf 1 (Φ * Q) := by
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      degreeOf 1 P = (finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P)).natDegree := by
    intro P
    rw [natDegree_finSuccEquiv]
    have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    exact h.symm
  have coeff_ne_zero_of_val_lem : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P) ≠ 0 := by
    intro P hP
    rw [map_ne_zero_iff _ (finSuccEquiv ℂ 1).injective]
    exact (map_ne_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)).mpr hP
  rw [key Φ, key (Φ * Q), map_mul, map_mul, Polynomial.natDegree_mul (coeff_ne_zero_of_val_lem Φ hΦ) (coeff_ne_zero_of_val_lem Q hQ)]
  omega

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_154 {L : Type} [Field L] [Algebra ℂ L] {Φ : MvPolynomial (Fin 2) ℂ} {x y : L}
    (IsConvexMeasureExistsPred82 : IsMvpolyPolyMvpolyEqZeroPred4 Φ x y) {de : ℕ} (hde : 0 < de) (IsPolyCoeffNatDegLePred6 : Finsupp.single 1 de ∈ Φ.support)
    (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.2 < de) (g : I → ℂ)
    (hg : ∑ p, g p • (x ^ p.1.1 * y ^ p.1.2) = 0) : g = 0 := by
  set P : MvPolynomial (Fin 2) ℂ :=
    ∑ p : I, monomial (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) (g p) with h_step_hyp_50862
  have h_step_hyp_40776 : ∀ p : I, P.coeff (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) = g p := by
    intro p
    rw [h_step_hyp_50862, coeff_sum, Finset.sum_eq_single p]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro h
      apply hb
      have h0 := congrArg (fun m => m 0) h
      have h1 := congrArg (fun m => m 1) h
      simp at h0 h1
      exact Subtype.ext (Prod.ext h0 h1)
    · intro h
      exact absurd (Finset.mem_univ p) h
  have heval : aeval ![x, y] P = 0 := by
    rw [← hg, h_step_hyp_50862, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [aeval_monomial, Algebra.smul_def,
      Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp
  by_contra coeff_ne_zero_of_val_lem
  have hP : P ≠ 0 := by
    intro h
    apply coeff_ne_zero_of_val_lem
    funext p
    rw [← h_step_hyp_40776 p, h]
    simp
  obtain ⟨Q, hQ⟩ := IsConvexMeasureExistsPred82 P heval
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have h_step_hyp_7622 : Φ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hQ
    exact hP hQ
  have h1 := deg_le_of_mvpoly_poly_lem_20 _ _ h_step_hyp_7622 h_ne_zero_hyp_604
  rw [← hQ] at h1
  have h2 : de ≤ degreeOf 1 Φ := by simpa using le_degreeOf_of_mem_support 1 IsPolyCoeffNatDegLePred6
  have h3 : degreeOf 1 P < de := by
    rw [degreeOf_lt_iff hde]
    intro m hm
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (support_sum hm)
    have hm' := support_monomial_subset hp
    rw [Finset.mem_singleton] at hm'
    subst hm'
    simpa using hI p.1 p.2
  omega

theorem matrix_linear_prop_of_mvpoly_poly_lem_312 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7}
    (hP : CoreArithmeticNs230 n c f Φ L x y) (hT : IsAbsLePred118 f x T) (hm : IsCoreArithmeticExistsPred298 c x y T cl)
    (hs : ∑ v ∈ T, 84 / sumDef_10 (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree) :
    IsIdealFinrankExpExistsPred n f x y T cl := by
  obtain ⟨R, hR⟩ : ∃ R, R = n ^ 2 + n + 1 := ⟨_, rfl⟩
  have h_deriv_ne_zero_hyp_6 : 0 < Φ.totalDegree := by
    by_contra h
    have h0 : Φ.totalDegree = 0 := by omega
    rw [h0] at hs
    simp at hs
  have hden : Φ.totalDegree ≤ n := hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.2
  have hN : polynomialRingsDef_12 n = 84 * R := by rw [hR]; rfl
  obtain ⟨h_eq_hyp_3802, h_step_hyp_7256, val_fld_6084⟩ := matrix_linear_le_lem_2472 hR hden h_deriv_ne_zero_hyp_6 hs
  have hsupp := supp_tot_deg_mem_of_mvpoly_poly_lem (hP.inf _ rfl).1 h_deriv_ne_zero_hyp_6
  have IsConvexMeasureExistsPred82 := (matrix_linear_eq_of_mvpoly_poly_lem_22 hP).1
  have h0 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  set de := Φ.totalDegree with h_step_hyp_1400
  set M := 84 * R * f.natDegree - 2 * (84 * R) - 1 with h_step_hyp_22732
  let I : Finset (ℕ × ℕ) := Finset.range (M + 2 - de) ×ˢ Finset.range de
  let e : (I → ℂ) →ₗ[ℂ] L := Fintype.linearCombination ℂ (fun p : I => x ^ p.1.1 * y ^ p.1.2)
  have hinj : ∀ g, e g = 0 → g = 0 := fun g hg =>
    matrix_linear_eq_zero_of_mvpoly_poly_lem_154 IsConvexMeasureExistsPred82 h_deriv_ne_zero_hyp_6 hsupp I
      (fun p hp => Finset.mem_range.mp (Finset.mem_product.mp hp).2) g hg
  have matrix_linear_eq_lem_8968 : ∀ v ∈ T, Place ℂ v ∧ (∃ t, IsPolynomialRingsIffPred48 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1 :=
    fun v core_arithmetic_eq_lem_15176 => (hT v).mp core_arithmetic_eq_lem_15176
  let tt : Valuation L Γ → L := fun v => if h : ∃ t, IsPolynomialRingsIffPred48 (v t) = 1 then h.choose else 0
  have h_ne_hyp_304 : ∀ v ∈ T, IsPolynomialRingsIffPred48 (v (tt v)) = 1 := fun v core_arithmetic_eq_lem_15176 => by
    simp only [tt, dif_pos (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).2.1]
    exact (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).2.1.choose_spec
  have hint : ∀ v ∈ T, ∀ g, v (e g) ≤ 1 := by
    intro v core_arithmetic_eq_lem_15176 g
    have hvx := matrix_linear_le_of_poly_nat_deg_lem (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).1 (by omega : 0 < f.natDegree) (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).2.2
    have hvy := matrix_linear_le_of_mvpoly_poly_lem_28 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).1 hvx h0 hsupp
    rw [Fintype.linearCombination_apply]
    apply v.map_sum_le
    intro p _
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (matrix_linear_le_lem_1360 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).1 _)
      (mul_le_one' (pow_le_one' hvx _) (pow_le_one' hvy _))
  let K : Valuation L Γ → ℕ := fun v => polynomialRingsDef_12 n / sumDef_10 (cl v).2
  let P : T → Submodule ℂ (I → ℂ) := fun v =>
    (submoduleDef_228 v.1 (matrix_linear_eq_lem_8968 v.1 v.2).1 (tt v.1) (K v.1)).comap e
  have h_step_hyp_55714 := finrank_sum_le_of_submodule_lem_4 T.attach P (fun v => K v.1) (fun v _ =>
    finrank_le_of_sum_lem_2 (matrix_linear_eq_lem_8968 v.1 v.2).1 (h_ne_hyp_304 v.1 v.2) (hm v.1 v.2).2 e (hint v.1 v.2) (K v.1))
  have h_step_hyp_1956 : ∑ v ∈ T.attach, K v.1 = R * ∑ v ∈ T, 84 / sumDef_10 (cl v).2 := by
    rw [Finset.sum_attach T (fun v => K v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [K, matrix_linear_le_lem_664, ← hR]
    ring
  have hfr : finrank ℂ (I → ℂ) = (M + 2 - de) * de := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_product,
      Finset.card_range, Finset.card_range]
  have coeff_ne_zero_of_val_lem : T.attach.inf P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h_step_hyp_55714
    omega
  obtain ⟨g, hgmem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  set A : MvPolynomial (Fin 2) ℂ := ∑ p : I, C (g p) * X 0 ^ p.1.1 * X 1 ^ p.1.2 with h_step_hyp_60346
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval ![x, y] A = e g := by
    simp [h_step_hyp_60346, e, Fintype.linearCombination_apply, Algebra.smul_def, map_sum, mul_assoc]
  refine ⟨A, ?_, ?_, ?_⟩
  · have hA : A.totalDegree ≤ M := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
      have hp := Finset.mem_product.mp p.2
      rw [Finset.mem_range, Finset.mem_range] at hp
      calc _ ≤ (C (g p) * X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := totalDegree_mul _ _
        _ ≤ (C (g p) : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := by
          gcongr
          exact totalDegree_mul _ _
        _ = p.1.1 + p.1.2 := by simp [totalDegree_C, totalDegree_X_pow]
        _ ≤ M := by omega
    rw [hN]
    omega
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact fun h => hg0 (hinj g h)
  · intro v core_arithmetic_eq_lem_15176
    have hmem : g ∈ P ⟨v, core_arithmetic_eq_lem_15176⟩ := SetLike.le_def.mp
      (Finset.inf_le (f := P) (Finset.mem_attach T ⟨v, core_arithmetic_eq_lem_15176⟩)) hgmem
    have hle : v (e g) ≤ v (tt v) ^ K v := hmem
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact matrix_linear_le_lem_1260 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).1 (h_ne_hyp_304 v core_arithmetic_eq_lem_15176) (fun h => hg0 (hinj g h)) hle

theorem mvpoly_poly_nat_deg_le_lem_36 (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem nat_deg_prop_of_poly_lem {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y u w b e : L} {m MatrixLinearNs1492 val_lt_lem_206 matrixDetMatrixDef_18 : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hN : IsMvpolyPolyTotDegNeZeroPred n f x y) (he : IsPolyEqPred x e)
    (hu : IsMvpolyPolyTotDegExistsPred2 n f x y MatrixLinearNs1492 u) (hw : IsMvpolyPolyTotDegExistsPred2 n f x y val_lt_lem_206 w) (hb : IsMvpolyPolyTotDegExistsPred2 n f x y matrixDetMatrixDef_18 b)
    (heq : u = w * b + Polynomial.aeval x f ^ m * e) :
    IsMvpolyPolyTotDegExistsPred2 n f x y (2 * n ^ 2 * f.natDegree + MatrixLinearNs1492 + val_lt_lem_206 + matrixDetMatrixDef_18) e := by
  obtain ⟨MatrixLinearNs746, h_val_hyp_196, hu⟩ := hu
  obtain ⟨PolynomialRingsNs922, h_eq_hyp_998, hw⟩ := hw
  obtain ⟨PolynomialRingsNs1260, hPb, hb⟩ := hb
  have mvpoly_poly_ideal_exists_lem_42 : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := Polynomial.aeval_algHom_apply ((aeval ![x, y]).restrictScalars ℤ)
      (X 0 : MvPolynomial (Fin 2) ℂ) f
    simpa using h.symm
  refine hN e he ((f.map (Int.castRingHom ℂ)) ^ (m + 2 * n ^ 2))
    ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) ^ (2 * n ^ 2) * MatrixLinearNs746 - PolynomialRingsNs922 * PolynomialRingsNs1260) _
    (pow_ne_zero _ hf) ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_pow (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)
        (2 * n ^ 2)).trans (Nat.mul_le_mul_left (2 * n ^ 2) (mvpoly_poly_nat_deg_le_lem_36 f))
      linarith
    · refine (totalDegree_mul _ _).trans ((Nat.add_le_add h_eq_hyp_998 hPb).trans ?_)
      generalize 2 * n ^ 2 * f.natDegree = K
      omega
  · rw [map_sub, map_mul, map_mul, map_pow, mvpoly_poly_ideal_exists_lem_42, hu, hw, hb, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap, heq]
    ring

theorem matrix_linear_prop_of_poly_nat_deg_lem {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {T : Finset (Valuation L Γ)} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (IsPolyCoeffNatDegLePred6 : f.natDegree ≤ 6 * n ^ 2) (hM : IsPolyPropPred8 f x T) (hR : ArtinGaloisNs86 n f x y)
    (hN : IsMvpolyPolyTotDegNeZeroPred n f x y) (hW : IsPolynomialRingsEqPred1432 n f x y) : IsPolyPropPred4 n f x y T := by
  intro u w hu hw m MatrixLinearNs1492 val_lt_lem_206 h_le_hyp_1094 h_deg_tot_deg_le_hyp hm hB hloc
  obtain ⟨b₀, c₀, hb₀, hc₀, huw⟩ := hM u w hu hw m hloc
  obtain ⟨b, w', hb, hw', hbw, h_le_hyp_4398⟩ := hR b₀ hb₀ m
  have hc : IsPolyEqPred x (c₀ + w * w') := by
    let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
    exact hc₀.add (hw.mul hw')
  have heq : u = w * b + Polynomial.aeval x f ^ m * (c₀ + w * w') := by
    rw [huw, hbw]; ring
  have h_le_hyp_4490 := nat_deg_prop_of_poly_lem hf hN hc h_le_hyp_1094 h_deg_tot_deg_le_hyp h_le_hyp_4398 heq
  have hc' := matrix_linear_le_lem_1560 IsPolyCoeffNatDegLePred6 hm hB
  refine ⟨b, c₀ + w * w', hW _ _ hb h_le_hyp_4398 ?_, hW _ _ hc h_le_hyp_4490 hc', heq⟩
  refine le_trans (Nat.mul_le_mul_left n ?_) hc'
  omega

theorem matrix_linear_prop_of_poly_lem_8 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y e : L}
    {B B' : ℕ} (h : IsMvpolyPolyTotDegExistsPred2 n f x y B e) (hB : B ≤ B') : IsMvpolyPolyTotDegExistsPred2 n f x y B' e := by
  obtain ⟨P, hP, hE⟩ := h
  exact ⟨P, hP.trans hB, hE⟩


theorem matrix_linear_exists_of_mvpoly_poly_lem_60 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CoreArithmeticNs230 n c f Φ L x y) (hT : IsAbsLePred118 f x T) (hM : IsPolyPropPred8 f x T)
    (hI : IsMvpolyPolyPropPred120 Φ f x T) (hR : ArtinGaloisNs86 n f x y) (hN : IsMvpolyPolyTotDegNeZeroPred n f x y) (hW : IsPolynomialRingsEqPred1432 n f x y)
    (cl : Valuation L Γ → Fin 4 × Fin 7) :
    IsPolyPropPred4 n f x y T ∧ ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), IsPolyPropPred6 n f x y T cl ϖ ε := by
  have hsep := hP.cover.1.1
  have IsPolyCoeffNatDegLePred6 : f.natDegree ≤ 6 * n ^ 2 := hP.cover.1.2.1
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have hq : f.map (Int.castRingHom ℚ) ≠ 0 := hsep.ne_zero
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hq (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).2 core_arithmetic_eq_zero_lem_46
  refine ⟨matrix_linear_prop_of_poly_nat_deg_lem hf IsPolyCoeffNatDegLePred6 hM hR hN hW, ?_⟩
  have matrix_linear_eq_lem_8968 : ∀ v ∈ T, (∀ g, matrixLinearDef_900 (v g) = 0) ∧ IsPolynomialRingsIffPred48 (v 1) = 0 := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨hp, -, -⟩ := (hT v).1 core_arithmetic_eq_lem_15176
    exact ⟨hp.1, by simpa using hp.2 1⟩
  have hfv : ∀ v ∈ T, v (Polynomial.aeval x f) < 1 := fun v core_arithmetic_eq_lem_15176 => ((hT v).1 core_arithmetic_eq_lem_15176).2.2
  let τ : Valuation L Γ → L := fun v => if h : ∃ t, IsPolynomialRingsIffPred48 (v t) = 1 then h.choose else 0
  have hτ : ∀ v ∈ T, IsPolynomialRingsIffPred48 (v (τ v)) = 1 := fun v core_arithmetic_eq_lem_15176 => by
    have h := ((hT v).1 core_arithmetic_eq_lem_15176).2.1
    simp only [τ]
    split_ifs with h'
    · exact h'.choose_spec
    · exact absurd h h'
  have h_le_hyp_8702 : ∀ v ∈ T, τ v ≠ 0 := fun v core_arithmetic_eq_lem_15176 h => by
    have := hτ v core_arithmetic_eq_lem_15176
    rw [h, map_zero] at this
    simp [IsPolynomialRingsIffPred48] at this
  have hτ1 : ∀ v ∈ T, v (τ v) ≤ 1 := fun v core_arithmetic_eq_lem_15176 =>
    ((matrix_linear_iff_lem_910 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).1 (h_le_hyp_8702 v core_arithmetic_eq_lem_15176) one_ne_zero).2
      (by rw [(matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).2, hτ v core_arithmetic_eq_lem_15176]; norm_num)).trans_eq (map_one v)
  obtain ⟨e, he, h_dvd_hyp_70⟩ := hI.2.2 τ 2 hτ1
  obtain ⟨ϖ, w, hϖ, hw, hee, hnum⟩ := hR e he 2
  have h_val_hyp_154 : ∀ v ∈ T, IsPolynomialRingsIffPred48 (v ϖ) = 1 := by
    intro v core_arithmetic_eq_lem_15176
    rcases matrix_linear_le_lem_1040 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).1 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).2 (hfv v core_arithmetic_eq_lem_15176) (hI.1 v core_arithmetic_eq_lem_15176 w hw) hee (h_dvd_hyp_70 v core_arithmetic_eq_lem_15176)
      with h | h
    · rw [h]
      exact hτ v core_arithmetic_eq_lem_15176
    · have coeff_ne_zero_of_val_lem : ϖ - τ v ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        simp [IsPolynomialRingsIffPred48] at h
      have hlt : v (ϖ - τ v) < v (τ v) := by
        rw [← not_le, matrix_linear_iff_lem_910 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).1 (h_le_hyp_8702 v core_arithmetic_eq_lem_15176) coeff_ne_zero_of_val_lem, hτ v core_arithmetic_eq_lem_15176]
        push_cast at h
        omega
      have := Valuation.map_add_eq_of_lt_right v hlt
      rw [sub_add_cancel] at this
      rw [this]
      exact hτ v core_arithmetic_eq_lem_15176
  let σ : Fin 4 → Fin 7 → Valuation L Γ → L := fun i a v => if cl v = (i, a) then 1 else 0
  have hσ1 : ∀ i a, ∀ v ∈ T, v (σ i a v) ≤ 1 := by
    intro i a v _
    simp only [σ]
    split_ifs <;> simp
  have hE : ∀ i a, ∃ e', IsPolyEqPred x e' ∧ IsMvpolyPolyTotDegExistsPred2 n f x y ((polynomialRingsDef_12 n + 2 * n ^ 2) * f.natDegree + n) e' ∧
      ∀ v ∈ T, e' = σ i a v ∨ (polynomialRingsDef_12 n : ℤ) ≤ IsPolynomialRingsIffPred48 (v (e' - σ i a v)) := by
    intro i a
    obtain ⟨e, he, h_dvd_hyp_70⟩ := hI.2.2 (σ i a) (polynomialRingsDef_12 n) (hσ1 i a)
    obtain ⟨e', w, matrix_linear_eq_zero_lem_1192, hw, hee, hnum⟩ := hR e he (polynomialRingsDef_12 n)
    exact ⟨e', matrix_linear_eq_zero_lem_1192, hnum, fun v core_arithmetic_eq_lem_15176 =>
      matrix_linear_le_lem_1040 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).1 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176).2 (hfv v core_arithmetic_eq_lem_15176) (hI.1 v core_arithmetic_eq_lem_15176 w hw) hee (h_dvd_hyp_70 v core_arithmetic_eq_lem_15176)⟩
  choose ε prop_fld_734 hε2 h_le_hyp_3184 using hE
  have h_step_hyp_51606 : IsMvpolyPolyTotDegExistsPred2 n f x y (30 * n ^ 4) ϖ := matrix_linear_prop_of_poly_lem_8 hnum (abs_le_lem_348 IsPolyCoeffNatDegLePred6)
  have h_step_hyp_8092 : ∀ i a, IsMvpolyPolyTotDegExistsPred2 n f x y (1600 * n ^ 4) (ε i a) :=
    fun i a => matrix_linear_prop_of_poly_lem_8 (hε2 i a) (matrix_linear_le_lem_830 IsPolyCoeffNatDegLePred6)
  refine ⟨ϖ, ε, hϖ, h_step_hyp_51606, hW ϖ _ hϖ h_step_hyp_51606 (abs_le_lem_866 (by norm_num)),
    fun i a => ⟨prop_fld_734 i a, h_step_hyp_8092 i a, hW _ _ (prop_fld_734 i a) (h_step_hyp_8092 i a) (abs_le_lem_866 (by norm_num))⟩,
    fun v core_arithmetic_eq_lem_15176 => ⟨h_val_hyp_154 v core_arithmetic_eq_lem_15176, fun i a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · have := h_le_hyp_3184 i a v core_arithmetic_eq_lem_15176
    simpa only [σ, h, ↓reduceIte] using this
  · have := h_le_hyp_3184 i a v core_arithmetic_eq_lem_15176
    simpa only [σ, h, ↓reduceIte, sub_zero] using this

theorem matrix_linear_prop_lem_2436 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : IsPolyEqPred x g)
    (hh : IsPolyEqPred x h) : IsPolyEqPred x (g + h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.add hg hh

theorem matrix_linear_prop_lem_2150 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : IsPolyEqPred x g)
    (hh : IsPolyEqPred x h) : IsPolyEqPred x (g * h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul hg hh

theorem matrix_linear_prop_lem_2366 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : IsPolyEqPred x g)
    (hh : IsPolyEqPred x h) : IsPolyEqPred x (g - h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sub hg hh

theorem matrix_linear_prop_lem_354 {L : Type} [Field L] [Algebra ℂ L] {x g : L} (hg : IsPolyEqPred x g) (k : ℕ) :
    IsPolyEqPred x (g ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow hg k

theorem poly_prop_lem_20 {L : Type} [Field L] [Algebra ℂ L] (x : L) (p : Polynomial ℂ) :
    IsPolyEqPred x (Polynomial.aeval x p) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact isIntegral_algebraMap (x := p)

theorem matrix_linear_eq_lem_782 {L : Type} [Field L] [Algebra ℂ L] (x : L) (k : ℤ) : IsPolyEqPred x (k : L) := by
  have := poly_prop_lem_20 x (k : Polynomial ℂ)
  rwa [map_intCast] at this

theorem sum_mem_lem_2052 {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} (s : Finset ι)
    (g : ι → L) (hg : ∀ i ∈ s, IsPolyEqPred x (g i)) : IsPolyEqPred x (∑ i ∈ s, g i) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sum _ hg

theorem matrix_linear_eq_lem_2124 {L : Type} [Field L] [Algebra ℂ L] (x : L) : IsPolyEqPred x 0 := by
  have := poly_prop_lem_20 x 0
  rwa [map_zero] at this

theorem tot_deg_le_of_mvpoly_poly_lem_48 {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.1 h0] at hi
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hi; exact not_irreducible_zero hi
  · exact hi.not_isUnit ((Ne.isUnit hq).map C)

theorem mvpoly_poly_nat_deg_le_lem_26 (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

theorem mvpoly_poly_eq_lem_96 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (f : Polynomial ℤ) (k : ℕ) :
    aeval ![x, y]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^ k) =
      Polynomial.aeval x f ^ k := by
  rw [map_pow, ← Polynomial.aeval_algHom_apply, aeval_X, ← algebraMap_int_eq,
    Polynomial.aeval_map_algebraMap]
  simp

theorem poly_eq_lem_114 {L : Type} [Field L] [Algebra ℂ L] (x : L) (f : Polynomial ℤ) (k : ℕ) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ) ^ k) = Polynomial.aeval x f ^ k := by
  rw [map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem matrix_linear_prop_of_poly_lem_18 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y e : L} {B B' : ℕ} (hB : B ≤ B') (h : IsMvpolyPolyTotDegExistsPred2 n f x y B e) : IsMvpolyPolyTotDegExistsPred2 n f x y B' e := by
  obtain ⟨P, hP, hPe⟩ := h
  exact ⟨P, hP.trans hB, hPe⟩

theorem matrix_linear_prop_of_poly_lem_14 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : IsMvpolyPolyTotDegExistsPred2 n f x y B g) (hh : IsMvpolyPolyTotDegExistsPred2 n f x y B h) :
    IsMvpolyPolyTotDegExistsPred2 n f x y B (g + h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hP hQ), by rw [map_add, hPe, hQe]; ring⟩

theorem matrix_linear_prop_of_poly_lem_2 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : IsMvpolyPolyTotDegExistsPred2 n f x y B g) (hh : IsMvpolyPolyTotDegExistsPred2 n f x y B h) :
    IsMvpolyPolyTotDegExistsPred2 n f x y B (g - h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le hP hQ), by rw [map_sub, hPe, hQe]; ring⟩

theorem matrix_linear_prop_of_poly_lem_4 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (B : ℕ) : IsMvpolyPolyTotDegExistsPred2 n f x y B 0 :=
  ⟨0, by rw [totalDegree_zero]; exact Nat.zero_le _, by rw [map_zero, mul_zero]⟩

theorem sum_mem_of_poly_lem {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {B : ℕ} {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, IsMvpolyPolyTotDegExistsPred2 n f x y B (g i)) :
    IsMvpolyPolyTotDegExistsPred2 n f x y B (∑ i ∈ s, g i) :=
  Finset.sum_induction g (IsMvpolyPolyTotDegExistsPred2 n f x y B) (fun _ _ => matrix_linear_prop_of_poly_lem_14)
    (matrix_linear_prop_of_poly_lem_4 x y B) hg

theorem nat_deg_tot_deg_prop_of_mvpoly_poly_lem {n : ℕ} (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    IsMvpolyPolyTotDegExistsPred2 n f x y (Q.totalDegree + 2 * n ^ 2 * f.natDegree) (aeval ![x, y] Q) := by
  refine ⟨Q * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^
      (2 * n ^ 2),
    (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _), ?_⟩
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (mvpoly_poly_nat_deg_le_lem_26 _).trans (Polynomial.natDegree_map_le)
  · rw [map_mul, mvpoly_poly_eq_lem_96, mul_comm]

theorem matrix_linear_prop_of_poly_lem_12 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B B' : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : IsMvpolyPolyTotDegNeZeroPred n f x y)
    (hgh : IsPolyEqPred x (g * h)) (hg : IsMvpolyPolyTotDegExistsPred2 n f x y B g) (hh : IsMvpolyPolyTotDegExistsPred2 n f x y B' h) :
    IsMvpolyPolyTotDegExistsPred2 n f x y (B + B') (g * h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  refine hN _ hgh (f.map (Int.castRingHom ℂ) ^ (2 * n ^ 2)) (P * Q) _
    (pow_ne_zero _ hf) ((totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)) ?_
  rw [map_mul, hPe, hQe, poly_eq_lem_114]
  ring

theorem matrix_linear_prop_of_poly_lem_20 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g : L} {B : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : IsMvpolyPolyTotDegNeZeroPred n f x y) (h_exists_hyp_126 : IsPolyEqPred x g)
    (hg : IsMvpolyPolyTotDegExistsPred2 n f x y B g) (k : ℕ) : IsMvpolyPolyTotDegExistsPred2 n f x y ((k + 1) * B) (g ^ (k + 1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := matrix_linear_prop_of_poly_lem_12 hf hN
      (by rw [← pow_succ]; exact matrix_linear_prop_lem_354 h_exists_hyp_126 _) ih hg
    rw [← pow_succ] at this
    convert this using 2
    ring

theorem matrix_linear_prop_of_poly_lem_10 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hn : 1 ≤ n) : IsPolyNatDegSumExistsPred n f x y 0 := by
  refine ⟨matrix_linear_prop_of_poly_lem_4 x y _, fun _ => 0, fun _ => by simp, ?_⟩
  simp [zero_pow (by omega : n ≠ 0)]

theorem tot_deg_le_of_mvpoly_poly_lem_190 {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem coeff_tot_deg_ne_zero_of_mvpoly_poly_lem_6 {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ)
    (ht : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hde := tot_deg_le_of_mvpoly_poly_lem_48 hi
  have h_step_hyp_40776 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).coeff Φ.totalDegree = 0 := by
    simp only [homogeneousComponent_apply, map_sum, aeval_monomial, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := tot_deg_le_of_mvpoly_poly_lem_190 (Finset.mem_filter.1 hm).1
    by_cases h1 : m 1 = Φ.totalDegree
    · have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [this, h0]
      simp
    · simp [Polynomial.coeff_X_pow, Ne.symm h1]
  have : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ) = 0 := by
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, ht, h_step_hyp_40776]
  rw [this, Polynomial.natDegree_zero] at ht
  omega

theorem matrix_linear_prop_of_mvpoly_poly_lem_516 {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (h0 : aeval ![x, y] Φ = 0) : IsPolyEqPred x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  refine ⟨∑ m ∈ Φ.support, Polynomial.C (Polynomial.C
    ((Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ * Φ.coeff m) * Polynomial.X ^ (m 0)) *
    Polynomial.X ^ (m 1), ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one Φ.totalDegree
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := tot_deg_le_of_mvpoly_poly_lem_190 hm; omega)
    · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
      · have e1 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 1 = Φ.totalDegree := by simp
        have e0 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 0 = 0 := by simp
        rw [e1, e0, Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte, pow_zero, mul_one]
        rw [inv_mul_cancel₀ hc, map_one]
      · intro m hm coeff_ne_zero_of_val_lem
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => ?_)]
        exfalso
        have := tot_deg_le_of_mvpoly_poly_lem_190 hm
        exact coeff_ne_zero_of_val_lem (by ext i; fin_cases i <;> simp <;> omega)
      · intro hn
        exact absurd (MvPolynomial.mem_support_iff.2 hc) hn
  · have hs : aeval ![x, y] Φ =
        ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [aeval_def, eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [hs] at h0
    rw [Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      RingHom.algebraMap_toAlgebra]
    calc _ = algebraMap ℂ L (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ *
          ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Polynomial.aeval_C,
            map_pow, Polynomial.aeval_X]
          ring
      _ = 0 := by rw [h0, mul_zero]

theorem mvpoly_poly_eq_lem_1302 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i = aeval ![x, y] (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ) := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

theorem mvpoly_poly_tot_deg_le_lem_6 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
  have h1 : ∀ (q : ℂ) (j : Fin 2), (C q * X j : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 :=
    fun q j =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  refine (totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le ?_ (h1 _ _))) (h1 _ _))
  rw [totalDegree_C]; exact Nat.zero_le _

theorem matrix_linear_prop_lem_506 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) {x y : L}
    (hy : IsPolyEqPred x y) (i : Fin 4) : IsPolyEqPred x (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i) := by
  have hx : IsPolyEqPred x x := by
    have := poly_prop_lem_20 x Polynomial.X
    rwa [Polynomial.aeval_X] at this
  have h1 : IsPolyEqPred x 1 := by
    have := poly_prop_lem_20 x 1
    rwa [map_one] at this
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  exact matrix_linear_prop_lem_2436 (matrix_linear_prop_lem_2436 (matrix_linear_prop_lem_2150 (matrix_linear_eq_lem_782 x _) h1)
    (matrix_linear_prop_lem_2150 (matrix_linear_eq_lem_782 x _) hx))
    (matrix_linear_prop_lem_2150 (matrix_linear_eq_lem_782 x _) hy)

theorem matrix_linear_prop_of_mvpoly_poly_lem_32 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : CoreArithmeticNs230 n c f Φ L x y) (hT : IsAbsLePred118 f x T) (hm : IsCoreArithmeticExistsPred298 c x y T cl)
    (hI : IsMvpolyPolyPropPred120 Φ f x T) (h_step_hyp_20032 : IsPolyPropPred4 n f x y T) (hN : IsMvpolyPolyTotDegNeZeroPred n f x y) (hp : IsPolyPropPred6 n f x y T cl ϖ ε) :
    IsPolyPropPred2 n c f x y ϖ ε := by
  have hn : 1 ≤ n := (tot_deg_le_of_mvpoly_poly_lem_48 hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1).trans hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.2
  have hφ : 2 * n ^ 2 * f.natDegree ≤ 12 * n ^ 4 := by
    have := Nat.mul_le_mul_left (2 * n ^ 2) hP.cover.1.2.1
    nlinarith
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 core_arithmetic_eq_zero_lem_46
  have h_le_hyp_8176 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h_le_hyp_15284 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have h_le_hyp_13006 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hnN : 7 * n ≤ polynomialRingsDef_12 n := by unfold polynomialRingsDef_12; nlinarith
  obtain ⟨h_mem_hyp_4312, h_step_hyp_51606, -, h_step_hyp_23330, h_val_lt_hyp_40⟩ := hp
  have hy : IsPolyEqPred x y := matrix_linear_prop_of_mvpoly_poly_lem_516 (coeff_tot_deg_ne_zero_of_mvpoly_poly_lem_6 hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.1 (hP.inf _ rfl).1) hP.field.2.2.2.1
  have h_step_hyp_31084 : ∀ i, IsPolyEqPred x (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i) := matrix_linear_prop_lem_506 c hy
  have h_step_hyp_31824 : ∀ i, IsMvpolyPolyTotDegExistsPred2 n f x y (1 + 12 * n ^ 4) (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i) := fun i => by
    rw [mvpoly_poly_eq_lem_1302]
    exact matrix_linear_prop_of_poly_lem_18 (Nat.add_le_add (mvpoly_poly_tot_deg_le_lem_6 c i) hφ)
      (nat_deg_tot_deg_prop_of_mvpoly_poly_lem f x y _)
  have h_step_hyp_33906 : IsPolyEqPred x 1 := by
    have := poly_prop_lem_20 x 1
    rwa [map_one] at this
  have h_le_hyp_6678 : IsMvpolyPolyTotDegExistsPred2 n f x y (1600 * n ^ 4) 1 := by
    have := nat_deg_tot_deg_prop_of_mvpoly_poly_lem (n := n) f x y 1
    rw [map_one, totalDegree_one, zero_add] at this
    exact matrix_linear_prop_of_poly_lem_18 (by omega) this
  have matrix_linear_eq_lem_8968 : ∀ v ∈ T, ∀ g, matrixLinearDef_900 (v g) = 0 := fun v core_arithmetic_eq_lem_15176 => ((hT v).1 core_arithmetic_eq_lem_15176).1.1
  have hfo : ∀ v ∈ T, IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) ≤ n := fun v core_arithmetic_eq_lem_15176 =>
    (hI.2.1 v core_arithmetic_eq_lem_15176).trans (by exact_mod_cast hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.2)
  have h_step_hyp_49914 : ∀ v ∈ T, IsMatrixLinearEqZeroPred16 v 1 ϖ := fun v core_arithmetic_eq_lem_15176 => Or.inr (h_val_lt_hyp_40 v core_arithmetic_eq_lem_15176).1.ge
  have hz : ∀ v ∈ T, ∀ e, IsPolyEqPred x e → IsMatrixLinearEqZeroPred16 v 0 e := fun v core_arithmetic_eq_lem_15176 e he =>
    matrix_linear_prop_lem_1266 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176) (hI.1 v core_arithmetic_eq_lem_15176 e he)
  obtain ⟨_b, γ, _hb, hγ, h_step_hyp_38878⟩ := h_step_hyp_20032 (ϖ ^ n) 0 (matrix_linear_prop_lem_354 h_mem_hyp_4312 n)
    (matrix_linear_eq_lem_2124 x) 1 (n * (30 * n ^ 4)) 0
    (by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact matrix_linear_prop_of_poly_lem_20 hf hN h_mem_hyp_4312 h_step_hyp_51606 k)
    (matrix_linear_prop_of_poly_lem_4 x y 0) (by unfold polynomialRingsDef_12; nlinarith) (by nlinarith)
    (fun v core_arithmetic_eq_lem_15176 => matrix_linear_ne_zero_lem_82 (matrix_linear_prop_lem_826 (h_step_hyp_49914 v core_arithmetic_eq_lem_15176) n)
      (by have := hfo v core_arithmetic_eq_lem_15176; push_cast; linarith))
  have hsum : ∀ v ∈ T, IsMatrixLinearEqZeroPred16 v (polynomialRingsDef_12 n) ((∑ i, ∑ a, ε i a) - 1) := by
    intro v core_arithmetic_eq_lem_15176
    have h1 : ∑ i : Fin 4, ∑ a : Fin 7, (if (i, a) = cl v then (1 : L) else 0) = 1 := by
      rw [← Fintype.sum_prod_type' (fun i a => if (i, a) = cl v then (1 : L) else 0)]
      simp
    have h2 : (∑ i, ∑ a, ε i a) - 1 =
        ∑ i, ∑ a, (ε i a - if (i, a) = cl v then (1 : L) else 0) := by
      simp only [Finset.sum_sub_distrib, h1]
    rw [h2]
    refine sum_mem_lem_584 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176) _ _ fun i _ => sum_mem_lem_584 (matrix_linear_eq_lem_8968 v core_arithmetic_eq_lem_15176) _ _ fun a _ => ?_
    by_cases h : (i, a) = cl v
    · simp only [h, ↓reduceIte]
      rcases ((h_val_lt_hyp_40 v core_arithmetic_eq_lem_15176).2 i a).1 h.symm with h1 | h1
      · exact Or.inl (by rw [h1, sub_self])
      · exact Or.inr h1
    · simp only [h, ↓reduceIte, sub_zero]
      exact ((h_val_lt_hyp_40 v core_arithmetic_eq_lem_15176).2 i a).2 (Ne.symm h)
  obtain ⟨_b', η, h_step_hyp_13446, hη, h_step_hyp_21680⟩ := h_step_hyp_20032 ((∑ i, ∑ a, ε i a) - 1) 0
    (matrix_linear_prop_lem_2366
      (sum_mem_lem_2052 _ _ fun i _ => sum_mem_lem_2052 _ _ fun a _ => (h_step_hyp_23330 i a).1) h_step_hyp_33906)
    (matrix_linear_eq_lem_2124 x) 1 (1600 * n ^ 4) 0
    (matrix_linear_prop_of_poly_lem_2 (sum_mem_of_poly_lem _ _ fun i _ => sum_mem_of_poly_lem _ _ fun a _ =>
      (h_step_hyp_23330 i a).2.1) h_le_hyp_6678)
    (matrix_linear_prop_of_poly_lem_4 x y 0) (by unfold polynomialRingsDef_12; nlinarith) (by nlinarith)
    (fun v core_arithmetic_eq_lem_15176 => matrix_linear_ne_zero_lem_82 (hsum v core_arithmetic_eq_lem_15176) (by have := hfo v core_arithmetic_eq_lem_15176; push_cast; linarith))
  have hE : ∀ i a, ∃ e : Fin 4 → L, (∀ j, IsPolyNatDegSumExistsPred n f x y (e j)) ∧ (a ≠ 0 →
      ε i a * matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i = ϖ * e 0 + Polynomial.aeval x f * e 1 ∧
      ε i a * ϖ ^ (a : ℕ) = matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i * e 2 + Polynomial.aeval x f ^ 7 * e 3) := by
    intro i a
    by_cases ha : a = 0
    · exact ⟨0, fun _ => matrix_linear_prop_of_poly_lem_10 x y hn, fun h => absurd ha h⟩
    have polynomial_rings_lt_lem_106 : (1 : ℤ) ≤ ((a : ℕ) : ℤ) := by
      have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      omega
    have h_step_hyp_38414 : (a : ℕ) ≤ 6 := Nat.lt_succ_iff.1 a.isLt
    obtain ⟨k, hk⟩ : ∃ k, (a : ℕ) = k + 1 := ⟨(a : ℕ) - 1, by omega⟩
    have h_exists_hyp_346 : IsMvpolyPolyTotDegExistsPred2 n f x y (180 * n ^ 4) (ϖ ^ (a : ℕ)) := by
      rw [hk]
      exact matrix_linear_prop_of_poly_lem_18 (by nlinarith) (matrix_linear_prop_of_poly_lem_20 hf hN h_mem_hyp_4312 h_step_hyp_51606 k)
    have polynomial_rings_eq_lem_148 : ∀ v ∈ T, cl v = (i, a) → IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)) = ((a : ℕ) : ℤ) := by
      intro v core_arithmetic_eq_lem_15176 h
      have hl := (hm v core_arithmetic_eq_lem_15176).1
      rw [h] at hl
      exact hl.resolve_left ha
    obtain ⟨mvpoly_poly_eq_lem_1986, c1, hb1, hc1, h1⟩ := h_step_hyp_20032 (ε i a * matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i) ϖ
      (matrix_linear_prop_lem_2150 (h_step_hyp_23330 i a).1 (h_step_hyp_31084 i)) h_mem_hyp_4312 1 (1600 * n ^ 4 + (1 + 12 * n ^ 4)) (30 * n ^ 4)
      (matrix_linear_prop_of_poly_lem_12 hf hN (matrix_linear_prop_lem_2150 (h_step_hyp_23330 i a).1 (h_step_hyp_31084 i)) (h_step_hyp_23330 i a).2.1 (h_step_hyp_31824 i))
      h_step_hyp_51606 (by unfold polynomialRingsDef_12; nlinarith) (by nlinarith) (fun v core_arithmetic_eq_lem_15176 => by
        refine matrix_linear_ne_zero_lem_844 ?_ (matrix_linear_ne_zero_lem_614 (v := v) (by rw [(h_val_lt_hyp_40 v core_arithmetic_eq_lem_15176).1]; norm_num))
        rw [(h_val_lt_hyp_40 v core_arithmetic_eq_lem_15176).1]
        by_cases h : cl v = (i, a)
        · refine matrix_linear_prop_lem_2302 (by linarith) (matrix_linear_prop_lem_1240 (hz v core_arithmetic_eq_lem_15176 _ (h_step_hyp_23330 i a).1)
            (Or.inr (polynomial_rings_eq_lem_148 v core_arithmetic_eq_lem_15176 h).ge : IsMatrixLinearEqZeroPred16 v ((a : ℕ) : ℤ) (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)))
        · refine matrix_linear_prop_lem_2302 ?_
            (matrix_linear_prop_lem_1240 (((h_val_lt_hyp_40 v core_arithmetic_eq_lem_15176).2 i a).2 h) (hz v core_arithmetic_eq_lem_15176 _ (h_step_hyp_31084 i)))
          have : 7 * (n : ℤ) ≤ polynomialRingsDef_12 n := by exact_mod_cast hnN
          linarith)
    obtain ⟨polynomial_rings_eq_lem_4406, c2, hb2, norm_le_lem_26, h2⟩ := h_step_hyp_20032 (ε i a * ϖ ^ (a : ℕ)) (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)
      (matrix_linear_prop_lem_2150 (h_step_hyp_23330 i a).1 (matrix_linear_prop_lem_354 h_mem_hyp_4312 _)) (h_step_hyp_31084 i) 7
      (1600 * n ^ 4 + 180 * n ^ 4) (1 + 12 * n ^ 4)
      (matrix_linear_prop_of_poly_lem_12 hf hN (matrix_linear_prop_lem_2150 (h_step_hyp_23330 i a).1 (matrix_linear_prop_lem_354 h_mem_hyp_4312 _))
        (h_step_hyp_23330 i a).2.1 h_exists_hyp_346) (h_step_hyp_31824 i)
      (by unfold polynomialRingsDef_12; nlinarith) (by nlinarith) (fun v core_arithmetic_eq_lem_15176 => by
        by_cases h : cl v = (i, a)
        · refine matrix_linear_ne_zero_lem_844 ?_ (matrix_linear_ne_zero_lem_614 (v := v) (by rw [polynomial_rings_eq_lem_148 v core_arithmetic_eq_lem_15176 h]; omega))
          rw [polynomial_rings_eq_lem_148 v core_arithmetic_eq_lem_15176 h]
          refine matrix_linear_prop_lem_2302 (by linarith) (matrix_linear_prop_lem_1240 (hz v core_arithmetic_eq_lem_15176 _ (h_step_hyp_23330 i a).1)
            (matrix_linear_prop_lem_826 (h_step_hyp_49914 v core_arithmetic_eq_lem_15176) (a : ℕ)))
        · refine matrix_linear_ne_zero_lem_82 (matrix_linear_prop_lem_2302 ?_ (matrix_linear_prop_lem_1240 (((h_val_lt_hyp_40 v core_arithmetic_eq_lem_15176).2 i a).2 h)
            (matrix_linear_prop_lem_826 (h_step_hyp_49914 v core_arithmetic_eq_lem_15176) (a : ℕ)))) (le_refl _)
          have := hfo v core_arithmetic_eq_lem_15176
          have : 7 * (n : ℤ) ≤ polynomialRingsDef_12 n := by exact_mod_cast hnN
          push_cast
          linarith)
    refine ⟨![mvpoly_poly_eq_lem_1986, c1, polynomial_rings_eq_lem_4406, c2], fun j => ?_, fun _ => ⟨?_, ?_⟩⟩
    · fin_cases j
      · exact hb1
      · exact hc1
      · exact hb2
      · exact norm_le_lem_26
    · rw [h1, pow_one]; rfl
    · rw [h2]; rfl
  choose E hE using hE
  refine ⟨γ, η, E, hγ, hη, fun i a j => (hE i a).1 j, ?_, ?_, fun i a ha => (hE i a).2 ha⟩
  · linear_combination h_step_hyp_38878
  · linear_combination h_step_hyp_21680

theorem matrix_linear_le_lem_1736 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (core_arithmetic_eq_lem_15176 : Place ℂ v) {g : L} (hg : v g ≤ 1) : 0 ≤ IsPolynomialRingsIffPred48 (v g) := by
  by_cases h0 : v g = 0
  · simp [IsPolynomialRingsIffPred48, h0]
  obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.1 h0
  have hl := core_arithmetic_eq_lem_15176.1 g
  rw [← ht] at hg hl ⊢
  have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one, Prod.Lex.le_iff,
    ofLex_zero] at hg
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases hg with hg | ⟨-, hg⟩
  · rw [hl] at hg
    exact absurd hg (lt_irrefl _)
  · simp only [Prod.snd_zero] at hg
    omega

theorem poly_coeff_le_of_mvpoly_lem_14 {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ)
    (u : R) (D : ℕ) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
      algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support,
        Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_apply, Polynomial.C_mul, Polynomial.C_pow]
    simp
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' coeff_ne_zero_of_val_lem
      split_ifs with hD
      · exfalso
        apply coeff_ne_zero_of_val_lem
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem matrix_linear_prop_of_mvpoly_poly_lem_190 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : CoreArithmeticNs230 n c f Φ L x y) : IsPolyEqPred x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold IsPolyEqPred
  set D := Φ.totalDegree with hD
  have hc0 : Φ.coeff (Finsupp.single 1 D) ≠ 0 := by
    intro h0
    have IsPolyCoeffNatDegLePred6 : Finsupp.degree (Finsupp.single (1 : Fin 2) D) = D := by simp
    have htop := poly_coeff_le_of_mvpoly_lem_14 (R := ℂ) (homogeneousComponent D Φ) 1 D (fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with h
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
        omega
      · exact absurd rfl hm)
    rw [Polynomial.C_1] at htop
    obtain ⟨hnd, hsep, -⟩ := hP.inf _ rfl
    rw [coeff_homogeneousComponent, ite_eq_left_iff.2 (fun h => absurd IsPolyCoeffNatDegLePred6 h),
      Algebra.algebraMap_self_apply, h0] at htop
    rw [← hD] at hnd hsep
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent D Φ) :
        Polynomial ℂ).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hnd]
      exact htop.2
    rw [Polynomial.leadingCoeff_eq_zero] at h2
    exact Polynomial.not_separable_zero (h2 ▸ hsep)
  let ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  have hι : Polynomial.aeval y (ι Φ) = aeval ![x, y] Φ := by
    have hh : (Polynomial.aeval y : Polynomial (Polynomial ℂ) →ₐ[Polynomial ℂ] L).toRingHom.comp
        ι.toRingHom = (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ι, RingHom.algebraMap_toAlgebra]
      · intro i
        fin_cases i <;> simp [ι, RingHom.algebraMap_toAlgebra]
    exact congrArg (fun φ => φ Φ) hh
  obtain ⟨hle, matrix_linear_eq_lem_10524⟩ := poly_coeff_le_of_mvpoly_lem_14 (R := Polynomial ℂ) Φ Polynomial.X D
    (fun m hm => tot_deg_le_of_mvpoly_poly_lem_292 hm)
  have coeff_ne_zero_of_val_lem : (ι Φ).coeff D ≠ 0 := by
    simp only [ι]
    rw [matrix_linear_eq_lem_10524, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
    simpa using hc0
  have log_height_abs_le_lem : (ι Φ).natDegree = D := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle coeff_ne_zero_of_val_lem
  have hlc : (ι Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 D)) := by
    rw [Polynomial.leadingCoeff, log_height_abs_le_lem]
    simp only [ι]
    rw [matrix_linear_eq_lem_10524, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hint := isIntegral_leadingCoeff_smul (ι Φ) y (by rw [hι]; exact hP.field.2.2.2.1)
  rw [hlc] at hint
  have := hint.smul (Polynomial.C (Φ.coeff (Finsupp.single 1 D))⁻¹)
  rwa [smul_smul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_smul] at this

theorem matrix_linear_prop_of_mvpoly_poly_lem_48 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : IsPolyEqPred x y)
    (A : MvPolynomial (Fin 2) ℂ) : IsPolyEqPred x (aeval ![x, y] A) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold IsPolyEqPred at hy ⊢
  have hx : IsIntegral (Polynomial ℂ) x := by
    have : algebraMap (Polynomial ℂ) L Polynomial.X = x := by simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  induction A using MvPolynomial.induction_on with
  | C q =>
    have : algebraMap (Polynomial ℂ) L (Polynomial.C q) =
        aeval ![x, y] (C q : MvPolynomial (Fin 2) ℂ) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    fin_cases i <;> simpa

theorem matrix_linear_prop_lem_1162 {L : Type} [Field L] [Algebra ℂ L] {x e e' : L} (h : IsPolyEqPred x e)
    (h' : IsPolyEqPred x e') : IsPolyEqPred x (e * e') := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold IsPolyEqPred at h h' ⊢
  exact h.mul h'

theorem matrix_linear_prop_lem_694 {L : Type} [Field L] [Algebra ℂ L] {x e : L} (h : IsPolyEqPred x e) (k : ℕ) :
    IsPolyEqPred x (e ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold IsPolyEqPred at h ⊢
  exact h.pow k

theorem matrix_linear_prop_of_mvpoly_poly_lem_152 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : CoreArithmeticNs230 n c f Φ L x y) (hT : IsAbsLePred118 f x T) (hI : IsMvpolyPolyPropPred120 Φ f x T)
    (h_step_hyp_20032 : IsPolyPropPred4 n f x y T) (hN : IsMvpolyPolyTotDegNeZeroPred n f x y) (hA : IsIdealFinrankExpExistsPred n f x y T cl) (h_step_hyp_12358 : TensorLiouvilleDerivNs n x y)
    (hp : IsPolyPropPred6 n f x y T cl ϖ ε) : IsPolyPropPred n f x y ϖ ε := by
  obtain ⟨A, h_mem_hyp_2284, h_ne_zero_hyp_1368, hAv⟩ := hA
  obtain ⟨U, r, hr, h_mem_hyp_3324, h_mem_hyp_1662, h_nat_deg_le_hyp_66⟩ := h_step_hyp_12358 A h_ne_zero_hyp_1368
  obtain ⟨h_mem_hyp_4312, ⟨h_step_hyp_48494, h_step_hyp_11130, h_step_hyp_7216⟩, -, hε, core_arithmetic_eq_lem_15176⟩ := hp
  obtain ⟨hn, hDA, h_step_hyp_10832, h_step_hyp_51024, h_step_hyp_12588, h_le_hyp_12796⟩ := matrix_linear_le_lem_890 h_mem_hyp_2284 hP.cover.1.2.1
  have hAI : IsPolyEqPred x (aeval ![x, y] A) := matrix_linear_prop_of_mvpoly_poly_lem_48 (matrix_linear_prop_of_mvpoly_poly_lem_190 hP) A
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at h_mem_hyp_2284
  have hfm : f.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).2 core_arithmetic_eq_zero_lem_46
  have h_step_hyp_12402 : Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
    rw [← algebraMap_int_eq]
    exact Polynomial.aeval_map_algebraMap ℂ x f
  have key : ∀ i a, ∃ e0 e1 : L, IsPolyNatDegSumExistsPred n f x y e0 ∧ IsPolyNatDegSumExistsPred n f x y e1 ∧
      ε i a * aeval ![x, y] A = ϖ ^ (polynomialRingsDef_12 n / sumDef_10 a) * e0 + Polynomial.aeval x f ^ polynomialRingsDef_12 n * e1 := by
    intro i a
    obtain ⟨h_mem_hyp_1632, ⟨h_step_hyp_53124, hPε, h_step_hyp_7274⟩, -⟩ := hε i a
    have hm1 : 1 ≤ sumDef_10 a := by fin_cases a <;> simp [sumDef_10]
    have h_le_hyp_5024 : sumDef_10 a ≤ 7 := by fin_cases a <;> simp [sumDef_10]
    have h_le_hyp_13448 : 84 ≤ polynomialRingsDef_12 n := by unfold polynomialRingsDef_12; omega
    generalize hk : polynomialRingsDef_12 n / sumDef_10 a = k
    have schemes_curves_mem_lem_272 : 1 ≤ k := by
      rw [← hk]
      exact (Nat.le_div_iff_mul_le hm1).2 (by omega)
    have h_le_hyp_13218 : k ≤ polynomialRingsDef_12 n := hk ▸ Nat.div_le_self _ _
    have h_le_hyp_9900 : IsMvpolyPolyTotDegExistsPred2 n f x y (k * (30 * n ^ 4)) (ϖ ^ k) := by
      refine hN (ϖ ^ k) (matrix_linear_prop_lem_694 h_mem_hyp_4312 k)
        ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2 * (k - 1))) (h_step_hyp_48494 ^ k) _
        (pow_ne_zero _ hfm) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_step_hyp_11130)) ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [map_pow, h_step_hyp_7216, map_pow, h_step_hyp_12402, Nat.add_sub_cancel]
      ring
    have h_step_hyp_32366 : IsMvpolyPolyTotDegExistsPred2 n f x y (1600 * n ^ 4 + A.totalDegree) (ε i a * aeval ![x, y] A) :=
      ⟨h_step_hyp_53124 * A, (totalDegree_mul _ _).trans (Nat.add_le_add_right hPε _),
        by rw [map_mul, h_step_hyp_7274]; ring⟩
    have hsum : 1600 * n ^ 4 + A.totalDegree + k * (30 * n ^ 4) ≤ 10 ^ 5 * n ^ 6 := by
      have prop_fld_20 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
      have h_le_hyp_8408 : k * (30 * n ^ 4) ≤ 7560 * n ^ 6 := by
        calc k * (30 * n ^ 4) ≤ (252 * n ^ 2) * (30 * n ^ 4) :=
              Nat.mul_le_mul_right _ (h_le_hyp_13218.trans h_le_hyp_12796)
          _ = 7560 * n ^ 6 := by ring
      omega
    have zmodDef_48 : ∀ v ∈ T, ε i a * aeval ![x, y] A = 0 ∨
        (ϖ ^ k ≠ 0 ∧ IsPolynomialRingsIffPred48 (v (ϖ ^ k)) ≤ IsPolynomialRingsIffPred48 (v (ε i a * aeval ![x, y] A))) ∨
        ((polynomialRingsDef_12 n : ℕ) : ℤ) * IsPolynomialRingsIffPred48 (v (Polynomial.aeval x f)) ≤ IsPolynomialRingsIffPred48 (v (ε i a * aeval ![x, y] A)) := by
      intro v h_step_hyp_43026
      by_cases hu : ε i a * aeval ![x, y] A = 0
      · exact Or.inl hu
      right; left
      have h_ne_zero_hyp_1452 : ε i a ≠ 0 := left_ne_zero_of_mul hu
      obtain ⟨h_step_hyp_49914, polynomial_rings_eq_lem_148⟩ := core_arithmetic_eq_lem_15176 v h_step_hyp_43026
      have h_step_hyp_32794 : v ϖ ≠ 0 := by
        intro h
        rw [h] at h_step_hyp_49914
        simp [IsPolynomialRingsIffPred48] at h_step_hyp_49914
      have h_ne_zero_hyp_380 : ϖ ≠ 0 := (Valuation.ne_zero_iff v).1 h_step_hyp_32794
      refine ⟨pow_ne_zero _ h_ne_zero_hyp_380, ?_⟩
      have h_step_hyp_14294 : Place ℂ v := ((hT v).1 h_step_hyp_43026).1
      rw [map_pow, abs_eq_lem_556 h_step_hyp_32794, h_step_hyp_49914, map_mul,
        matrix_linear_eq_lem_6070 ((Valuation.ne_zero_iff v).2 h_ne_zero_hyp_1452) ((Valuation.ne_zero_iff v).2 h_ne_zero_hyp_1368)]
      have hε0 : 0 ≤ IsPolynomialRingsIffPred48 (v (ε i a)) := matrix_linear_le_lem_1736 h_step_hyp_14294 (hI.1 v h_step_hyp_43026 _ h_mem_hyp_1632)
      have h_step_hyp_5882 := hAv v h_step_hyp_43026
      by_cases hc : cl v = (i, a)
      · rw [hc] at h_step_hyp_5882
        simp only at h_step_hyp_5882
        rw [hk] at h_step_hyp_5882
        push_cast
        linarith
      · rcases (polynomial_rings_eq_lem_148 i a).2 hc with h | h
        · exact absurd h h_ne_zero_hyp_1452
        · have hk' : (k : ℤ) ≤ polynomialRingsDef_12 n := by exact_mod_cast h_le_hyp_13218
          have : (0 : ℤ) ≤ ((polynomialRingsDef_12 n / sumDef_10 (cl v).2 : ℕ) : ℤ) := by positivity
          push_cast
          linarith
    obtain ⟨e0, e1, he0, he1, he⟩ := h_step_hyp_20032 _ _ (matrix_linear_prop_lem_1162 h_mem_hyp_1632 hAI)
      (matrix_linear_prop_lem_694 h_mem_hyp_4312 k) (polynomialRingsDef_12 n) _ _ h_step_hyp_32366 h_le_hyp_9900 le_rfl hsum zmodDef_48
    exact ⟨e0, e1, he0, he1, he⟩
  choose PolynomialRingsNs1206 CoreArithmeticNs3744 h_step_hyp_4904 val_fld_2826 hE using key
  refine ⟨A, U, r, fun i a j => ![PolynomialRingsNs1206 i a, CoreArithmeticNs3744 i a] j, ?_, h_step_hyp_10832, h_mem_hyp_1662.trans h_step_hyp_51024, h_mem_hyp_2284, hr,
    h_nat_deg_le_hyp_66.trans h_step_hyp_12588, h_mem_hyp_3324, ?_⟩
  · intro i a j
    fin_cases j
    · exact h_step_hyp_4904 i a
    · exact val_fld_2826 i a
  · intro i a
    simpa using hE i a

end MatrixLinearNs488

theorem matrix_linear_eq_lem_1708 : CoreArithmeticNs3330 := by
  intro n c f Φ L _ _ x y hP h_step_hyp_39190
  obtain ⟨T, cl, hT, polynomial_rings_eq_lem_148, hs⟩ := h_step_hyp_39190
  have hA := MatrixLinearNs488.matrix_linear_eq_of_mvpoly_poly_lem_22 hP
  have hD := MatrixLinearNs488.matrix_linear_prop_of_mvpoly_poly_lem_536 hP
  obtain ⟨hR, hN⟩ := MatrixLinearNs488.matrix_linear_prop_of_mvpoly_poly_lem_460 hP hA.1 hD
  obtain ⟨hW, h_step_hyp_12358⟩ := MatrixLinearNs488.matrix_linear_prop_of_mvpoly_poly_lem_466 hP
  have hM := MatrixLinearNs488.matrix_linear_prop_of_mvpoly_poly_lem_392 hP hT
  obtain ⟨hfx, hI0, h_step_hyp_14068, h_eq_hyp_7502⟩ := MatrixLinearNs488.matrix_linear_ne_zero_of_mvpoly_poly_lem_18 hP hT
  have hI : MatrixLinearNs488.IsMvpolyPolyPropPred120 Φ f x T := ⟨hI0, h_step_hyp_14068, MatrixLinearNs488.matrix_linear_exists_of_poly_lem_8 hT hfx hM hI0 h_step_hyp_14068 h_eq_hyp_7502⟩
  have hres := MatrixLinearNs488.sum_ne_zero_of_mvpoly_poly_lem_4 hP hT hI
  have hm : MatrixLinearNs488.IsCoreArithmeticExistsPred298 c x y T cl := fun v core_arithmetic_eq_lem_15176 => ⟨polynomial_rings_eq_lem_148 v core_arithmetic_eq_lem_15176, hres v core_arithmetic_eq_lem_15176⟩
  have hC := MatrixLinearNs488.matrix_linear_prop_of_mvpoly_poly_lem_312 hP hT hm hs
  obtain ⟨h_step_hyp_20032, ϖ, ε, hp⟩ := MatrixLinearNs488.matrix_linear_exists_of_mvpoly_poly_lem_60 hP hT hM hI hR hN hW cl
  exact hA.2 ⟨ϖ, ε, hp.2.2.1, fun i a => (hp.2.2.2.1 i a).2.2,
    MatrixLinearNs488.matrix_linear_prop_of_mvpoly_poly_lem_32 hP hT hm hI h_step_hyp_20032 hN hp, MatrixLinearNs488.matrix_linear_prop_of_mvpoly_poly_lem_152 hP hT hI h_step_hyp_20032 hN hC h_step_hyp_12358 hp⟩

end Arithmetic2.LevelSeven.Field

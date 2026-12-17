module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs3808

open aux_sym_4157 MvPolynomial

def mvpolyLocalizationDef_4 (m : ℕ) : Type := FractionRing (MvPolynomial (Fin m) ℚ)

instance (m : ℕ) : Field (mvpolyLocalizationDef_4 m) := inferInstanceAs (Field (FractionRing _))

instance (m : ℕ) : Algebra (MvPolynomial (Fin m) ℚ) (mvpolyLocalizationDef_4 m) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance (m : ℕ) : IsFractionRing (MvPolynomial (Fin m) ℚ) (mvpolyLocalizationDef_4 m) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance (m : ℕ) : CharZero (mvpolyLocalizationDef_4 m) :=
  (RingHom.charZero_iff (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (mvpolyLocalizationDef_4 m))).1
    inferInstance

def mvpolyAlgHomDef_16 (m : ℕ) : Fin (m + 1) → mvpolyLocalizationDef_4 m :=
  Fin.cons 1 fun i => algebraMap (MvPolynomial (Fin m) ℚ) (mvpolyLocalizationDef_4 m) (X i)

def mvpolyDef_82 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ x : Fin n → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i F) = 0) → x = 0

theorem aux_ne_zero_lem_780 (m : ℕ) (b : Fin (m + 1)) : mvpolyAlgHomDef_16 m b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [mvpolyAlgHomDef_16]
  · simp only [mvpolyAlgHomDef_16, Fin.cons_succ, ne_eq]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact X_ne_zero i

def intermediateFieldDerivationMvpolyDef_10 (m N : ℕ)
    (aux_sym_1508 : Module.Basis (Fin m) (mvpolyLocalizationDef_4 m) (Derivation ℚ (mvpolyLocalizationDef_4 m) (mvpolyLocalizationDef_4 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (mvpolyAlgHomDef_16 m)) = ⊤)
    (h_step_1732 : aeval (mvpolyAlgHomDef_16 m) F ≠ 0) : Pair where
  K := mvpolyLocalizationDef_4 m
  M := m
  x := mvpolyAlgHomDef_16 m
  x_zero := rfl
  x_ne := aux_ne_zero_lem_780 m
  intermediate_field_fld_3 := hadj
  n := m
  aux_sym_1508 := aux_sym_1508
  r := 1
  g := fun _ => F
  deg := fun _ => N
  homogeneous := fun _ => hF
  proper := ⟨0, h_step_1732⟩

def auxDef_6991 (m e : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ) (i : Fin (m + 1)) :
    mvpolyLocalizationDef_4 m :=
  mvpolyAlgHomDef_16 m i ^ e / aeval (mvpolyAlgHomDef_16 m) F

def aux_sym_3112 (P : Pair) (b : Fin (P.M + 1)) (G : MvPolynomial (Fin (P.M + 1)) ℤ) : P.aux_sym_7565 b :=
  aeval (fun i => (⟨P.x i / P.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : P.aux_sym_7565 b)) G

def mvpolyFinsetEvalDef : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → mvpolyDef_82 F →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∃ c > (0 : ℝ), ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 → eval x G ≠ 0 →
        c * ((⨆ i, |x i| : ℤ) : ℝ) ^ ((N : ℝ) - n - ε) ≤ (aux_sym_9553 (eval x F).natAbs : ℝ)

def mvpolyFinsetEvalDef_6 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → mvpolyDef_82 F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def auxDef_10547 : Prop := auxDef_7018 → mvpolyFinsetEvalDef

def auxDef_11980 : Prop := auxDef_7018 → mvpolyFinsetEvalDef_6

def derivationDef_109 : Prop :=
  ∀ m : ℕ, ∃ aux_sym_1508 : Module.Basis (Fin m) (mvpolyLocalizationDef_4 m)
      (Derivation ℚ (mvpolyLocalizationDef_4 m) (mvpolyLocalizationDef_4 m)),
    ∀ i j : Fin m, aux_sym_1508 j (mvpolyAlgHomDef_16 m i.succ) = if i = j then 1 else 0

def intermediateFieldDef_8 : Prop :=
  ∀ m : ℕ, IntermediateField.adjoin ℚ (Set.range (mvpolyAlgHomDef_16 m)) = ⊤

def mvpolyAevalDef_13 : Prop :=
  ∀ (m N : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ), F.IsHomogeneous N → F ≠ 0 →
    aeval (mvpolyAlgHomDef_16 m) F ≠ 0

def derivationMatrixDetDef_14 : Prop :=
  ∀ (m : ℕ) (aux_sym_1508 : Module.Basis (Fin m) (mvpolyLocalizationDef_4 m)
      (Derivation ℚ (mvpolyLocalizationDef_4 m) (mvpolyLocalizationDef_4 m))),
    (∀ i j : Fin m, aux_sym_1508 j (mvpolyAlgHomDef_16 m i.succ) = if i = j then 1 else 0) → ∀ b : Fin (m + 1),
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (Matrix.of fun l k => aux_sym_1508 k (mvpolyAlgHomDef_16 m (b.succAbove l) / mvpolyAlgHomDef_16 m b)).det =
          s * (mvpolyAlgHomDef_16 m b)⁻¹ ^ (m + 1)

def derivationMvpolyMatrixDef_2 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (m : ℕ) (D : Fin m → Derivation ℚ K K) (t : Fin m → K)
    (P : Fin m → MvPolynomial (Fin m) ℚ), (∀ i, aeval t (P i) ≠ 0) →
      (Matrix.of fun i k => D k (aeval t (P i)) / aeval t (P i)).det =
        aeval t (Matrix.of fun i l => pderiv l (P i)).det *
          (Matrix.of fun l k => D k (t l)).det / ∏ i, aeval t (P i)

def intermediateFieldDerivationMvpolyDef_7 : Prop :=
  ∀ (m N : ℕ) (aux_sym_1508 : Module.Basis (Fin m) (mvpolyLocalizationDef_4 m)
      (Derivation ℚ (mvpolyLocalizationDef_4 m) (mvpolyLocalizationDef_4 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (mvpolyAlgHomDef_16 m)) = ⊤)
    (h_step_1732 : aeval (mvpolyAlgHomDef_16 m) F ≠ 0), mvpolyDef_82 F →
    ∀ (b : Fin (m + 1)) (q : PrimeSpectrum ((intermediateFieldDerivationMvpolyDef_10 m N aux_sym_1508 F hF hadj h_step_1732).aux_sym_7565 b)),
      aux_sym_3112 _ b F ∈ q.asIdeal →
        ∃ l : Fin m, aux_sym_3112 _ b (pderiv (b.succAbove l) F) ∉ q.asIdeal

def intermediateFieldDerivationMvpolyDef_2 : Prop :=
  ∀ (m N : ℕ) (aux_sym_1508 : Module.Basis (Fin m) (mvpolyLocalizationDef_4 m)
      (Derivation ℚ (mvpolyLocalizationDef_4 m) (mvpolyLocalizationDef_4 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (mvpolyAlgHomDef_16 m)) = ⊤)
    (h_step_1732 : aeval (mvpolyAlgHomDef_16 m) F ≠ 0),
    (∀ i j : Fin m, aux_sym_1508 j (mvpolyAlgHomDef_16 m i.succ) = if i = j then 1 else 0) → mvpolyDef_82 F →
      m + 1 ≤ N → ∀ i : Fin (m + 1),
        (intermediateFieldDerivationMvpolyDef_10 m N aux_sym_1508 F hF hadj h_step_1732).prodDef_20 1 0 (auxDef_6991 m (N - (m + 1)) F i)

def auxDef_3492 : Prop :=
  derivationMatrixDetDef_14 → derivationMvpolyMatrixDef_2 → intermediateFieldDerivationMvpolyDef_7 → intermediateFieldDerivationMvpolyDef_2

def mvpolyAlgHomSubalgebraDef_3 : Prop :=
  ∀ (m : ℕ) (A : Subalgebra ℚ (mvpolyLocalizationDef_4 m)), A.FG →
    ∃ (G : MvPolynomial (Fin (m + 1)) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ y : Fin (m + 1) → ℤ, eval y G ≠ 0 → y 0 ≠ 0 ∧ ∃ φ : A →ₐ[ℚ] ℚ,
        ∀ (i : Fin m) (h : mvpolyAlgHomDef_16 m i.succ ∈ A), φ ⟨_, h⟩ = (y i.succ : ℚ) / y 0

def intermediateFieldDerivationMvpolyDef_6 : Prop :=
  ∀ (m N : ℕ) (aux_sym_1508 : Module.Basis (Fin m) (mvpolyLocalizationDef_4 m)
      (Derivation ℚ (mvpolyLocalizationDef_4 m) (mvpolyLocalizationDef_4 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (mvpolyAlgHomDef_16 m)) = ⊤)
    (h_step_1732 : aeval (mvpolyAlgHomDef_16 m) F ≠ 0) (y : Fin (m + 1) → ℤ),
    Finset.univ.gcd y = 1 → y 0 ≠ 0 → eval y F ≠ 0 →
      (intermediateFieldDerivationMvpolyDef_10 m N aux_sym_1508 F hF hadj h_step_1732).logSumDef_13 (F := ℚ)
          (fun i => (y i : ℚ) / y 0) = Real.log (aux_sym_9553 (eval y F).natAbs)

def AuxNs3836 : Prop :=
  ∀ (n e : ℕ) (y : Fin (n + 1) → ℤ) (s : ℚ), Finset.univ.gcd y = 1 → y 0 ≠ 0 → s ≠ 0 →
    Height.logHeight (fun i => ((y i : ℚ) / y 0) ^ e * s) = e * Real.log ((⨆ i, |y i| : ℤ) : ℝ)

def auxDef_10638 : Prop :=
  auxDef_7018 → derivationDef_109 → intermediateFieldDef_8 → mvpolyAevalDef_13 →
    intermediateFieldDerivationMvpolyDef_2 → mvpolyAlgHomSubalgebraDef_3 → intermediateFieldDerivationMvpolyDef_6 → AuxNs3836 →
      mvpolyFinsetEvalDef

def auxDef_5830 : Prop := mvpolyFinsetEvalDef → mvpolyFinsetEvalDef_6

end AuxNs3019.AuxNs3808

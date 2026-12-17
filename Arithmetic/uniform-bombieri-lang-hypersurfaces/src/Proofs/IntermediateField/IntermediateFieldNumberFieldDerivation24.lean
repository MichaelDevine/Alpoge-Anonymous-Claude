module
public import Proofs.MvPolynomial.MvpolyFinsetEval

@[expose] public section

namespace AuxNs3019.AuxNs1621

open aux_sym_4157 MvPolynomial NumberField Height IsDedekindDomain Module

def finsetSumDef_79 {m : ℕ} (x : Fin m → ℚ) : Prop :=
  ∑ i, x i = 1 ∧ ∀ T : Finset (Fin m), T.Nonempty → ∑ i ∈ T, x i ≠ 0

noncomputable def idealLogSumDef_3 {m : ℕ} (y : Fin (m + 1) → ℚ) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ))
    (_ : ∃ b, v.valuation ℚ (∏ c, y c) < v.valuation ℚ (y b) ^ (m + 1)),
    Real.log (Ideal.absNorm v.asIdeal)

def auxDef_6506 {m : ℕ} (s : Set (Fin m → ℚ)) : Prop :=
  ∃ κ c : ℝ, 0 ≤ κ ∧ ∀ x ∈ s, finsetSumDef_79 x →
    logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤
      κ * idealLogSumDef_3 (Fin.cons 1 x : Fin (m + 1) → ℚ) + c

noncomputable def matrixDef_211 {K : Type} [Field K] [CharZero K] {r m : ℕ}
    (D : Fin r → Derivation ℚ K K) (y : Fin m → K) (I : Fin r → Fin m) : K :=
  (Matrix.of fun i k => D k (y (I i)) / y (I i)).det

noncomputable def intermediateFieldDef_55 {K : Type} [Field K] [CharZero K] {ι : Type} (f : ι → K) :
    IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range fun p : ι × ι => f p.1 / f p.2)

def mvpolyIdealRingHomDef_39 {m : ℕ} (P : Ideal (MvPolynomial (Fin m) ℚ)) {K : Type} [Field K]
    [CharZero K] (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K) : Prop :=
  RingHom.ker ψ = P ∧ ∀ z : K, ∃ a b, ψ b ≠ 0 ∧ z = ψ a / ψ b

def idealRingHomDef_16 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (k : Type) [Field k] (aux_sym_3628 : Type)
    (ev : aux_sym_3628 → R →+* k) (B : Set aux_sym_3628 → Prop), B ∅ → (∀ s t, s ⊆ t → B t → B s) →
    (∀ s t, B s → B t → B (s ∪ t)) →
    (∀ P : Ideal R, P.IsPrime → ∃ G ∉ P, B {x | (∀ p ∈ P, ev x p = 0) ∧ ev x G ≠ 0}) →
    B Set.univ

def auxDef_3951 : Prop :=
  ∀ (m : ℕ) (s t : Set (Fin m → ℚ)), auxDef_6506 s → auxDef_6506 t → auxDef_6506 (s ∪ t)

def sumDef_234 : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), 1 ≤ m → ∑ i, a i = 0 → finsetSumDef_128 a →
    a 0 ≠ 0 ∧ finsetSumDef_79 fun j => -(a j.succ : ℚ) / a 0

def auxDef_2526 : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), a 0 ≠ 0 → Finset.univ.gcd a = 1 → ∀ i,
    Real.log |(a i : ℝ)| ≤ logHeight (Fin.cons 1 fun j => -(a j.succ : ℚ) / a 0 : Fin (m + 1) → ℚ)

def logProdDef : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), (∀ i, a i ≠ 0) →
    idealLogSumDef_3 (Fin.cons 1 fun j => -(a j.succ : ℚ) / a 0 : Fin (m + 1) → ℚ) ≤
      Real.log (aux_sym_9553 (∏ i, a i).natAbs)

def mvpolyIdealAlgHomDef_5 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)), P.IsPrime →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K),
      mvpolyIdealRingHomDef_39 P ψ

def intermediateFieldMvpolyIdealDef_4 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), mvpolyIdealRingHomDef_39 P ψ →
    IntermediateField.adjoin ℚ (Set.range fun j => ψ (X j)) = ⊤

def mvpolyIdealAlgHomDef_17 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), mvpolyIdealRingHomDef_39 P ψ →
    ∀ A : Subalgebra ℚ K, A.FG → ∃ G ∉ P, ∀ x : Fin m → ℚ, (∀ p ∈ P, eval x p = 0) →
      eval x G ≠ 0 → ∃ φ : A →ₐ[ℚ] ℚ, ∀ p (hp : ψ p ∈ A), φ ⟨ψ p, hp⟩ = eval x p

def mvpolyIdealAlgHomDef_10 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), mvpolyIdealRingHomDef_39 P ψ →
    ∀ (ι : Type) [Fintype ι] (f : ι → K), ∃ (num : ι → MvPolynomial (Fin m) ℚ)
      (den : MvPolynomial (Fin m) ℚ), den ∉ P ∧ ∀ i, ψ (num i) = f i * ψ den

def prodDef_54 : Prop :=
  ∀ (Q : Pair) (y : Fin (Q.M + 1) → ℚ), (∀ j, Q.g j = ∏ c, X c) → (∀ j, Q.deg j = Q.M + 1) →
    Nonempty (Fin Q.r) → Q.logSumDef_13 y = idealLogSumDef_3 y

def prodDef_36 : Prop :=
  ∀ (Q : Pair), (∀ j, Q.g j = ∏ c, X c) → ∀ w : Fin Q.n → Fin (Q.M + 1),
    Q.prodDef_20 1 0 (Q.aux_sym_10671 fun i => Q.x (w i))

def derivationMvpolyIdealDef : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), mvpolyIdealRingHomDef_39 P ψ → (∀ j, X j ∉ P) →
    ∀ (r : ℕ) (aux_sym_1508 : Basis (Fin r) K (Derivation ℚ K K))
      (num : (Fin r → Fin m) → MvPolynomial (Fin m) ℚ) (den : MvPolynomial (Fin m) ℚ),
      den ∉ P → (∀ I, ψ (num I) = matrixDef_211 aux_sym_1508 (fun j => ψ (X j)) I * ψ den) →
      ∀ ε > (0 : ℝ), ∃ G ∉ P, ∃ C : ℝ, ∀ x : Fin m → ℚ, (∀ p ∈ P, eval x p = 0) →
        eval x G ≠ 0 → logHeight (fun I => eval x (num I)) ≤
          idealLogSumDef_3 (Fin.cons 1 x : Fin (m + 1) → ℚ) +
            ε * logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) + C

def auxDef_3338 : Prop := auxDef_7018 → derivationMvpolyIdealDef

def auxDef_4265 : Prop :=
  intermediateFieldMvpolyIdealDef_4 → mvpolyIdealAlgHomDef_17 → prodDef_54 → prodDef_36 →
    auxDef_3338

def intermediateFieldDerivationDef_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (s : Set K), (∀ a ∈ s, D a = 0) →
    ∀ z ∈ IntermediateField.adjoin ℚ s, D z = 0

def intermediateFieldDerivationFinsetDef_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Finset K),
    IntermediateField.adjoin ℚ (s : Set K) = ⊤ → FiniteDimensional K (Derivation ℚ K K)

def auxDef_3663 : Prop :=
  intermediateFieldDerivationDef_5 → intermediateFieldDerivationFinsetDef_5

def matrixDetLinIndepDef_2 : Prop :=
  ∀ (K : Type) [Field K] (m r : ℕ) (M : Matrix (Fin m) (Fin r) K), LinearIndependent K M.transpose →
    ∃ I : Fin r → Fin m, (M.submatrix I id).det ≠ 0

def intermediateFieldDerivationDef_15 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (aux_sym_1508 : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → (∀ j, y j ≠ 0) →
    ∃ I : Fin r → Fin m, matrixDef_211 aux_sym_1508 y I ≠ 0 ∧ ∃ del : Basis (Fin r) K (Derivation ℚ K K),
      ∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0

def auxDef_10417 : Prop :=
  intermediateFieldDerivationDef_5 → matrixDetLinIndepDef_2 → intermediateFieldDerivationDef_15

def derivationDef_96 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (aux_sym_1508 : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K) (I : Fin r → Fin m) (del : Fin r → Derivation ℚ K K), (∀ j, y j ≠ 0) →
    matrixDef_211 aux_sym_1508 y I ≠ 0 → (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) →
    ∀ k j, del k (y j) / y j = matrixDef_211 aux_sym_1508 y (Function.update I k j) / matrixDef_211 aux_sym_1508 y I

def derivationDef_39 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K) (I : Fin r → Fin m)
    (del : Basis (Fin r) K (Derivation ℚ K K)), (∀ j, y j ≠ 0) →
    (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) → ∀ k k', ⁅del k, del k'⁆ = 0

def derivationAlgHomDef_10 : Prop :=
  ∀ (E A L : Type) [Field E] [CommRing A] [IsDomain A] [Algebra E A] [Field L] [Algebra A L]
    [Algebra E L] [IsScalarTower E A L] [IsFractionRing A L] (D : Derivation E A A),
    ∃ D' : Derivation E L L, ∀ a, D' (algebraMap A L a) = algebraMap A L (D a)

def derivationAlgHomDef : Prop :=
  ∀ (E F L : Type) [Field E] [Field F] [Field L] [CharZero F] [Algebra E F] [Algebra F L]
    [Algebra E L] [IsScalarTower E F L] [FiniteDimensional F L] (D : Derivation E F F),
    ∃ D' : Derivation E L L, ∀ a, D' (algebraMap F L a) = algebraMap F L (D a)

def intermediateFieldDerivationFinsetDef_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Finset K),
    IntermediateField.adjoin ℚ (s : Set K) = ⊤ → ∀ E : IntermediateField ℚ K,
      ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ e ∈ E, D e = 0

def auxDef_9260 : Prop :=
  derivationAlgHomDef_10 → derivationAlgHomDef → intermediateFieldDerivationFinsetDef_4

def derivationSumDef_18 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K)
    (del : Fin r → Derivation ℚ K K), (∀ j, y j ≠ 0) → (∀ k k', ⁅del k, del k'⁆ = 0) →
    ∀ c c' : Fin r → K, (∀ k j, ∑ i, c i * del i (del k (y j) / y j) = 0) →
      (∀ k j, ∑ i, c' i * del i (del k (y j) / y j) = 0) →
      ∀ k j, ∑ i, (∑ i', c' i' * del i' (c i)) * del i (del k (y j) / y j) = 0

def derivationSubmoduleSumDef : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (del : Fin r → Derivation ℚ K K)
    (W : Submodule K (Fin r → K)), W ≠ ⊥ →
    (∀ c ∈ W, ∀ c' ∈ W, (fun i => ∑ i', c' i' * del i' (c i)) ∈ W) →
    ∃ c ∈ W, (∃ k, c k = 1) ∧ ∀ i, ∑ i', c i' * del i' (c i) = 0

def finsetSumDef_58 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (m : ℕ) (w z : Fin m → K),
    (∀ t : ℕ, 1 ≤ t → ∑ j, w j ^ t * z j = 0) →
    ∀ v : K, v ≠ 0 → ∑ j ∈ Finset.univ.filter (fun j => w j = v), z j = 0

def derivationFinsetSumDef_6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K)
    (del : Fin r → Derivation ℚ K K) (I : Fin r → Fin m), (∀ j, y j ≠ 0) →
    (∀ k k', ⁅del k, del k'⁆ = 0) →
    (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) → ∑ j, y j = 1 →
    ∀ c : Fin r → K, c ≠ 0 → (∀ k j, ∑ i, c i * del i (del k (y j) / y j) = 0) →
      ∃ T : Finset (Fin m), T.Nonempty ∧ ∑ j ∈ T, y j = 0

def auxDef_5501 : Prop :=
  derivationSumDef_18 → derivationSubmoduleSumDef → finsetSumDef_58 → derivationFinsetSumDef_6

def intermediateFieldDerivationFinsetDef_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (aux_sym_1508 : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → ∑ j, y j = 1 →
    (∀ T : Finset (Fin m), T.Nonempty → ∑ j ∈ T, y j ≠ 0) →
    (∃ I, matrixDef_211 aux_sym_1508 y I ≠ 0) ∧ Algebra.IsAlgebraic (intermediateFieldDef_55 (matrixDef_211 aux_sym_1508 y)) K

def auxDef_10722 : Prop :=
  intermediateFieldDerivationDef_15 → derivationDef_96 → derivationDef_39 → intermediateFieldDerivationFinsetDef_4 → derivationFinsetSumDef_6 →
    intermediateFieldDerivationFinsetDef_3

def mvpolyAevalSumDef_6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (f : ι → K) (i₀ : ι),
    f i₀ ≠ 0 → Algebra.IsAlgebraic (intermediateFieldDef_55 f) K → ∀ z : K,
      ∃ (e d : ℕ) (A : Fin (d + 1) → MvPolynomial ι ℚ), (∀ t, (A t).IsHomogeneous e) ∧
        ∑ t, aeval f (A t) * z ^ (t : ℕ) = 0 ∧ aeval f (A (Fin.last d)) ≠ 0

def sumDef_27 : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℚ) (z : ℚ), c (Fin.last d) ≠ 0 →
    ∑ t, c t * z ^ (t : ℕ) = 0 → logHeight₁ z ≤ logHeight c

def sumDef_130 : Prop :=
  ∀ (m : ℕ) (x : Fin m → ℚ),
    logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤ ∑ j, logHeight₁ (x j)

def AuxNs337 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), mvpolyIdealRingHomDef_39 P ψ →
    ∀ (ι : Type) [Fintype ι] (f : ι → K) (i₀ : ι), f i₀ ≠ 0 →
      Algebra.IsAlgebraic (intermediateFieldDef_55 f) K →
      ∀ (num : ι → MvPolynomial (Fin m) ℚ) (den : MvPolynomial (Fin m) ℚ), den ∉ P →
        (∀ i, ψ (num i) = f i * ψ den) → ∃ (e : ℕ) (C : ℝ), ∃ G ∉ P, ∀ x : Fin m → ℚ,
          (∀ p ∈ P, eval x p = 0) → eval x G ≠ 0 →
            logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤
              e * logHeight (fun i => eval x (num i)) + C

def AuxNs3336 : Prop := mvpolyAevalSumDef_6 → sumDef_27 → sumDef_130 → AuxNs337

def AuxNs2469 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)), P.IsPrime →
    ∃ G ∉ P, auxDef_6506 {x | (∀ p ∈ P, eval x p = 0) ∧ eval x G ≠ 0}

def auxDef_10782 : Prop := auxDef_7018 → AuxNs2469

def auxDef_5694 : Prop :=
  mvpolyIdealAlgHomDef_5 → intermediateFieldMvpolyIdealDef_4 → intermediateFieldDerivationFinsetDef_5 →
    intermediateFieldDerivationFinsetDef_3 → mvpolyIdealAlgHomDef_10 → auxDef_3338 → AuxNs337 → auxDef_10782

def auxDef_2294 : Prop :=
  idealRingHomDef_16 → auxDef_3951 → sumDef_234 → auxDef_2526 → logProdDef →
    auxDef_10782 → auxDef_10766

end AuxNs3019.AuxNs1621

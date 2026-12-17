module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField MvPolynomial

def AuxNs2284 : Prop := ∀ (S : AuxNs1802) (m : ℕ), m ≠ 0 → {p : S.G.AuxStruct13 S.E | m • p = 0}.Finite

def AuxNs2887 : Prop :=
  ∀ (S : AuxNs1802) (H : AddSubgroup (S.G.AuxStruct13 S.E)), (∀ p : S.G.AuxStruct13 S.E, S.mvpolyAevalDef_87 H p → p ∈ H) →
    ∃ H₀, S.AuxNs3413 H₀ H

def AuxNs4302 : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.AuxStruct13 K),
    S.AuxNs48 P → (∀ p : S.G.AuxStruct13 S.E, S.mvpolyAevalDef_87 (S.aux_sym_9847 P) p → p ∈ S.aux_sym_9847 P) ∧
      ∀ (A : Set (S.G.AuxStruct13 S.E)) (U : Finset (S.G.AuxStruct13 S.E)), S.auxDef_7163 P A → (∀ u ∈ U, u ∉ S.aux_sym_9847 P) →
        S.auxDef_7163 P {p ∈ A | ∀ u ∈ U, p + u ∉ S.aux_sym_2671 P}

def AuxNs4813 : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.AuxStruct13 K)
    (δ : S.G.AuxStruct13 L), S.AuxNs48 P → S.AuxNs5559 P δ → ∀ c ∈ S.aux_sym_2671 δ, ∀ c' ∈ S.aux_sym_2671 δ, c - c' ∈ S.aux_sym_9847 P

def AuxNs4208 : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.AuxStruct13 K)
    (δ : S.G.AuxStruct13 L), S.AuxNs48 P → S.mvpolyAevalDef_87 (S.aux_sym_9847 P) δ → S.AuxNs5559 P δ

def AuxNs2865 : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.AuxStruct13 K),
    ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧
      (∀ τ ∈ F.fixingSubgroup, ∀ p, p ∈ S.aux_sym_2671 P ↔ S.aux_sym_47 τ p ∈ S.aux_sym_2671 P) ∧
      ∀ A A' : Set (S.G.AuxStruct13 S.E), S.mvpolyAevalDef_87 A P → (∀ p ∈ A, ∃ τ ∈ F.fixingSubgroup, S.aux_sym_47 τ p ∈ A') →
        S.mvpolyAevalDef_87 A' P

def auxDef_1888 : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.AuxStruct13 K),
    S.AuxNs48 P → ∀ S₀ G₀, S.AuxNs3413 S₀ (S.aux_sym_9847 P) → S.AuxNs3413 G₀ ⊤ →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.auxDef_5983 o e → (0 : S.G.AuxStruct13 S.E).AuxNs346 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), n ≠ 0 ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ p ∈ G₀, ∀ x, p.AuxNs346 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.AuxStruct13 S.E, p'.AuxNs346 (fun l => eval x (f l)) ∧
        p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).AuxNs346 y → y o = 1 → eval y (f o) ≠ 0 → p'.AuxNs346 fun l => eval y (f l)

def AuxNs828 : Prop := intermediateFieldDerivationMvpolyDef_5 → AuxNs1690 → AuxNs386 → AuxNs4813 → AuxNs4208 → auxDef_1888

def AuxNs5537 : Prop :=
  ∀ (S : AuxNs1802) (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (n p : ℕ) (η : Fin n → S.G.AuxStruct13 L) (lam : Fin p → Fin S.ω.g → S.E),
    let w := fun (D : Derivation S.E L L) (i : Fin n × Fin p) => ∑ a, lam i.2 a • S.derivationDef_128 D (η i.1) a
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin n × Fin p → S.E,
        (∀ v : Fin n × Fin p → S.E, (∃ D, w D = fun i => algebraMap S.E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L),
          (∀ j, IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (t j) ∧
            IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j)

def algHomEventuallyFilterDef_2 : Prop :=
  ∀ (S : AuxNs1802) (I : Type) (𝒰 : Ultrafilter I), ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (g : (I → S.E) →ₐ[S.E] L) (γ : (I → S.G.AuxStruct13 S.E) →+ S.G.AuxStruct13 L),
    Function.Surjective g ∧ (∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) ∧
    (∀ (t : I → S.G.AuxStruct13 S.E) (x : I → Fin (S.r + 1) → S.E), (∀ᶠ i in (𝒰 : Filter I), (t i).AuxNs346 (x i)) →
      (γ t).AuxNs346 fun l => g fun i => x i l) ∧
    (∀ t, ∀ᶠ i in (𝒰 : Filter I), t i ∈ S.aux_sym_2671 (γ t)) ∧
    ∀ σ : S.E ≃ₐ[S.k] S.E, ∃ s : L ≃ₐ[S.k] L, (∀ a, s (g a) = g fun i => σ (a i)) ∧
      ∀ t, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (γ t) = γ fun i => S.aux_sym_47 σ (t i)

def matrixSubmoduleRingHomDef_3 : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∃ j : ℕ, j ≠ 0 ∧
      ∀ T : Submodule E (n → E), (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, ((A ^ j).map (algebraMap ℚ E)).mulVec v ∈ T

def galoisIntermediateFieldPolyDef_4 : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.AuxStruct13 K),
    S.AuxNs48 P → ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧ ∀ σ ∈ F.fixingSubgroup,
      ∀ Φ : Polynomial ℤ, Φ ≠ 0 → ∀ A, S.auxDef_7163 P A → (∀ t ∈ A, Polynomial.aeval (S.aux_sym_47 σ) Φ t ∈ S.aux_sym_9847 P) →
        ∃ (j : ℕ) (c : S.G.AuxStruct13 S.E), j ≠ 0 ∧ S.auxDef_7163 P {t ∈ A | (S.aux_sym_47 σ ^ j) t - t - c ∈ S.aux_sym_9847 P}

def AuxNs2606 : Prop :=
  AuxNs2865 → AuxNs4813 → AuxNs4208 → AuxNs5537 → algHomEventuallyFilterDef_2 → matrixSubmoduleRingHomDef_3 → galoisIntermediateFieldPolyDef_4

def galoisIntermediateFieldFinsetDef (R : ℕ) : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.AuxStruct13 K),
    S.AuxNs48 P → ∀ S₀ ≤ S.aux_sym_9847 P, AuxNs53 S₀ → ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F →
    ∀ (T : Finset S.E) (A : Set (S.G.AuxStruct13 S.E)), S.auxDef_7163 P A →
      (∀ x ∈ A, (∀ τ ∈ F.fixingSubgroup, S.aux_sym_47 τ (R • x) - R • x ∈ S₀) ∧
        ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.Integral O (R • x)) → S.AuxNs5559 P P

def AuxNs3120 : Prop :=
  intermediateFieldDerivationMvpolyDef_5 → intermediateFieldDerivationMvpolyDef_4 → AuxNs1174 → intermediateFieldNumberFieldDerivationDef_2 → AuxNs2865 → galoisIntermediateFieldFinsetDef 1

def AuxNs855 : Prop := galoisIntermediateFieldFinsetDef 1 → ∀ R, R ≠ 0 → galoisIntermediateFieldFinsetDef R

end AuxNs3019.AuxNs3294

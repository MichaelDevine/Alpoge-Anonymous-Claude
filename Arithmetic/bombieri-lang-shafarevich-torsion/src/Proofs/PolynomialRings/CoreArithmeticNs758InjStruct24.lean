module
public import Proofs.PolynomialRings.CoreArithmeticNs758ConvexMeasure208

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

def InjStruct24 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K], Function.Injective (algebraMap R K) →
    ∀ h : R, h ≠ 0 → IsLocalization.Away h (matrixLinearDef_4 K h) ∧ ∀ h', h' ∣ h → matrixLinearDef_4 K h' ≤ matrixLinearDef_4 K h

def IsPolynomialRingsExistsPred86 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι),
    ∃ e : B ⊗[A] artin_galois_eq_lem_7100 A y c ≃ₐ[B] artin_galois_eq_lem_7100 B y c, ∀ t : artin_galois_eq_lem_7100 A y c, (e ((1 : B) ⊗ₜ[A] t) : K) = t

def IsPolynomialRingsEqPred600 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    (∀ c, Algebra.Smooth A (artin_galois_eq_lem_7100 A y c) → Algebra.Smooth B (artin_galois_eq_lem_7100 B y c)) ∧
    (∀ (L : Type) [CommRing L] [Algebra A L] [Algebra B L] [IsScalarTower A B L],
      IsPolynomialRingsMemPred32 A L y → IsPolynomialRingsMemPred32 B L y) ∧
    ∀ (L : Type) [CommRing L] (c : ι) (x : B →+* L) (e : artin_galois_eq_lem_7100 A y c →+* L),
      (∀ a, e (algebraMap A _ a) = x (algebraMap A B a)) →
        ∃ e' : artin_galois_eq_lem_7100 B y c →+* L, ∀ b, e' (algebraMap B _ b) = x b

def IsPolynomialRingsEqPred1038 : Prop := IsPolynomialRingsExistsPred86 → IsPolynomialRingsEqPred600

def IsDerivExistsPred2 : Prop :=
  ∀ (A B K ι ν : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (g : ℕ) (y : ι → K)
    (P : SchemesCurvesNs168 A ν g y), ∃ P' : SchemesCurvesNs168 B ν g y,
      (∀ j f, P'.deriv j f = P.deriv j f) ∧ P'.val_fld_3646 = P.val_fld_3646 ∧ P'.volume = P.volume ∧
      (∀ E, P'.minor E = algebraMap A B (P.minor E)) ∧ ∀ c, P.IsDerivSumEqZeroPred c → P'.IsDerivSumEqZeroPred c

def IsPolynomialRingsEqPred652 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    primePrimeDef B y = mvpolyPolyIdealDef_150 A B y ∧ (IsMvpolyPolyIdealEqZeroPred10 A y → IsMvpolyPolyIdealEqZeroPred10 B y)

def IsSumExistsPred60 : Prop :=
  ∀ (A B K ι J : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [Fintype J] (M : Submonoid A) [IsLocalization M B]
    (y : ι → K) (m : ℕ) (l : J → abs_exists_lem_108 A y m →ₗ[A] A),
    (∃ s : J → abs_exists_lem_108 A y m, ∀ t, t = ∑ j, l j t • s j) →
      ∃ l' : J → abs_exists_lem_108 B y m →ₗ[B] B,
        (∀ j (t : K) (ht : t ∈ abs_exists_lem_108 A y m), ∃ ht' : t ∈ abs_exists_lem_108 B y m,
          l' j ⟨t, ht'⟩ = algebraMap A B (l j ⟨t, ht⟩)) ∧
        ∃ s : J → abs_exists_lem_108 B y m, ∀ t, t = ∑ j, l' j t • s j

def IsFinrankInjLePred : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [Finite ι] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (m r : ℕ),
    Function.Injective (algebraMap A K) → Function.Injective (algebraMap B K) →
    Module.finrank A (abs_exists_lem_108 A y m) = r → Module.rank B (abs_exists_lem_108 B y m) ≤ r

def IsPolynomialRingsEqPred950 : Prop :=
  ∀ (A B σ : Type) [CommRing A] [CommRing B] [Algebra A B] [Fintype σ] [DecidableEq σ]
    (M : Submonoid A) [IsLocalization M B] (f : σ → A) (W : A), SchemesCurvesNs160 ℤ f W →
      Nonempty (SchemesCurvesNs160 ℤ (fun i => algebraMap A B (f i)) (algebraMap A B W))

end Arithmetic2.AbelianHeights.CoreArithmeticNs758

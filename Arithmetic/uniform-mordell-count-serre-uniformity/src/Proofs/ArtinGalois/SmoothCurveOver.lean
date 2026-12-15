import Proofs.ArtinGalois.ArtinGaloisNs386ArtinGaloisNs2500
import Proofs.ArtinGalois.SmoothCurveArtinGaloisExists

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood Module IntermediateField Filter Polynomial TensorProduct KaehlerDifferential
open scoped LaurentSeries

section
variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K]

abbrev Over (W : ValuationSubring K) : Prop := ∀ c : R, algebraMap R K c ∈ W

def convex_measure_eq_lem_122 (t : K) : Subalgebra R K := (integralClosure (Algebra.adjoin R {t}) K).restrictScalars R

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure ArtinGaloisStruct650 (A : Subalgebra k K) : Prop where
  finiteType : Algebra.FiniteType k A
  val_fld_3698 : IsDedekindDomain A
  fraction : IsFractionRing A K

def CoreArithmeticNs150 (A B : Subalgebra k K) : Prop := ArtinGaloisStruct650 A ∧ ArtinGaloisStruct650 B ∧
  ∀ W : ValuationSubring K, Over k W → (A : Set K) ⊆ W ∨ (B : Set K) ⊆ W

abbrev Quot (M N : Submodule k K) : Type := M ⧸ N.submoduleOf M

abbrev H (A B : Subalgebra k K) : Type := Quot (A ⊔ B).toSubmodule (A.toSubmodule ⊔ B.toSubmodule)

variable (k)

def core_arithmetic_mem_lem_4 (Q : ValuationSubring K) (τ : K) : Submodule k K := Submodule.span k {f | Q.valuation f ≤ Q.valuation τ}

def finrankDef_16 (Q : ValuationSubring K) (τ : K) : ℕ := finrank k (Quot (core_arithmetic_mem_lem_4 k Q 1) (core_arithmetic_mem_lem_4 k Q τ))

def IsMvpolyPolyMatrixIffPred4 (τ : ValuationSubring K → K) (S : Finset (ValuationSubring K)) : Prop := (∀ Q ∈ S, Over k Q) ∧
  ∀ Q, Over k Q → τ Q ≠ 0 ∧ τ Q ∈ Q ∧ (Q.valuation (τ Q) < 1 ↔ Q ∈ S)

def finrank_submodule_iff_of_ideal_lem (τ : ValuationSubring K → K) (m : ℕ) : Submodule k K :=
  Submodule.span k {y | ∀ Q, Over k Q → τ Q ^ m * y ∈ Q}

def IsDerivCoeffExistsPred2 (t : K) : Prop := Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ K

def TorusFourierNs6 (t s : K) : Prop := ∀ f ∈ convex_measure_eq_lem_122 k t, (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}

end

def IsMatrixLinearPropPred10 (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K], IsArtinGaloisExistsPred16 k K → P k K

def SchemesCurvesNs322 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => (∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) ∧
  (∃ t : K, IsDerivCoeffExistsPred2 k t) ∧ ∀ t : K, IsDerivCoeffExistsPred2 k t → Function.Bijective fun s : K => s • D k K t

def ValAbsStruct8 : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  (∀ C, A ≤ C → ∀ f, (∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) → f ∈ C) ∧
  (∀ f, {W : ValuationSubring K | (A : Set K) ⊆ W ∧ f ∉ W}.Finite) ∧ ∀ W : ValuationSubring K, (A : Set K) ⊆ W →
    (∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) ∧ (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W)

def CoreArithmeticNs2976 : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  ∀ (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K), (∀ P ∈ S, (A : Set K) ⊆ P) →
    ∃ f, (∀ P ∈ S, c * (f - a P) ∈ P) ∧ ∀ P ∉ S, (A : Set K) ⊆ P → f ∈ P

def IsFinrankSubmoduleValIffPred : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∀ t : K, Transcendental k t → CoreArithmeticNs150 (convex_measure_eq_lem_122 k t) (convex_measure_eq_lem_122 k t⁻¹) ∧
  (∀ W : ValuationSubring K, Over k W → ((convex_measure_eq_lem_122 k t : Set K) ⊆ W ↔ t ∈ W)) ∧
  (∀ f, f ∈ convex_measure_eq_lem_122 k t ⊔ convex_measure_eq_lem_122 k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ convex_measure_eq_lem_122 k t) ∧
  (∀ m f, f ∈ IsSubmoduleCoeffWittLtPred k t m ↔ ∀ W : ValuationSubring K, Over k W → W.valuation f ≤ max 1 (W.valuation t) ^ m) ∧
  finrank k (Quot (convex_measure_eq_lem_122 k t).toSubmodule ((convex_measure_eq_lem_122 k t).toSubmodule.map (LinearMap.mulLeft k t))) = finrank k⟮t⟯ K

def WittSubspaceNs360 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => (∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite) ∧
  (∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f) ∧
  FiniteDimensional k (algebraicClosure k K) ∧ ∀ W : ValuationSubring K, Over k W →
    (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W) ∧ ∀ τ : K, (∀ f, f ∈ core_arithmetic_mem_lem_4 k W τ ↔ W.valuation f ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (Quot (core_arithmetic_mem_lem_4 k W 1) (core_arithmetic_mem_lem_4 k W τ)))

def PolynomialRingsNs88 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∀ A B A' B' : Subalgebra k K, CoreArithmeticNs150 A B → CoreArithmeticNs150 A' B' →
  Nonempty (H A B ≃ₗ[k] H A' B')

def IsMatrixMatrixEqPred : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => IsFunctionField k K → ∀ t : K, Transcendental k t →
  FiniteDimensional k (H (convex_measure_eq_lem_122 k t) (convex_measure_eq_lem_122 k t⁻¹)) ∧ ∀ᶠ m in atTop,
    finrank k (IsSubmoduleCoeffWittLtPred k t m) + finrank k (H (convex_measure_eq_lem_122 k t) (convex_measure_eq_lem_122 k t⁻¹)) = m * finrank k⟮t⟯ K + 1

def CoreArithmeticNs2216 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∀ (t : K) (N : Submodule k K), IsDerivCoeffExistsPred2 k t →
  (∀ s, s ∈ N ↔ TorusFourierNs6 k t s ∧ TorusFourierNs6 k t⁻¹ (t ^ 2 * s)) → Nonempty (N ≃ₗ[k] Dual k (H (convex_measure_eq_lem_122 k t) (convex_measure_eq_lem_122 k t⁻¹)))

def AbelianHeightsNs20 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∀ (t : K) (W : ValuationSubring K), IsDerivCoeffExistsPred2 k t → Over k W →
  t ∈ W → ∃ x ∈ convex_measure_eq_lem_122 k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
    ∀ b ∈ convex_measure_eq_lem_122 k t, u * b ∈ Algebra.adjoin k {t, x}

def IsFinrankDerivNatDegIffPred : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∀ (t x : K) (W : ValuationSubring K) (f : k[X][X]), IsDerivCoeffExistsPred2 k t →
  Over k W → t ∈ W → x ∈ W → f.Monic → f.natDegree = finrank k⟮t⟯ K → aevalAeval t x f = 0 →
  (∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧ u * y ∈ Algebra.adjoin k {t, x}) →
    ∀ s : K, s • D k K t ∈ formsOn k (W : Set K) ↔ s * aevalAeval t x (derivative f) ∈ W

def WittSubspaceNs276 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∀ t s : K, IsDerivCoeffExistsPred2 k t →
  (TorusFourierNs6 k t s ↔ ∀ W : ValuationSubring K, Over k W → t ∈ W → s • D k K t ∈ formsOn k (W : Set K))

def FinrankStruct116 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ g, IsFinrankEventuallyPred k K g ↔ IsFunctionField k K ∧ finrank k (core_arithmetic_eq_lem_2900 k K) = g) ∧ (IsFunctionField k K →
    FiniteDimensional k (core_arithmetic_eq_lem_2900 k K) ∧ ∀ A B : Subalgebra k K, CoreArithmeticNs150 A B →
      FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (core_arithmetic_eq_lem_2900 k K))

def IsArtinGaloisEqPred2192 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∀ A : Subalgebra k K, ArtinGaloisStruct650 A → Algebra.Smooth k A ∧
  RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap k A)

def CoreArithmeticNs184 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => IsFunctionField k K →
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (Ω ⊗[k] K)

def IsArtinGaloisPropPred100 (P : ∀ (k K k' K' : Type) [Field k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'], Prop) : Prop :=
  ∀ (k K k' K' : Type) [Field k] [PerfectField k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'],
    IsFunctionField k K → Algebra.IsAlgebraic k k' → adjoin k' (Set.range (algebraMap K K')) = ⊤ → P k K k' K'

def IsFinrankEqPred18 : Prop := IsArtinGaloisPropPred100 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => Algebra.IsPushout k K k' K' ∧
  IsFunctionField k' K' ∧ ∀ φ : K, Transcendental k φ →
    Transcendental k' (algebraMap K K' φ) ∧ finrank k'⟮algebraMap K K' φ⟯ K' = finrank k⟮φ⟯ K

def IsArtinGaloisEqPred760 : Prop := IsArtinGaloisPropPred100 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ g, IsFinrankEventuallyPred k K g → IsFinrankEventuallyPred k' K' g

def CoreArithmeticNs1800 : Prop := ∀ (k K k' : Type) [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k'],
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Algebra k' K') (_ : Algebra k K') (_ : IsScalarTower k K K')
    (_ : IsScalarTower k k' K'), adjoin k' (Set.range (algebraMap K K')) = ⊤

def IsInfPlaceFinPlaceMatrixExistsPred2 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => IsFunctionField k K → ∀ Q : ValuationSubring K, Over k Q → Q ≠ ⊤ →
  ∃ y ∉ Q, ∀ Q' ≠ Q, Over k Q' → y ∈ Q'

def CombinatoricsGraphNs20 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∃ c : ℕ, ∀ (τ : ValuationSubring K → K) S (m : ℕ), IsMvpolyPolyMatrixIffPred4 k τ S →
  FiniteDimensional k (finrank_submodule_iff_of_ideal_lem k τ m) ∧ finrank k (finrank_submodule_iff_of_ideal_lem k τ m) ≤ c + m * ∑ Q ∈ S, finrankDef_16 k Q (τ Q)

def IsFinrankSumExistsPred12 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => IsFunctionField k K → ∀ (τ : ValuationSubring K → K) S,
  IsMvpolyPolyMatrixIffPred4 k τ S → S.Nonempty → ∃ (e : ℕ) (y : K), 0 < e ∧ Transcendental k y ∧
    finrank k⟮y⟯ K ≤ e * ∑ Q ∈ S, finrankDef_16 k Q (τ Q) ∧ ∀ m, IsSubmoduleCoeffWittLtPred k y m = finrank_submodule_iff_of_ideal_lem k τ (e * m)

def IsFinrankLePred26 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∀ (ψ : K) (m : ℕ), Transcendental k ψ →
  FiniteDimensional k (IsSubmoduleCoeffWittLtPred k ψ m) ∧ (0 < m → finrank k⟮ψ ^ m⟯ K = m * finrank k⟮ψ⟯ K) ∧
    ∀ φ ∈ IsSubmoduleCoeffWittLtPred k ψ m, Transcendental k φ → finrank k⟮φ⟯ K ≤ m * finrank k⟮ψ⟯ K

def ArtinGaloisStruct568 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], (∀ P ∈ card_le_lem_860 k K,
  IsDiscreteValuationRing P → ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, ∃ P ∈ card_le_lem_860 k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P

def DegreeLe : Prop := ∀ (k K κ L : Type) [Field k] [Field K] [Algebra k K] [Field κ] [Field L] [Algebra κ L]
  (V : ValuationSubring K) (ρ : V →+* L) (φ : V), Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap k K).range} ⊆ (algebraMap κ L).range → Transcendental κ (ρ φ) → Transcendental k φ.1 ∧
    (FiniteDimensional k⟮φ.1⟯ K → FiniteDimensional κ⟮ρ φ⟯ L ∧ finrank κ⟮ρ φ⟯ L ≤ finrank k⟮φ.1⟯ K)

def IsMatrixLinearExistsPred6 : Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')
  (g : ℕ), (IsFinrankEventuallyPred k K' g → IsFinrankEventuallyPred k K g) ∧
    (∀ w : AbsoluteValue k ℝ, IsFinrankSurjAbsIffPred K' g w → IsFinrankSurjAbsIffPred K g w) ∧
    ∀ j : K' →ₐ[k] k⸨X⸩, regularOff (j.comp (e : K →ₐ[k] K')) = regularOff j

def ArtinGaloisNs634 : Prop := ∀ (F K k L : Type) [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
  [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosure F k]
  (g : ℕ) (w : NumberField.FinitePlace F), adjoin k (Set.range (algebraMap K L)) = ⊤ → IsFinrankEventuallyPred F K g →
  IsFinrankSurjAbsIffPred K g w.1 → ∃ (coreArithmeticDef_352 MatrixLinearNs380 : Type) (_ : Field coreArithmeticDef_352) (_ : Field MatrixLinearNs380) (_ : Algebra coreArithmeticDef_352 MatrixLinearNs380) (_ : IsAlgClosed coreArithmeticDef_352)
    (W : ValuationSubring L) (ρ : W →+* MatrixLinearNs380) (τ : W.comap (algebraMap k L) →+* coreArithmeticDef_352) (x : W), Function.Surjective ρ ∧
    Function.Surjective τ ∧ (∀ a : W.comap (algebraMap k L), ρ ⟨algebraMap k L a, a.2⟩ = algebraMap coreArithmeticDef_352 MatrixLinearNs380 (τ a)) ∧
    (∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1) ∧ IsFinrankEventuallyPred coreArithmeticDef_352 MatrixLinearNs380 g ∧ x.1 ∈ (algebraMap K L).range ∧
    Transcendental coreArithmeticDef_352 (ρ x) ∧ finrank coreArithmeticDef_352⟮ρ x⟯ MatrixLinearNs380 = finrank k⟮x.1⟯ L ∧
    adjoin coreArithmeticDef_352 (ρ '' {f | f.1 ∈ (algebraMap K L).range}) = ⊤

end Arithmetic2.SmoothCurve

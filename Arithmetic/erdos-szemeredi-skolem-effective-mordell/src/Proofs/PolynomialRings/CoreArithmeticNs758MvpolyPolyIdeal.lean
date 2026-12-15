module
public import Proofs.PolynomialRings.CoreArithmeticNs758ConvexMeasure208

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

def IsMvpolyPolyIdealEqPred2 : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] [Algebra B T] [LinearOrder ι]
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 𝔞 (Unit →₀ T)) (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 𝔞 (Unit →₀ T)) q m →
      IsMvpolyPolyPropPred98 (𝔞.map (MvPolynomial.map (algebraMap B T))) q m

def IsInjEqPred8 : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] (y : ι → K) (j : T →ₐ[B] L), Function.Injective j →
    (∀ c, Module.Flat B (artin_galois_eq_lem_7100 B y c)) → IsPolynomialRingsMemPred32 B L y → IsPolynomialRingsMemPred32 B T y

def IsPolynomialRingsNeZeroPred54 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K),
    (∀ a, y a ≠ 0) → IsPolynomialRingsMemPred32 B T y → IsInjNeZeroPred2 B T y

def IsPolynomialRingsExistsPred88 : Prop :=
  ∀ (B K ι T A : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing A] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι) (x : T →+* A) (e : artin_galois_eq_lem_7100 B y o →+* A),
    IsInjNeZeroPred2 B T y → (∀ b, e (algebraMap B _ b) = x (algebraMap B T b)) →
      ∃ e' : mvpolyPolyIdealDef_158 T (polynomialRingsDef_374 B T hy o) o →+* A, ∀ w, e' (algebraMap T _ w) = x w

def IsPolynomialRingsNeZeroPred14 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (c : ι), (∀ a, y a ≠ 0) → IsMvpolyPolyIdealEqZeroPred10 B y →
    RingHom.ker (aeval (R := T) fun a =>
      (1 : T) ⊗ₜ[B] (⟨_, submodule_abs_mem_lem_46 y a c⟩ : artin_galois_eq_lem_7100 B y c)) =
        mvpolyPolyIdealDef_150 B T y ⊔ Ideal.span {X c - 1}

def PolynomialRingsNs1824 : Prop :=
  ∀ (T ι : Type) [CommRing T] (𝔟 : Ideal (MvPolynomial ι T)) (c : ι) (d : ℕ)
    (G : MvPolynomial ι T), (∀ H ∈ 𝔟, ∀ m, homogeneousComponent m H ∈ 𝔟) → G.IsHomogeneous d →
    G ∈ 𝔟 ⊔ Ideal.span {X c - 1} → ∃ N : ℕ, X c ^ N * G ∈ 𝔟

def IsMvpolyPolyIdealMemPred4 : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] (φ : B →+* T) (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ H ∈ 𝔞, ∀ m, homogeneousComponent m H ∈ 𝔞) →
      ∀ H ∈ 𝔞.map (MvPolynomial.map φ), ∀ m, homogeneousComponent m H ∈ 𝔞.map (MvPolynomial.map φ)

def IsPolynomialRingsNeZeroPred8 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι), IsMvpolyPolyIdealEqZeroPred10 B y → IsInjNeZeroPred2 B T y →
      MvpolyPolyIdealStruct80 (mvpolyPolyIdealDef_150 B T y) (polynomialRingsDef_374 B T hy o)

def IsPolynomialRingsEqPred1000 : Prop :=
  IsPolynomialRingsNeZeroPred14 → PolynomialRingsNs1824 → IsMvpolyPolyIdealMemPred4 → IsPolynomialRingsNeZeroPred8

def IsMvpolyPolyInjNeZeroPred2 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ), IsMvpolyPolyIdealEqZeroPred10 B y →
    (∀ G : MvPolynomial ι T, G.IsHomogeneous m →
      aeval (fun a => (polynomialRingsDef_374 B T hy o a : T ⊗[B] convexMeasureDef_208 B y)) G = 0 →
        G ∈ mvpolyPolyIdealDef_150 B T y) →
      Function.Injective ((polynomialRingsDef_474 B y o m).baseChange T)

def IsMvpolyPolyIffPred30 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ) (z : T ⊗[B] convexMeasureDef_208 B y),
    (z ∈ LinearMap.range ((polynomialRingsDef_474 B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (polynomialRingsDef_374 B T hy o a : T ⊗[B] convexMeasureDef_208 B y)) G = z) ∧
    (z ∈ LinearMap.range ((polynomialRingsDef_474 B y o m).baseChange T) → ∀ c,
      (((polynomialRingsDef_374 B T hy o c)⁻¹ : (T ⊗[B] convexMeasureDef_208 B y)ˣ) : T ⊗[B] convexMeasureDef_208 B y) ^ m * z ∈
        mvpolyPolyIdealDef_158 T (polynomialRingsDef_374 B T hy o) c)

def IsInjNeZeroPred10 : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] [Fintype ι] [LinearOrder ι] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι)
    (n : ℕ) (j : T →ₐ[B] L) (e : artin_galois_eq_lem_7100 B y o →+* L), Function.Injective j →
    (∀ b, e (algebraMap B _ b) = algebraMap B L b) → IsMvpolyPolyIdealEqZeroPred10 B y →
    (∀ c, Module.Flat B (artin_galois_eq_lem_7100 B y c)) → IsPolynomialRingsMemPred32 B L y →
    (∀ q m, n ≤ m → IsMvpolyPolyPropPred98 (mvpolyPolyIdealDef_150 B T y) q m) → ArtinGaloisNs20 B T hy o n

theorem polynomial_rings_prop_lem_38 (h₁ : IsInjEqPred8) (h₂ : IsPolynomialRingsNeZeroPred54) (h₃ : IsPolynomialRingsExistsPred88)
    (h₄ : IsPolynomialRingsNeZeroPred8) (h₅ : IsMvpolyPolyInjNeZeroPred2) (h₆ : IsMvpolyPolyIffPred30) (h₇ : IsMvpolyPolyIdealExistsPred40)
    (h₈ : IsMvpolyPolyIdealEqZeroPred16) : IsInjNeZeroPred10 := by
  intro B K ι T L _ _ _ _ _ _ _ _ _ y hy o n j e hj he hg hf hr core_arithmetic_eq_lem_15176
  have : Nonempty ι := ⟨o⟩
  have hc := h₂ B K ι T y hy (h₁ B K ι T L y j hj hf hr)
  have hx := h₄ B K ι T y hy o hg hc
  refine ⟨fun a b hab => ?_, hc, hx, core_arithmetic_eq_lem_15176, fun m hm =>
    ⟨h₅ B K ι T y hy o m hg (h₈ _ _ _ _ _ m hx (core_arithmetic_eq_lem_15176 0 m hm)), fun z =>
      ⟨fun hz => (h₆ B K ι T y hy o m z).1.2 (h₇ _ _ _ _ _ m hx (core_arithmetic_eq_lem_15176 1 m hm) z hz),
        (h₆ B K ι T y hy o m z).2⟩⟩⟩
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h₃ B K ι T L y hy o j e hc fun b => by simp [he]
  refine hj ((matrix_linear_eq_zero_lem_1192 a).symm.trans (Eq.trans ?_ (matrix_linear_eq_zero_lem_1192 b)))
  exact congrArg e' (Subtype.ext hab)

end Arithmetic2.AbelianHeights.CoreArithmeticNs758

module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

def IsMvpolyPolyCoeffExistsPred14 : Prop := MatrixLinearFlowNs → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (y : K) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty))
  (z : CoreArithmeticNs62 P.L F), (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q → ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.WittSubspaceNs16 → AlgebraicClosure F, ∃ S : z.A →+* PowerSeries (AlgebraicClosure F),
      (∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval v (absZmodDef_42 z (absDef_358 P (f : P.L) m))) ∧
      ∀ f : z.A, ∃ h : ∀ a, cont_has_deriv_mem_of_compact_lem P a (f : P.L) ∈ z.A,
        PowerSeries.derivative (R := AlgebraicClosure F) (S f) = ∑ a, PowerSeries.C (v a) * S ⟨_, h a⟩

def PolynomialRingsPointNs2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (y : K) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty))
  (z : CoreArithmeticNs62 P.L F) (v : 𝓑.WittSubspaceNs16 → AlgebraicClosure F) (S : z.A →+* PowerSeries (AlgebraicClosure F)),
  (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q → ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) →
  (∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval v (absZmodDef_42 z (absDef_358 P (f : P.L) m))) →
  (∀ f : z.A, ∃ h : ∀ a, cont_has_deriv_mem_of_compact_lem P a (f : P.L) ∈ z.A,
    PowerSeries.derivative (R := AlgebraicClosure F) (S f) = ∑ a, PowerSeries.C (v a) * S ⟨_, h a⟩) →
    ∃ (ψ : ∀ j, (q j).1 →+* PowerSeries (AlgebraicClosure F)) (u : 𝓑.WittSubspaceNs16 → PowerSeries (AlgebraicClosure F))
      (φ : ℕ → PowerSeries (AlgebraicClosure F)), (∀ j (h : 𝓑.t ∈ (q j).1), ψ j ⟨_, h⟩ = u j) ∧
      (∀ j f, PowerSeries.constantCoeff (ψ j f) = algebraMap F _ (value_2 (q j) f)) ∧
      (∀ j (f : (q j).1) (h : 𝓑.D (f : K) ∈ (q j).1), PowerSeries.derivative (R := AlgebraicClosure F) (ψ j f) =
        ψ j ⟨_, h⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j)) ∧
      (∀ b (h : ∀ j, 𝓑.s b ∈ (q j).1),
        ∑ j, ψ j ⟨_, h j⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j) = PowerSeries.C (v b)) ∧
      (∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, φ e * ∏ j, -u j = ∏ j, ((e : PowerSeries (AlgebraicClosure F)) - u j)) ∧
      ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ D,
        MvPolynomial.aeval v (absZmodDef_42 z (mvpolyPolyDef_744 P e D)) = matrixDetDef_28 (fun m => PowerSeries.coeff m (φ e)) D

def InjCardCoeffStruct : Prop := ∀ (E : Type) [Field E] [CharZero E] (ι : Type) [Fintype ι]
  (u : ι → PowerSeries E) (D₀ L : ℕ) (p r : ℕ → E[X]),
  Function.Injective (fun j => PowerSeries.constantCoeff (u j)) →
  (∀ j, ∀ e ≤ Fintype.card ι, PowerSeries.constantCoeff (u j) ≠ e) →
  (∀ e ≤ Fintype.card ι, (r e).coeff 0 = 1 ∧ (p e).natDegree ≤ D₀ ∧ (r e).natDegree ≤ D₀ ∧
    PowerSeries.X ^ L ∣ (r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) - (p e : PowerSeries E) * ∏ j, -u j) →
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ L ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ DegreeLe W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
        W.eval₂ Polynomial.coeToPowerSeries.ringHom (σ j) = 0

def IsArtinGaloisExistsPred412 : Prop := SchemesCurvesNs258 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (O : points_2 F K) (E : Type) [Field E] [CharZero E] [Algebra F E] (ht : 𝓑.t ∈ O.1)
  (σ : PowerSeries E), (∀ f ∈ O.1, 𝓑.D f ∈ O.1) →
    PowerSeries.constantCoeff σ = algebraMap F E (value_2 O 𝓑.t) →
    ∃ ψ : O.1 →+* PowerSeries E, ψ ⟨_, ht⟩ = σ ∧
      (∀ f, PowerSeries.constantCoeff (ψ f) = algebraMap F E (value_2 O f)) ∧
      (∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) ∧
      (∀ (f : O.1) (h : 𝓑.D (f : K) ∈ O.1),
        PowerSeries.derivative (R := E) (ψ f) = ψ ⟨_, h⟩ * PowerSeries.derivative (R := E) σ) ∧
      (PowerSeries.derivative (R := E) σ ≠ 0 → Function.Injective ψ) ∧
      ∀ (ψ' : O.1 →+* PowerSeries E) (L : ℕ),
        (∀ f, PowerSeries.constantCoeff (ψ' f) = algebraMap F E (value_2 O f)) →
        (∀ (f : O.1) (h : 𝓑.D (f : K) ∈ O.1), PowerSeries.derivative (R := E) (ψ' f) =
          ψ' ⟨_, h⟩ * PowerSeries.derivative (R := E) (ψ' ⟨_, ht⟩)) →
        PowerSeries.X ^ L ∣ ψ' ⟨_, ht⟩ - σ → ∀ f, PowerSeries.X ^ L ∣ ψ' f - ψ f

def PolyInjStruct (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (O : points_2 F K) (E : Type) [Field E] [CharZero E] [Algebra F E]
  (ψ : O.1 →+* PowerSeries E) (g m : ℕ) (H : ℝ) (f : K) (ht : t ∈ O.1) (hf : f ∈ O.1),
  y ∈ O.1 → IsModel P₀ t y → DegreeLe P₀ g → CoreArithmeticNs42 F t y g H f →
  (∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) → Function.Injective ψ →
  (∃ W : E[X][X], W ≠ 0 ∧ DegreeLe W m ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ ⟨_, ht⟩) = 0) →
    ∃ W : E[X][X], W ≠ 0 ∧ DegreeLe W (G (g + m)) ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ ⟨_, hf⟩) = 0

def IsArtinGaloisEqPred1242 : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → ArtinGaloisStruct248 G → PolyInjStruct (G^[3])

def IsDerivMemPred2 : Prop := CoreArithmeticNs144.ArtinGaloisStruct72 → ∀ (F K : Type) [Field F] [CharZero F] [Field K]
  [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (E : Type) [Field E] [CharZero E] [IsAlgClosed E] [Algebra F E]
  (q : 𝓑.WittSubspaceNs16 → ValuationSubring K) (ψ : ∀ j, q j →+* PowerSeries E) (v : 𝓑.WittSubspaceNs16 → E)
  (ht : ∀ j, 𝓑.t ∈ q j) (hs : ∀ j b, 𝓑.s b ∈ q j) (hD : ∀ j, ∀ f ∈ q j, 𝓑.D f ∈ q j), 𝓑.Smooth2 →
  (∀ j c (h : algebraMap F K c ∈ q j), ψ j ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) →
  (∀ j (f : q j), PowerSeries.derivative (R := E) (ψ j f) =
    ψ j ⟨_, hD j f f.2⟩ * PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩)) →
  (∀ j, PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) ≠ 0 → Function.Injective (ψ j)) →
  (∀ j, ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ j ⟨_, ht j⟩) = 0) →
  (∀ b, ∑ j, ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = PowerSeries.C (v b)) → v = 0

def IsArtinGaloisEqPred2018 : Prop := IsMvpolyPolyCoeffExistsPred14 → PolynomialRingsPointNs2 → InjCardCoeffStruct → IsArtinGaloisExistsPred412 →
  IsArtinGaloisEqPred1242 → IsDerivMemPred2 → IsArtinGaloisEqPred576

end Corollaries.Curves

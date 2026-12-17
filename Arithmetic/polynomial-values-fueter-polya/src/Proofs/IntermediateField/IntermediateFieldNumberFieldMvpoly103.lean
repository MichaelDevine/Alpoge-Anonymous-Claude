module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

def numberFieldMvpolyPowerSeriesDef : Prop := AuxNs5988 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (y : K) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty))
  (z : AuxStruct13 P.L F), (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q → DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.AuxNs73 → AlgebraicClosure F, ∃ S : z.A →+* PowerSeries (AlgebraicClosure F),
      (∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval v (auxDef_13650 z (auxDef_8631 P (f : P.L) m))) ∧
      ∀ f : z.A, ∃ h : ∀ a, aux_decl_104 P a (f : P.L) ∈ z.A,
        PowerSeries.derivative (R := AlgebraicClosure F) (S f) = ∑ a, PowerSeries.C (v a) * S ⟨_, h a⟩

def AuxNs2548 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (y : K) (H : ℝ) (q : 𝓑.AuxNs73 → aux_decl_252 F K) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty))
  (z : AuxStruct13 P.L F) (v : 𝓑.AuxNs73 → AlgebraicClosure F) (S : z.A →+* PowerSeries (AlgebraicClosure F)),
  (∀ j, AuxNs5089 𝓑 y H (q j)) → AuxNs2745 𝓑 q → DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim) →
  (∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval v (auxDef_13650 z (auxDef_8631 P (f : P.L) m))) →
  (∀ f : z.A, ∃ h : ∀ a, aux_decl_104 P a (f : P.L) ∈ z.A,
    PowerSeries.derivative (R := AlgebraicClosure F) (S f) = ∑ a, PowerSeries.C (v a) * S ⟨_, h a⟩) →
    ∃ (ψ : ∀ j, (q j).1 →+* PowerSeries (AlgebraicClosure F)) (u : 𝓑.AuxNs73 → PowerSeries (AlgebraicClosure F))
      (φ : ℕ → PowerSeries (AlgebraicClosure F)), (∀ j (h : 𝓑.t ∈ (q j).1), ψ j ⟨_, h⟩ = u j) ∧
      (∀ j f, PowerSeries.constantCoeff (ψ j f) = algebraMap F _ (aux_sym_42 (q j) f)) ∧
      (∀ j (f : (q j).1) (h : 𝓑.D (f : K) ∈ (q j).1), PowerSeries.derivative (R := AlgebraicClosure F) (ψ j f) =
        ψ j ⟨_, h⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j)) ∧
      (∀ b (h : ∀ j, 𝓑.s b ∈ (q j).1),
        ∑ j, ψ j ⟨_, h j⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j) = PowerSeries.C (v b)) ∧
      (∀ e ≤ Fintype.card 𝓑.AuxNs73, φ e * ∏ j, -u j = ∏ j, ((e : PowerSeries (AlgebraicClosure F)) - u j)) ∧
      ∀ e ≤ Fintype.card 𝓑.AuxNs73, ∀ D,
        MvPolynomial.aeval v (auxDef_13650 z (mvpolyDef_171 P e D)) = matrixDetDef_10 (fun m => PowerSeries.coeff m (φ e)) D

def polyPowerSeriesCardDef : Prop := ∀ (E : Type) [Field E] [CharZero E] (ι : Type) [Fintype ι]
  (u : ι → PowerSeries E) (D₀ L : ℕ) (p r : ℕ → E[X]),
  Function.Injective (fun j => PowerSeries.constantCoeff (u j)) →
  (∀ j, ∀ e ≤ Fintype.card ι, PowerSeries.constantCoeff (u j) ≠ e) →
  (∀ e ≤ Fintype.card ι, (r e).coeff 0 = 1 ∧ (p e).natDegree ≤ D₀ ∧ (r e).natDegree ≤ D₀ ∧
    PowerSeries.X ^ L ∣ (r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) - (p e : PowerSeries E) * ∏ j, -u j) →
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ L ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ auxDef_682 W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
        W.eval₂ Polynomial.coeToPowerSeries.ringHom (σ j) = 0

def numberFieldPowerSeriesRingHomDef : Prop := AuxNs1781 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (O : aux_decl_252 F K) (E : Type) [Field E] [CharZero E] [Algebra F E] (ht : 𝓑.t ∈ O.1)
  (σ : PowerSeries E), (∀ f ∈ O.1, 𝓑.D f ∈ O.1) →
    PowerSeries.constantCoeff σ = algebraMap F E (aux_sym_42 O 𝓑.t) →
    ∃ ψ : O.1 →+* PowerSeries E, ψ ⟨_, ht⟩ = σ ∧
      (∀ f, PowerSeries.constantCoeff (ψ f) = algebraMap F E (aux_sym_42 O f)) ∧
      (∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) ∧
      (∀ (f : O.1) (h : 𝓑.D (f : K) ∈ O.1),
        PowerSeries.derivative (R := E) (ψ f) = ψ ⟨_, h⟩ * PowerSeries.derivative (R := E) σ) ∧
      (PowerSeries.derivative (R := E) σ ≠ 0 → Function.Injective ψ) ∧
      ∀ (ψ' : O.1 →+* PowerSeries E) (L : ℕ),
        (∀ f, PowerSeries.constantCoeff (ψ' f) = algebraMap F E (aux_sym_42 O f)) →
        (∀ (f : O.1) (h : 𝓑.D (f : K) ∈ O.1), PowerSeries.derivative (R := E) (ψ' f) =
          ψ' ⟨_, h⟩ * PowerSeries.derivative (R := E) (ψ' ⟨_, ht⟩)) →
        PowerSeries.X ^ L ∣ ψ' ⟨_, ht⟩ - σ → ∀ f, PowerSeries.X ^ L ∣ ψ' f - ψ f

def numberFieldPolyPowerSeriesDef (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (O : aux_decl_252 F K) (E : Type) [Field E] [CharZero E] [Algebra F E]
  (ψ : O.1 →+* PowerSeries E) (g m : ℕ) (H : ℝ) (f : K) (ht : t ∈ O.1) (hf : f ∈ O.1),
  y ∈ O.1 → AuxNs6188 P₀ t y → auxDef_682 P₀ g → aux_sym_96 F t y g H f →
  (∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) → Function.Injective ψ →
  (∃ W : E[X][X], W ≠ 0 ∧ auxDef_682 W m ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ ⟨_, ht⟩) = 0) →
    ∃ W : E[X][X], W ≠ 0 ∧ auxDef_682 W (G (g + m)) ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ ⟨_, hf⟩) = 0

def auxDef_8151 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → mvpolyPolyPowerSeriesDef G → numberFieldPolyPowerSeriesDef (G^[3])

def polyPowerSeriesRingHomDef : Prop := AuxNs289.intermediateFieldFinsetDef → ∀ (F K : Type) [Field F] [CharZero F] [Field K]
  [Algebra F K] (𝓑 : AuxNs143 F K) (E : Type) [Field E] [CharZero E] [IsAlgClosed E] [Algebra F E]
  (q : 𝓑.AuxNs73 → ValuationSubring K) (ψ : ∀ j, q j →+* PowerSeries E) (v : 𝓑.AuxNs73 → E)
  (ht : ∀ j, 𝓑.t ∈ q j) (hs : ∀ j b, 𝓑.s b ∈ q j) (hD : ∀ j, ∀ f ∈ q j, 𝓑.D f ∈ q j), 𝓑.auxDef_101 →
  (∀ j c (h : algebraMap F K c ∈ q j), ψ j ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) →
  (∀ j (f : q j), PowerSeries.derivative (R := E) (ψ j f) =
    ψ j ⟨_, hD j f f.2⟩ * PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩)) →
  (∀ j, PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) ≠ 0 → Function.Injective (ψ j)) →
  (∀ j, ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ j ⟨_, ht j⟩) = 0) →
  (∀ b, ∑ j, ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = PowerSeries.C (v b)) → v = 0

def auxDef_12707 : Prop := numberFieldMvpolyPowerSeriesDef → AuxNs2548 → polyPowerSeriesCardDef → numberFieldPowerSeriesRingHomDef →
  auxDef_8151 → polyPowerSeriesRingHomDef → auxDef_3517

end AuxNs3019.AuxNs6255

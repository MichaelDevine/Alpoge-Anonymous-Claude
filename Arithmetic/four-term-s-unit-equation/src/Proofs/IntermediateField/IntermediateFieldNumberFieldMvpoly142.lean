module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation86
public import Proofs.NumberField.NumberFieldPlaceMvpoly28

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

def AuxNs1781 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K],
  (∀ O : aux_decl_252 F K, ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = aux_sym_42 O f) ∧ (∀ c : F, aux_sym_42 O (algebraMap F K c) = c) ∧
    ∀ f, aux_sym_42 O f ≠ 0 → f⁻¹ ∈ O.1) ∧
  ∀ t : K, Transcendental F t → FiniteDimensional F⟮t⟯ K → ∀ c : F,
    {O : aux_decl_252 F K | aux_sym_42 O t = c}.encard ≤ (2 * finrank F⟮t⟯ K : ℕ)

def numberFieldAlgHomDef_21 (G : ℕ → ℕ) : Prop := ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F]
  [Algebra F₀ F] [Field K] [Algebra F K] (P : F₀[X][X]) (t y : K) (g : ℕ), AuxNs699 F K → auxDef_682 P g →
    AuxNs6188 (P.map (mapRingHom (algebraMap F₀ F))) t y →
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀) (B : Set (aux_decl_252 F K)), AuxNs699 F₀ K₀ ∧
        AuxNs6188 P t₀ y₀ ∧ aux_sym_2928 F₀ K₀ = aux_sym_2928 F K ∧ B.encard ≤ G g ∧
        (∀ (P' : F₀[X][X]) (t' y' : K₀), AuxNs6188 P' t' y' →
          ∃ t'' y'' : K, AuxNs6188 (P'.map (mapRingHom (algebraMap F₀ F))) t'' y'') ∧
        ∀ O ∉ B, ∀ a b : F₀, algebraMap F₀ F a = aux_sym_42 O t → algebraMap F₀ F b = aux_sym_42 O y →
          ∃ h_step_47882 : aux_decl_252 F₀ K₀, aux_sym_42 h_step_47882 t₀ = a ∧ aux_sym_42 h_step_47882 y₀ = b

def polyDef_181 (G : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (P : k[X][X])
  (t y : K) (n : ℕ), AuxNs699 k K → AuxNs6188 P t y → auxDef_682 P n →
    (P.IsPrimitive → {p : k × k | P.evalEval p.1 p.2 = 0}.encard ≤ (aux_decl_252 k K).encard + G n) ∧ aux_sym_2928 k K ≤ G n

def mvpolyPolyPowerSeriesDef (G : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [CharZero L] (g : ℕ),
  let A : ℕ → PowerSeries L → Prop := fun n f => ∃ W : L[X][X], W ≠ 0 ∧ auxDef_682 W n ∧
    W.eval₂ (Polynomial.coeToPowerSeries.ringHom) f = 0
  (∀ f, A g f → PowerSeries.X ^ (g + 1) ∣ f → f = 0) ∧ (∀ f, A g f → A (G g) (PowerSeries.derivativeFun f)) ∧
    ∀ (n : ℕ) (a : Fin n → PowerSeries L) (W : Polynomial (MvPolynomial (Fin n) L)) (f : PowerSeries L), n ≤ g →
      (∀ i, A g (a i)) → W.natDegree ≤ g → (∀ j, (W.coeff j).totalDegree ≤ g) →
      W.map (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom ≠ 0 →
      W.eval₂ (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom f = 0 → A (G g) f

def algHomEvalSumDef_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K) (ι : Type)
  [DecidableEq ι] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P) (e : ℕ), ∃ Φ : AuxNs6255.aux_sym_2892 Y e, ∀ p a b,
    Φ.aux_decl_420 (Y.kernel p) a b =
      (∑ l, P.x p (𝓑.dual l) * algebraMap k P.L ((𝓑.table l b a).eval (e : k))) / ((e : P.L) - P.x p 𝓑.t)

def auxDef_10049 : Prop := auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → aux_decl_755 aux_decl_521
def auxDef_13390 : Prop := AuxNs1781 → AuxNs3435 → ∀ G G', Lift G G' → numberFieldSumDef_3 G → auxDef_8623 G'
def AuxNs5385 : Prop := auxDef_9374 → AuxNs6020 → AuxNs1765 → kaehlerSubmoduleLinIndepDef_2 → AuxNs3435 → ∀ G G', AuxNs156 1 G G' →
  numberFieldSumDef_3 G → auxDef_8623 G → numberFieldPolyDef_5 G'
def AuxNs4566 : Prop := AuxNs1781 → kaehlerSubmoduleLinIndepDef_2 → AuxNs3435 → ∀ G G', Lift G G' → numberFieldSumDef_3 G → auxDef_8623 G →
  numberFieldPolyFinsetDef_6 G'
def auxDef_10367 : Prop := AuxNs1781 → numberFieldDerivationDef_4
def auxDef_5697 : Prop := ∀ G G', Lift G G' → mvpolyPolyPowerSeriesDef G'
def auxDef_3517 : Prop := polyPowerSeriesMatrixDef_4 → AuxNs289.intermediateFieldFinsetDef → kaehlerSubmoduleLinIndepDef_2 → AuxNs5988 → AuxNs1781 →
  ∀ G G', Lift G G' → auxDef_8623 G → mvpolyPolyPowerSeriesDef G → numberFieldMvpolyPolyDef_4 G'
def auxDef_458 : Prop := auxDef_9374 → AuxNs1781 → ∀ G G', AuxNs156 1 G G' → numberFieldSumDef_3 G → auxDef_8623 G → numberFieldPolyCardDef_3 G'
def auxDef_984 : Prop := derivationDef_99 → AuxNs6083 → numberFieldDerivationDef_4 → derivationLinIndepAlgHomDef → AuxNs5143 → algHomEvalSumDef_3 →
  mvpolyCoeffDef_6 → mvpolyPowerSeriesMatrixDef_2 → AuxNs5988 → matrixDetFinsetDef_3 → mvpolyCardCoeffDef_3 → powerSeriesCoeffDef →
    ∀ G G', Lift G G' → auxDef_8623 G → powerSeriesCardCoeffDef G → numberFieldPolyFinsetDef_9 G'
def auxDef_9647 : Prop := auxDef_9374 → AuxNs1781 → numberFieldDerivationDef_4 → AuxNs3435 → ∀ G G', AuxNs156 1 G G' → auxDef_8623 G →
  numberFieldDerivationPolyDef_3 G'
def auxDef_6846 : Prop := auxDef_9374 → AuxNs1781 → derivationDef_99 → numberFieldDerivationDef_4 → AuxNs5988 → kaehlerSubmoduleLinIndepDef_2 → derivationMatrixDetDef_22 →
  auxDef_5929 → matrixDetFinsetDef_3 → mvpolyCardCoeffDef_3 → AuxNs3435 → ∀ G G', AuxNs156 1 G G' → auxDef_8623 G → numberFieldPolyFinsetDef_6 G →
    numberFieldMvpolyPolyDef_4 G → numberFieldPolyCardDef_3 G → numberFieldPolyFinsetDef_9 G → mvpolyFinsetCardDef_5 G → numberFieldPolyMatrixDef_6 G'
def auxDef_5221 : Prop := AuxNs1781 → kaehlerSubmoduleLinIndepDef_2 → aux_decl_755 aux_decl_521 → ∀ G G', Lift G G' → numberFieldSumDef_3 G →
  numberFieldPolyMatrixDef G'
def AuxNs3548 : Prop := AuxNs1781 → kaehlerSubmoduleLinIndepDef_2 → derivationDef_99 → ∀ G G', Lift G G' → auxDef_8623 G → numberFieldPolyDef_5 G →
  numberFieldPolyFinsetDef_6 G → numberFieldDerivationPolyDef_3 G → numberFieldPolyFinrankDef_33 G'
def auxDef_9952 : Prop := AuxNs1781 → kaehlerSubmoduleLinIndepDef_2 → derivationDef_99 → ∀ G G', Lift G G' → auxDef_8623 G → numberFieldPolyDef_5 G →
  numberFieldDerivationPolyDef_3 G → numberFieldPolyMatrixDef_6 G → numberFieldPolyMatrixDef G → numberFieldPolyFinrankDef_2 G'
def auxDef_9983 : Prop := AuxNs1781 → polyFinsetDef_6 → polyFinsetDef_5 → polyFinsetDef → ∀ G G', Lift G G' → numberFieldAlgHomDef_21 G'
def auxDef_2846 : Prop := AuxNs1765 → ∀ G G', Lift G G' → polyDef_181 G'
def AuxNs6791 : Prop := auxDef_520 aux_decl_521 → ∀ G G', Lift G G' → numberFieldPolyFinrankDef_33 G → numberFieldPolyFinrankDef_2 G →
  auxDef_1089 G → numberFieldPolyFinrankDef_41 G'
def AuxNs2101 : Prop := AuxNs1781 → auxDef_520 aux_decl_521 → AuxNs4628 → ∀ G G', Lift G G' →
  intermediateFieldNumberFieldFinrankDef_5 G → numberFieldAlgHomDef_21 G → numberFieldPolyFinrankDef_33 G → numberFieldPolyFinrankDef_2 G → auxDef_8823 G → numberFieldFinrankDef_15 G'
def auxDef_6412 : Prop := ∀ G G', Lift G G' → polyDef_181 G → numberFieldFinrankDef_15 G → numberFieldPolyFinrankDef_11 G'

end AuxNs3019.AuxNs6255

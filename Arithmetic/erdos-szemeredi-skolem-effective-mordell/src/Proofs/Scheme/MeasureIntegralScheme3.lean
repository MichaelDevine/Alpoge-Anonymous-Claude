import Proofs.Weierstrass.WeierstrassPolyEval
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank15
import Proofs.Scheme.SchemeIntermediateFieldNumberField37

noncomputable section
namespace aux_sym_5167.aux_sym_6953.aux_sym_8254
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

def aux_decl_852 {F : Type} [CommRing F] (t : ℕ) (x y : F) : Prop := y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x

def auxDef_7456 (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ} (t : ℕ) (x y : Fin g → F) : Prop :=
  (∀ i, aux_decl_852 t (x i) (y i)) ∧ IntermediateField.adjoin K (Set.range x ∪ Set.range y) = ⊤

def aux_sym_8827 (t : ℕ) : ℝ≥0∞ := ∫⁻ z : ℂ, (‖z * (4 * z + 1) * (z + 4 * t)‖₊ : ℝ≥0∞)⁻¹

def ennrealDef_3 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t → aux_sym_8827 t ≤ ENNReal.ofReal (C * t ^ (ε - 1))

def AuxNs5147 : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (g t : ℕ) (x y b : Fin g → F),
  auxDef_7456 K t x y → AlgebraicIndependent K b → ∃ m : AuxNs1953 K F g, (∀ i, (m.coord i : F) = x i) ∧
    (m.coeff : F) = ∏ i, (2 * y i + x i)⁻¹ ∧ ∀ s, 0 < m.integralRingHomAlgHomDef s ∧ m.integralRingHomAlgHomDef s ≤ (2 * aux_sym_8827 t) ^ g

def auxDef_11052 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (O : ValuationSubring F) (t : ℕ)
  (x y : F), aux_decl_852 t x y → ∃ a ∈ O, ∃ u : Fˣ, (2 * y + x)⁻¹ • D K F x = a • (u : F)⁻¹ • D K F u

def numberFieldFinrankLogDef_70 : Prop := ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (g : ℕ)
  (m : AuxNs1953 K F g) (V : ℝ), 0 < V → (∀ s, m.integralRingHomAlgHomDef s ≤ ENNReal.ofReal V) →
    (∀ O : ValuationSubring F, InLogLatticeInternal O 1 (m.kaehlerAlgHomCoeffDef K F)) →
      ((finrank ℚ K * (-Real.log V / 2) : ℝ) : EReal) ≤ m.ringHomComplexLogDef

def numberFieldFinrankIdealDef_35 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
  ∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, (n : 𝓞 K) ∉ w.asIdeal) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def weierstrassValuationNnrealDef : Prop := ∀ (F : Type) [Field F] [DecidableEq F] (v : Valuation F ℝ≥0) (W : WeierstrassCurve ℤ)
  (n : ℕ) (x y x' y' : F) (h : (W.baseChange F).toAffine.Nonsingular x y)
  (h' : (W.baseChange F).toAffine.Nonsingular x' y'), v (W.Δ : ℤ) = 1 → v n = 1 → n • Affine.Point.some x y h = 0 →
    (v x ≤ 1 ∧ v y ≤ 1) ∧ (n • Affine.Point.some x' y' h' = 0 → v (x' - x) < 1 → v (y' - y) < 1 → x' = x ∧ y' = y)

def schemeRingHomDef_14 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (E : Type) [Field E] (i : E →+* X.functionField)
  (P : Spec (.of E) ⟶ X), Spec.map (CommRingCat.ofHom i) ≫ P = X.fromSpecStalk (genericPoint X) → Function.Surjective i

def AuxNs6306 : Prop := ∀ (K : Type) [Field K] (A B C : AuxNs6036 K) (p : C.toOver ⟶ A.toOver)
  (q : C.toOver ⟶ B.toOver), IsIso (lift p q) → ∃ (i : A.auxDef_212 →ₐ[K] C.auxDef_212)
    (j : B.auxDef_212 →ₐ[K] C.auxDef_212), IntermediateField.adjoin K (Set.range i ∪ Set.range j) = ⊤

def intermediateFieldNumberFieldDef_7 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (t g : ℕ), 0 < t →
  ∃ (A : AuxNs6036 K) (x y : Fin A.dim → A.auxDef_212), A.dim = g ∧ auxDef_7456 K t x y ∧
    ∀ w : HeightOneSpectrum (𝓞 K), ((t * (16 * t - 1) : ℕ) : 𝓞 K) ∉ w.asIdeal → A.algHomDef_122 w

def auxDef_6578 : Prop := AuxNs3019.weierstrassEvalDef_3 → weierstrassValuationNnrealDef
def auxDef_6799 : Prop := schemeRingHomDef_14 → AuxNs6306
def auxDef_684 : Prop := ∀ C, Dual.auxDef_4626 C → Dual.intermediateFieldNumberFieldAlgHomDef → Dual.AuxNs6221 →
  ennrealDef_3 → AuxNs5147 → auxDef_11052 → numberFieldFinrankLogDef_70 → numberFieldFinrankIdealDef_35 → intermediateFieldNumberFieldDef_7 → intermediateFieldNumberFieldFinrankDef_10

end aux_sym_5167.aux_sym_6953.aux_sym_8254

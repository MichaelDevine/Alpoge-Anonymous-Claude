import Proofs.NumberField.NumberFieldPlaceMvpoly85
import Proofs.NumberField.NumberFieldFinrankIdeal10
import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

set_option linter.unusedVariables false

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s : ℕ} (b : Fin s → k)

def aux_sym_3628 (N w : ℕ) (φ : K) : Prop := ∀ Q, auxDef_6023 X b N Q → v (Q.val φ) * (⨅ l, v (Q.val X.x - b l)) ^ w ≤ 1

def AuxNs165 (p : k[X]) (m : ℕ) (a A : ℝ) : Prop := ∀ i j, j ≠ i → a * aux_sym_3533 v p (b i) (v (b i - b j)) ≤
  A * (∏ l ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l))) ^ m

def AuxNs2807 (r R : ℝ) : Prop := 0 < r ∧ ∀ i j, j ≠ i → r ≤ v (b i - b j) ∧ v (b i - b j) ≤ R

end

section

variable {E K : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] (A : Set K)
  (X : Frame aux_sym_7787 K) (m : ℕ)

structure PlaceMatrixDetStruct {N : ℕ} (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E)
    (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E) : Prop where
  mem : ∀ j, f j ∈ A
  basis : LinearIndependent aux_sym_7787 f ∧ Submodule.span aux_sym_7787 (.range f) = X.R m 0
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : aux_sym_7787 →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    integralRingHomComplexDef σ m (∑ j, up (γ v i j) • f j) X.x ≤ 1
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue aux_sym_7787 ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    algHomDef_30 V v' → ∃ c ∈ V, ∃ u ∈ A, ∑ j, up (γ' v i j) • f j = c * (X.D u / u) ^ m
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

variable (E) in
def placeMatrixDef (h : ℝ) : Prop := ∀ (N : ℕ) (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) γ',
  PlaceMatrixDetStruct A X m f γ γ' → aux_sym_10069 γ γ' ≤ h

def aux_sym_5838 (C : AuxNs2369 E) (j : C.field →+* K) : Prop :=
  (∀ a : E, j (algebraMap E _ a) = algebraMap aux_sym_7787 K (up a)) ∧ adjoin aux_sym_7787 (Set.range j) = ⊤

end

def auxDef_10050 (N₀ N w : ℕ) (p : ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] (_ : Frame aux_sym_7787 K) (s : ℕ),
    (Fin s → aux_sym_7787) → Prop) : Prop :=
  auxDef_5274 fun K _ _ X s b => aux_sym_377 X + s ≤ N₀ → w * N₀ ^ 2 + N₀ ≤ N → 0 < w → p K X s b

def ringHomDef_95 (p : ∀ (E K : Type) [Field E] [NumberField E] [Algebra E aux_sym_7787] [Field K] [Algebra aux_sym_7787 K]
    (C : AuxNs2369 E), (C.field →+* K) → Prop) : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Algebra E aux_sym_7787]
  [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (C : AuxNs2369 E) (j : C.field →+* K), aux_sym_5838 C j → p E K C j

def aux_sym_6503 : Prop := ∀ N₀ N w, auxDef_10050 N₀ N w fun K _ _ X _ b => {Q | auxDef_6023 X b N Q}.Finite ∧
  ∀ (r : ℕ) (f : Fin r → K), LinearIndependent aux_sym_7787 f → (∀ j, f j ∈ X.R w 0) → ∃ Q : Fin r → aux_sym_9762 aux_sym_7787 K,
    (∀ j, auxDef_6023 X b N (Q j) ∧ (Q j).val X.x ∉ Set.range b) ∧ (Matrix.of fun i j => (Q j).val (f i)).det ≠ 0

def matrixDetISupDef : Prop := ∀ (E P : Type) [Field E] [Finite P] (v : AbsoluteValue E ℝ) (r : ℕ) (a : Fin r → P → E),
  (∃ Q : Fin r → P, (Matrix.of fun i j => a i (Q j)).det ≠ 0) → ∃ γ : Matrix (Fin r) (Fin r) E,
    v γ.det * ⨆ Q : Fin r → P, v (Matrix.of fun i j => a i (Q j)).det = 1 ∧ ∀ i y, v (∑ j, γ i j * a j y) ≤ 1

def polyFinsetCardDef_3 : Prop := ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (p : aux_sym_7787[X]) (c e : aux_sym_7787) (N : ℕ) (Λ : Finset ℕ) (t : ℝ), e ≠ 0 →
  (∀ l ∈ Λ, l ≤ N ∧ v (p.eval (c + l * e)) ≤ t) → p.natDegree < Λ.card →
    (IsNonarchimedean v → v N.factorial ^ N * aux_sym_3533 v p c (v e) ≤ t) ∧
      ((∀ j : ℕ, v j = j) → aux_sym_3533 v p c (v e) ≤ (N + 1) ^ (N + 1) * t)

def auxDef_9363 : Prop := ∀ N₀ N w, ∃ A : ℝ, auxDef_10050 N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue aux_sym_7787 ℝ), ∀ φ ∈ X.R w 0,
  aux_sym_3628 v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → AuxNs165 v b (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → AuxNs165 v b (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ i)) (w * i) 1 A)

def algHomDef_262 : Prop := ∀ N₀ N w, auxDef_10050 N₀ N w fun K _ _ X _ b => ∀ (v : AbsoluteValue aux_sym_7787 ℝ), IsNonarchimedean v →
  ∀ φ ∈ X.R w 0, aux_sym_3628 v X b N w φ → ∀ V, algHomDef_30 V v →
    ∃ i, (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap aux_sym_7787 K (b i)) ^ w ∈ V

def AuxNs5088 : Prop := auxDef_5274 fun _ _ _ X _ b => ∀ w i : ℕ, 0 < w → 0 < i → ∀ φ ∈ X.R w 0, ∀ l,
  (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ i)).eval (b l) = 0

def AuxNs384 : Prop := ∀ (s m : ℕ) (b : Fin s → ℂ) (p : ℂ[X]) (A r R : ℝ) (T : ℂ) (i : Fin s), 2 ≤ s → 0 < m →
  AuxNs2807 (fun z : ℂ => ‖z‖) b r R → p.natDegree ≤ (s - 2) * m → p.eval (b i) = 0 → AuxNs165 (fun z : ℂ => ‖z‖) b p m 1 A →
  (∀ l, ‖T - b i‖ ≤ ‖T - b l‖) → ‖p.eval T‖ ≤ (s * m + 1) * 2 ^ (s * m) * A *
    (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m * min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))

def ringHomAlgHomComplexDef_10 : Prop := ∀ N₀ N w, ∃ A : ℝ, auxDef_10050 N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  aux_sym_3628 (fun a => ‖χ (algebraMap aux_sym_7787 K a)‖) X b N w φ → AuxNs2807 (fun a => ‖χ (algebraMap aux_sym_7787 K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap aux_sym_7787 K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def auxDef_604 : Prop := ∀ δ > (0 : ℝ), ∃ A : ℝ, ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def ringHomComplexNormDef_5 : Prop := ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, auxDef_10050 N₀ N w fun K _ _ X _ b => ∀ (σ : aux_sym_7787 →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, aux_sym_3628 (fun a => ‖σ a‖) X b N w φ → AuxNs2807 (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → integralRingHomComplexDef σ w ((q : aux_sym_7787) • φ) X.x ≤ 1

def auxDef_6647 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ S : Finset K, ∃ Z : Finset aux_sym_7787,
  numberFieldDef_25 fun E _ _ _ => (∀ a ∈ Z, AuxStruct101 E a) → ∀ φ ∈ S, C.AuxNs243 E φ

def placeFinrankLogDef_6 : Prop := ∀ N₀ : ℕ, ∃ A : ℝ, numberFieldDef_25 fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ AuxNs2807 v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def matrixDetLinIndepDef : Prop := ∀ N₀ N w, auxDef_10050 N₀ N w fun K _ _ X _ b => ∀ (r : ℕ) (f : Fin r → K),
  LinearIndependent aux_sym_7787 f → (∀ j, f j ∈ X.R w 0) → ∃ Z : Finset aux_sym_7787, numberFieldDef_25 fun E _ _ _ => (∀ a ∈ Z, AuxStruct101 E a) →
    (∀ T : Ext E, {v | iSupDef_4 (T.fin v) X b N w f ≠ 1}.Finite) ∧
    ∀ v : AbsoluteValue E ℝ, ∃ γ : Matrix (Fin r) (Fin r) E, ∀ v' : AbsoluteValue aux_sym_7787 ℝ, (∀ a, v' (up a) = v a) →
      v γ.det * iSupDef_4 v' X b N w f = 1 ∧ ∀ i, aux_sym_3628 v' X b N w (∑ j, up (γ i j) • f j)

def auxDef_11444 : Prop := ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ,
  numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (f : Fin r → K),
  AuxStruct207 C X b N₀ → LinearIndependent aux_sym_7787 f → Submodule.span aux_sym_7787 (.range f) = X.R w 0 → ∃ Z : Finset aux_sym_7787,
    numberFieldDef_25 fun E _ _ _ => AuxStruct101 F ≤ AuxStruct101 E → (∀ a ∈ Z, AuxStruct101 E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), PlaceMatrixDetStruct {y | C.AuxNs243 E y} X w f γ γ' ∧
        T.aux_sym_134 (fun v => -Real.log (iSupDef_4 v X b N w f)) ≤ aux_sym_10069 γ γ' + finrank ℚ E * (ε * ht b + A)

def auxDef_4253 : Prop := numberFieldDef_40 fun _ K _ _ _ _ _ _ C =>
  ∃ (X : Frame aux_sym_7787 K) (s N₀ : ℕ) (b : Fin s → aux_sym_7787), AuxStruct207 C X b N₀

def ringHomAlgHomComplexDef_22 : Prop := ringHomDef_95 fun E _ _ _ _ _ _ C j => ∀ (σ : aux_sym_7787 →+* ℂ) (m : ℕ) (φ t : C.field),
  integralRingHomComplexDef σ m (j φ) (j t) = integralRingHomComplexDef (σ.comp (algebraMap E aux_sym_7787)) m φ t

def ringHomComplexDef_55 : Prop := ringHomDef_95 fun E K _ _ _ _ _ C j => ∀ (F : Type) [Field F] [Algebra F aux_sym_7787] (n : ℕ)
  (P : AuxNs1909 F K n) (X : Frame aux_sym_7787 K) (σ : aux_sym_7787 →+* ℂ) (m : ℕ), (∀ y, P.AuxNs243 F y → y ∈ Set.range j) → P.AuxNs243 F X.x →
  ∀ φ ∈ Set.range j, integralRingHomComplexDef σ m φ X.x ≤ 1 → (2 ≤ m → integralPolyTraceDef P X σ m φ) ∧ (0 < m → integralPolyTraceDef P X σ (m * 2) (φ ^ 2))

def auxDef_5947 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ P => ∀ (X : Frame aux_sym_7787 K) (s N₀ m : ℕ) (b : Fin s → aux_sym_7787),
  AuxStruct207 P X b N₀ → 0 < m → ∃ B : ℝ, numberFieldDef_25 fun E _ _ _ => ∀ (C : AuxNs2369 E) (j : C.field →+* K), aux_sym_5838 C j →
    (∀ y, P.AuxNs243 F y → y ∈ Set.range j) → placeMatrixDef E (Set.range j) X m (finrank ℚ E * B)

def auxDef_82 : Prop := ringHomDef_95 fun E K _ _ _ _ _ C j => ∀ (X : Frame aux_sym_7787 K) (m : ℕ) (h : ℝ), X.x ∈ Set.range j →
  0 < m → (auxDef_6386 C m h ↔ placeMatrixDef E (Set.range j) X m h)

def auxDef_12872 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F),
  ∃ (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), AuxNs3650 n z G

def Base : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (n : ℕ) (z : Fin 2 → C.field)
  (G : MvPolynomial (Fin 2) F), AuxNs3650 n z G → ∃ (K : Type) (_ : Field K) (_ : Algebra F aux_sym_7787) (_ : Algebra aux_sym_7787 K)
    (_ : AuxNs699 aux_sym_7787 K) (j : C.field →+* K) (P : AuxNs1909 F K n), aux_sym_5838 C j ∧ aux_sym_2928 aux_sym_7787 K = C.aux_sym_2928 ∧
      finrank ℚ F * P.H ≤ numberFieldMvpolyCoeffDef G ∧ 0 ≤ P.H ∧ ∀ y, P.AuxNs243 F y ↔ y ∈ Set.range j

def placeDef_3 : Prop := ringHomDef_95 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : AuxNs1909 F K n) (X : Frame aux_sym_7787 K)
  (l : FinitePlace F) (ν : ℕ), 2 ≤ aux_sym_2928 aux_sym_7787 K → (∀ y, P.AuxNs243 F y ↔ y ∈ Set.range j) → P.AuxNs243 F X.x →
    schemeDef_136 C (l.maximalIdeal.valuation F).valuationSubring ν → auxDef_2616 P X (aux_sym_2928 aux_sym_7787 K) l ν

def AuxNs447 : Prop := ringHomDef_95 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : AuxNs1909 F K n),
  (∀ y, P.AuxNs243 F y ↔ y ∈ Set.range j) → numberFieldDef_25 fun E _ _ _ => ∀ [Algebra F E] (C' : AuxNs2369 E) (p : C'.X ⟶ C.X),
    (∀ a : F, up (algebraMap F E a) = up a) → schemeAlgHomDef p →
      ∃ j' : C'.field →+* K, aux_sym_5838 C' j' ∧ ∀ y, P.AuxNs243 E y ↔ y ∈ Set.range j'

def AuxNs303 : Prop := ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ringHomDef_95 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : AuxNs1909 F K n)
  (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (V : ℝ), (∀ y, P.AuxNs243 F y ↔ y ∈ Set.range j) → AuxStruct207 P X b N₀ →
    AuxNs6225.aux_sym_3661 X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ aux_sym_5639 C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

def auxDef_4429 : Prop := AuxNs2638 → Val.AuxNs263 → aux_sym_6503
def auxDef_1053 : Prop := matrixDetISupDef
def auxDef_6760 : Prop := polyFinsetCardDef_3
def auxDef_13049 : Prop := AuxNs2638 → Val.AuxNs263 → finsetEvalSumDef_2 → polyFinsetCardDef_3 → auxDef_9363
def auxDef_4139 : Prop := Val.AuxNs263 → Val.valuationPolyAlgHomDef_5 → auxDef_9363 → algHomDef_262
def auxDef_1219 : Prop := AuxNs2638 → Val.AuxNs263 → AuxNs5088
def auxDef_13464 : Prop := AuxNs384
def auxDef_3400 : Prop := Val.AuxNs263 → auxDef_9363 → AuxNs5088 → AuxNs384 → ringHomAlgHomComplexDef_10
def auxDef_2896 : Prop := auxDef_604
def auxDef_9134 : Prop := Val.AuxNs263 → ringHomAlgHomComplexDef_10 → auxDef_604 → ringHomComplexNormDef_5
def auxDef_646 : Prop := auxDef_6647
def auxDef_3857 : Prop := AuxNs1230 → placeFinrankLogDef_6
def auxDef_3097 : Prop := AuxNs2638 → finsetEvalSumDef_2 → aux_sym_6503 → matrixDetISupDef → matrixDetLinIndepDef
def auxDef_10199 : Prop := AuxNs1230 → algHomDef_262 → ringHomComplexNormDef_5 → auxDef_6647 → placeFinrankLogDef_6 → matrixDetLinIndepDef → auxDef_11444
def auxDef_7429 : Prop := AuxNs2638 → linIndepSumDef_2 → auxDef_4253
def schemeDef_88 : Prop := Scheme.AuxStruct70 → ringHomAlgHomComplexDef_22
def schemeDef_208 : Prop := AuxNs2638 → Scheme.AuxStruct70 → Scheme.numberFieldDerivationAlgHomDef → Scheme.ringHomAlgHomComplexDef_3 → ringHomAlgHomComplexDef_22 → ringHomComplexDef_55
def auxDef_10773 : Prop := AuxNs2638 → AuxNs1230 → AuxStruct260 → matrixDetSumDef_15 → aux_sym_6503 → ringHomComplexDef_55 → auxDef_5947
def auxDef_12244 : Prop := AuxNs2638 → AuxNs1230 → Scheme.AuxStruct70 → Scheme.numberFieldDerivationAlgHomDef → Scheme.AuxNs92 → Scheme.algHomDef_251 →
  Scheme.finrankSubmoduleLinIndepDef_3 → Scheme.algHomSubfieldDef → Scheme.numberFieldDef_99 → ringHomAlgHomComplexDef_22 → auxDef_82
def auxDef_10603 : Prop := Scheme.AuxStruct70 → auxDef_12872
def AuxNs4113 : Prop := Scheme.AuxStruct70 → Scheme.numberFieldDerivationAlgHomDef → Scheme.AuxNs92 → Scheme.finrankSubmoduleLinIndepDef_3 → Scheme.mvpolyFinrankAlgHomDef_2 →
  Scheme.AuxStruct14 → Base
def schemeDef_153 : Prop := AuxNs2638 → Scheme.AuxStruct70 → Scheme.numberFieldDerivationAlgHomDef → Scheme.AuxNs6103 → Scheme.placeAlgHomDef → placeDef_3
def auxDef_5090 : Prop := Scheme.AuxStruct70 → AuxNs1230 → AuxNs447
def auxDef_10767 : Prop := AuxNs2369.algHomDef_38 → AuxNs1230 → auxDef_11444 → auxDef_82 → AuxNs447 → AuxNs303
def auxDef_7179 : Prop := AuxNs2638 → AuxNs2369.algHomDef_38 → AuxNs1230 → auxDef_11444 → auxDef_4253 → auxDef_5947 → auxDef_82 →
  auxDef_12872 → Base → AuxNs447 → numberFieldDef_165
def schemeDef_127 : Prop := AuxNs1230 → Scheme.numberFieldDef_41 → ringHomComplexDef_55 → auxDef_82 → Base → placeDef_3 → AuxNs447 →
  AuxNs303 → numberFieldDef_165 → (∀ g, 2 ≤ g → AuxNs2369.numberFieldMvpolyFinrankDef_65 g) → numberFieldPlaceMatrixDef_39 → numberFieldFinrankIdealDef_4

end aux_sym_5167.AuxNs6225.aux_sym_3661

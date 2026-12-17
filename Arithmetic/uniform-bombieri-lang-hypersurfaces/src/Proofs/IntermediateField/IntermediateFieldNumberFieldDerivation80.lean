import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs5
import Proofs.Measure.MeasurableMeasureIntegral60

noncomputable section

open Polynomial Function
open scoped Classical

namespace aux_sym_5167.AuxNs5692

open aux_sym_5167.V.aux_sym_956

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {e n : ℕ}

def derivationPolySumDef (D : Derivation k K K) (f : K[X]) : K[X] := f.sum fun i a => monomial i (D a)
def aux_sym_36 [NeZero n] (Z : AuxNs4840 K e n) (D : Fin e → Derivation k K K) : K :=
  polyMatrixDetDef_7 Z.f (fun i => derivationPolySumDef (D i) Z.f) / (Z.aux_sym_199 - 1)
def AuxNs1177 (z : Fin e → K) (D : Fin e → Derivation k K K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0
structure AuxNs285 (k : Type) [Field k] [Algebra k K] (Z : AuxNs4840 K e n) : Prop where
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  gen : IntermediateField.adjoin k (Set.range Z.x) = ⊤
  dim : HasTrdeg2 k K e
def Over (Z : AuxNs4840 K e n) (Z' : AuxNs1192 (AlgebraicClosure K) e n) : Prop :=
  Z'.f = Z.f.map (algebraMap K _) ∧ ∀ a, Z'.x a = algebraMap K _ (Z.x a)
def AuxNs985 (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e) : Prop :=
  (∀ i, z i ∈ O) ∧ z i₀ ≠ 0 ∧ O.valuation (z i₀) < 1 ∧ (∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation y = O.valuation (z i₀) ^ m) ∧
    ∀ P : MvPolynomial {i // i ≠ i₀} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun i => z i.1) P) = 1
end

def AuxNs4657 (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e : ℕ), 1 ≤ e → HasTrdeg2 k K e →
    (⊤ : IntermediateField k K).FG → P k K e

def AuxNs137 : Prop := AuxNs4657 fun k K _ _ _ e => ∀ O : ValuationSubring K, mvpolyAlgHomAevalDef_18 k e O →
  ∃ (z : Fin e → K) (i₀ : Fin e), AuxNs985 k O z i₀
def AuxNs5301 : Prop := AuxNs4657 fun k K _ _ _ e => ∀ (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e),
  AuxNs985 k O z i₀ → ∃ D : Fin e → Derivation k K K, AuxNs1177 z D ∧ (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    ∀ δ : Derivation k K K, δ = ∑ i, δ (z i) • D i
def Frame : Prop := AuxNs4657 fun k K _ _ _ e => ∀ O : ValuationSubring K, mvpolyAlgHomAevalDef_18 k e O →
  ∃ (v : AbsoluteValue (AlgebraicClosure K) ℝ) (q : ℝ) (z : Fin e → K) (i₀ : Fin e) (D : Fin e → Derivation k K K)
    (D' : Fin e → Derivation k (AlgebraicClosure K) (AlgebraicClosure K)), AuxNs5212 v ∧ 0 < q ∧ q < 1 ∧
    (∀ y : K, y ∈ O ↔ v (algebraMap K _ y) ≤ 1) ∧ v (algebraMap K _ (z i₀)) = q ∧
    (∀ y : K, y ≠ 0 → ∃ m : ℤ, v (algebraMap K _ y) = q ^ m) ∧ (∀ i, z i ∈ O) ∧ AuxNs1177 z D ∧
    (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    (∀ i y, D' i (algebraMap K _ y) = algebraMap K _ ((if i = i₀ then z i₀ else 1) * D i y)) ∧
    ∀ i h, v (D' i h) ≤ v h
def intermediateFieldDerivationMatrixDef : Prop := AuxNs4657 fun k K _ _ _ e => ∀ (ι : Type) (y : ι → K) (m : ℕ) (H : K)
  (Ω : (Fin e → Derivation k K K) → K), IntermediateField.adjoin k (Set.range y) = ⊤ → H ≠ 0 →
  (∀ (A : Matrix (Fin e) (Fin e) K) D, Ω (fun i => ∑ j, A i j • D j) = A.det * Ω D) →
  (∀ z D, AuxNs1177 z D → Ω D ≠ 0) →
  (∀ O : ValuationSubring K, mvpolyAlgHomAevalDef_18 k e O → ∃ z D, (∀ i, z i ∈ O) ∧ AuxNs1177 z D ∧ Ω D ^ m * H ∈ O ∧
    ∀ a, Ω D ^ m * H * y a ∈ O) → IsGeneralTypeInternal k K e

def auxDef_6853 (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n], AuxNs4840 K e n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (Z : AuxNs4840 K e n),
    AuxNs285 k Z → P k K e n Z

def AuxStruct10 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (f : K[X]), 1 ≤ e →
  e + 2 ≤ n → aux_decl_652 k (e + 1) n f → ∃ Z : AuxNs4840 K e n, AuxNs285 k Z
def derivationDef_63 : Prop := auxDef_6853 fun k K _ _ _ e _ _ Z => ∀ (z : Fin e → K) (D : Fin e → Derivation k K K), AuxNs1177 z D →
  polyMatrixDetDef_7 Z.f (fun i => derivationPolySumDef (D i) Z.f) ≠ 0
def auxDef_6474 : Prop := auxDef_6853 fun _ _ _ _ _ _ _ _ Z => Z.aux_sym_199 ≠ 1
def AuxNs4317 : Prop := auxDef_6853 fun _ _ _ _ _ _ _ _ Z => ∃ Z', Over Z Z'
def auxDef_11984 : Prop := auxDef_6853 fun k K _ _ _ e n _ Z => ∀ S, 2 ≤ e → e + 3 ≤ n → auxDef_10779 e n S →
  ∀ O : ValuationSubring K, mvpolyAlgHomAevalDef_18 k e O → ∃ (z : Fin e → K) (D : Fin e → Derivation k K K),
    (∀ i, z i ∈ O) ∧ AuxNs1177 z D ∧ aux_sym_36 Z D ^ (aux_sym_257 e n * (aux_sym_257 e n + 1)) * Z.aux_decl_26 S ^ (aux_sym_257 e n + 1) ∈ O ∧
    ∀ a, aux_sym_36 Z D ^ (aux_sym_257 e n * (aux_sym_257 e n + 1)) * Z.aux_decl_26 S ^ (aux_sym_257 e n + 1) * Z.x a ∈ O

def AuxNs82 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  2 ≤ d → 0 < n → f.natDegree = d → IsPeriodicPt (fun z => f.eval z) n 0 → f.eval 0 = 1 →
  IntermediateField.adjoin k (Set.range f.coeff) = ⊤ → ∀ s : Fin d → K, ¬ AlgebraicIndependent k s
def numberFieldMvpolyPolyDef_22 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∀ u : Fin (d - 1) → Fin (d + 1), ∃ Ψ : MvPolynomial (Fin (d - 1)) F, Ψ ≠ 0 ∧ ∀ f : F[X], f.natDegree = d →
    minimalPeriod (fun z => f.eval z) 0 = n → f.eval 0 = 1 → MvPolynomial.eval (fun i => f.coeff (u i)) Ψ = 0
def numberFieldMvpolyPolyDef_13 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∃ Ψ : MvPolynomial (Fin (d + 1)) F, Ψ ≠ 0 ∧ ∀ (f : F[X]) (x : F), f.natDegree = d →
    minimalPeriod (fun z => f.eval z) x = n → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0

structure AuxNs5867 : Prop where
  aux_sym_8827 : AuxNs2278
  fld_2719 : AuxNs2278 → complexDef_466
  aux_sym_2534 : complexDef_466 → AuxNs324
  aux_sym_3533 : AuxNs417
  steps : AuxNs417 → AuxNs1675
  fld_2912 : AuxNs417 → AuxNs471 → auxDef_10671
  classes : AuxNs417 → AuxNs471
  dual : Dual
  aux_sym_2388 : Dual → zmodSumDef_5
  edge : AuxNs419
  trace : AuxNs253
  lift : AuxNs417 → Lift
  back : AuxNs417 → AuxNs419 → AuxNs253 → Lift → auxDef_14264
  fld_177 : AuxNs324 → AuxNs417 → AuxNs471 → Dual → AuxNs419 → AuxNs253 → Lift → auxDef_9813
  below : AuxNs417 → AuxNs471 → Dual → AuxNs419 → AuxNs253 → Lift → AuxNs1162
  isometric : auxDef_10671 → zmodSumDef_5 → AuxNs419 → auxDef_14264 → auxDef_9813 → AuxNs1162 → sumDef_2
  minor : matrixDetDef
  covolume : Dual → AuxNs253 → sumDef_2 → matrixDetDef → polyMatrixDetDef_2
  fld_1893 : polyMatrixDetDef_2 → polyZmodCoeffDef
  smooth : AuxNs324 → matrixDetDef → auxDef_101
  count : AuxNs20
  aux_sym_3957 : AuxNs417 → AuxNs20 → auxDef_1214
  cases : AuxNs417 → AuxNs1675 → AuxNs471 → auxDef_1214 → auxDef_67
  theta : AuxNs417 → AuxNs1675 → auxDef_1214 → auxDef_67 → aux_sym_318
  extra : AuxNs417 → AuxNs1675 → auxDef_1214 → AuxNs105
  regular : AuxNs417 → AuxNs1675 → auxDef_1214 → auxDef_67 → aux_sym_318 → AuxNs105 → AuxNs315
  fld_2524 : auxDef_12535
  discrete : AuxNs137
  aux_sym_10934 : AuxNs5301
  frame : AuxNs137 → AuxNs5301 → Frame
  aux_sym_1685 : intermediateFieldDerivationMatrixDef
  aux_sym_4392 : AuxStruct10
  fld_2936 : derivationDef_63
  fld_2527 : auxDef_101 → derivationDef_63 → auxDef_6474
  aux_sym_7162 : AuxNs4317
  fld_126 : AuxNs417 → polyZmodCoeffDef → auxDef_101 → AuxNs315 → Frame → derivationDef_63 → auxDef_6474 → AuxNs4317 → auxDef_11984
  aux_sym_4965 : auxDef_12535 → intermediateFieldDerivationMatrixDef → AuxStruct10 → derivationDef_63 → auxDef_6474 → AuxNs4317 → auxDef_11984 → auxDef_13048
  dimension : AuxNs82
  fld_2233 : auxDef_8873 → auxDef_13048 → AuxNs82 → numberFieldMvpolyPolyDef_22
  fld_1141 : numberFieldMvpolyPolyDef_22 → numberFieldMvpolyPolyDef_13
  aux_sym_735 : aux_sym_4157.numberFieldMvpolyFinrankDef_3 → numberFieldMvpolyPolyDef_13 → mvpolyDef_284
  aux_sym_1762 : aux_sym_309
  aux_sym_7923 : Exists
  dense : AuxNs235

theorem AuxNs5867.aux_lem_11809 (h : AuxNs5867) : auxDef_13048 ∧ aux_sym_309 ∧ Exists := by
  have hr := h.aux_sym_2534 (h.fld_2719 h.aux_sym_8827)
  have hg := h.aux_sym_3533
  have hs := h.steps hg
  have hc := h.classes hg
  have hl := h.lift hg
  have hi := h.isometric (h.fld_2912 hg hc) (h.aux_sym_2388 h.dual) h.edge (h.back hg h.edge h.trace hl)
    (h.fld_177 hr hg hc h.dual h.edge h.trace hl) (h.below hg hc h.dual h.edge h.trace hl)
  have ht := h.fld_1893 (h.covolume h.dual h.trace hi h.minor)
  have hm := h.smooth hr h.minor
  have hra := h.aux_sym_3957 hg h.count
  have hca := h.cases hg hs hc hra
  have aux_sym_8919 := h.regular hg hs hra hca (h.theta hg hs hra hca) (h.extra hg hs hra)
  have aux_sym_8036 := h.fld_2527 hm h.fld_2936
  exact ⟨h.aux_sym_4965 h.fld_2524 h.aux_sym_1685 h.aux_sym_4392 h.fld_2936 aux_sym_8036 h.aux_sym_7162
    (h.fld_126 hg ht hm aux_sym_8919 (h.frame h.discrete h.aux_sym_10934) h.fld_2936 aux_sym_8036 h.aux_sym_7162), h.aux_sym_1762, h.aux_sym_7923⟩

theorem AuxNs5867.aux_lem_6717 (h : AuxNs5867) (hB : auxDef_8873) (hM : aux_sym_4157.numberFieldMvpolyFinrankDef_3) :
    mvpolyDef_284 ∧ AuxNs235 :=
  ⟨h.aux_sym_735 hM (h.fld_1141 (h.fld_2233 hB h.aux_lem_11809.1 h.dimension)), h.dense⟩

end aux_sym_5167.AuxNs5692

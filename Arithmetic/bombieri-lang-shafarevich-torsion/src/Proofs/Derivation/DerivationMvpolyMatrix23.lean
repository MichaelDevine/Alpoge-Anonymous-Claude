import Proofs.General.AuxDefs6
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation23

noncomputable section

open MvPolynomial Metric aux_sym_5167 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459

namespace aux_sym_7646

def mvpolyAlgHomComplexDef_13 (a b : ℕ) : Prop := ∀ (N n d M s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (x : Fin M → K) (g : Fin s → MvPolynomial (Fin M) k) (I : Ideal (MvPolynomial (Fin N) K)), x ≠ 0 →
  (∀ l, (g l).IsHomogeneous e) → AuxNs6188 n d a b I → mvpolyIdealDef_45 I →
  (∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → AuxNs376.OffBoundary2 g e x O → AuxNs919 n d a b O I) →
    (∃ (h : GL (Fin N) (AlgebraicClosure K)) (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))),
      (∀ f ∈ G, ∀ α, IsAlgebraic k (f.coeff α)) ∧
        ∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ aux_sym_305 (Ideal.span G) f) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios2 k p m (fun i => AuxNs5216.aux_decl_196 k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ O) → AuxNs376.IsLogOnInternal g e x O (AuxNs5216.aux_decl_196 k m τ (f i))

def derivationMatrixDetDef_19 : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (AuxStruct22 p)) (Φ : AuxStruct22 p → A →ₐ[k] ℂ) (g : AuxStruct22 p → ℂ)
  (V : AuxStruct22 p → Matrix (Fin p) (Fin p) ℂ), 0 < p → derivationMatrixDetDef_4 δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (aux_decl_1015 j) = ∑ i, V y j i * Φ y (δ i a)) →
    AuxNs4801 U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, auxDef_2736 (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

structure AuxStruct83 : Prop where
  fld_2664 : matrixComplexAnalyticDef_2 → derivationMatrixDetDef_19
  fld_877 : AuxNs2882 → mvpolyPolyComplexDef_46 → aux_sym_4033.derivationSumDef_9 → derivationMatrixDetDef_19 → aux_sym_4033.AuxNs1162 → aux_sym_4033.AuxNs836 → derivationAlgHomSubalgebraDef_2
  fld_2668 : auxDef_868 → mvpolyPolyComplexDef_7 → idealComplexNormDef
  aux_sym_2230 : AuxStruct206 → ringHomDef_35 → algHomComapDef → auxDef_10600 → idealCardDef_3 → auxDef_10248 → AuxNs1184 → aux_sym_4033.aux_sym_8954 →
    ∀ a b, 0 < a → AuxNs643 a b → mvpolyAlgHomComplexDef_13 a b

theorem aux_lem_11717 {a b : ℕ} (ha : 0 < a) (hm : AuxNs643 a b) (f : aux_sym_4033.AuxStruct243) (y : aux_sym_4033.AuxStruct83) (z : aux_sym_4033.aux_sym_4781)
    (aux_sym_6909 : mvpolyPolyComplexDef_7) (aux_sym_9766 : aux_sym_4033.aux_sym_8701.complexContinuousDistDef) (l : AuxStruct147) (m : AuxStruct243) (t : AuxStruct213) (x : AuxStruct83) :
    (AuxNs3857 a b ∧ auxDef_4835 a b) ∧ mvpolyAlgHomComplexDef_13 a b :=
  have aux_sym_5923 := y.reg z.evaluation f.aux_sym_7306
  have ev := y.aux_sym_1781 z.aux_sym_4316 z.aux_sym_1723 z.aux_sym_10591 z.aux_sym_8161 f.aux_sym_7306
  have be := y.below z.aux_sym_8483 z.aux_sym_8731 (y.aux_sym_1762 z.aux_sym_6648)
  have aux_sym_3262 : aux_sym_4033.aux_decl_673 := ⟨y.fld_2861 z.compactness, y.fld_997 z.aux_sym_8805,
    y.fld_156 z.aux_sym_8020 aux_sym_5923 y.fld_1447, y.aux_sym_8051 z.aux_sym_5960 f.aux_sym_7306,
    y.fld_877 z.aux_sym_5028 z.aux_sym_1015 ev (y.fld_2664 z.aux_sym_5244) be y.aux_sym_7596⟩
  have aux_sym_2220 := x.fld_877 z.aux_sym_5028 z.aux_sym_1015 ev (x.fld_2664 z.aux_sym_5244) be y.aux_sym_7596
  have aux_sym_5495 := x.fld_2668 z.aux_sym_10591 aux_sym_6909
  have k := aux_lem_18642 f l m
  have aux_sym_5702 := k.toAuxStruct246
  have mm := t.fld_2114 aux_sym_5702
  have cl := t.closure k.field
  have fl := t.fld_135 k mm cl
  have st := t.aux_sym_472 k fl (t.fld_1115 k (t.sep aux_sym_5702 t.fld_1941 mm (t.ratio aux_sym_5702 t.fld_1941 (t.constant aux_sym_5702))
    (t.fld_2190 aux_sym_5702 t.fld_1941 t.derive (t.aux_sym_4199 aux_sym_5702) (t.fld_229 t.fld_1941))) cl fl) (t.aux_sym_1799 k.aux_sym_6299)
    (t.aux_sym_2624 k.aux_sym_6299) (t.aux_sym_8328 k.aux_sym_6299)
  ⟨aux_lem_28449 ha hm f aux_sym_3262 aux_sym_9766 aux_sym_2220 aux_sym_5495 l m t,
    x.aux_sym_2230 k (m.fld_484 k (m.fld_2931 k) (m.fld_1633 k)) fl (t.fld_2401 k st (t.fld_1399 k (m.fld_2015 k)))
      (t.aux_sym_7134 k st) (aux_lem_31884 f aux_sym_5495 l m) (aux_lem_17677 f aux_sym_3262 aux_sym_9766 aux_sym_2220 l m) aux_sym_5923 a b ha hm⟩

end aux_sym_7646

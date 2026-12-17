import Proofs.General.AuxDefs14
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly44
import Proofs.Scheme.SchemeSheafIntermediateField
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8

noncomputable section

open MvPolynomial Metric aux_sym_5167 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459

namespace aux_sym_4033

def mvpolyAlgHomComplexDef_13 : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → mvpolyDef_82 F → (∀ O : ValuationSubring K, Over k O → AuxNs376.OffBoundary2 g e x O → auxDef_105 O F) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios2 k p m (fun i => AuxNs5216.aux_decl_196 k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), Over k O → AuxNs376.IsLogOnInternal g e x O (AuxNs5216.aux_decl_196 k m τ (f i))

def aux_sym_8954 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K) (f : K),
  (AlgebraicIndependent k τ → f ≠ 0 → IndependentRatios2 k p m fun i => AuxNs5216.aux_decl_196 k m τ (f * aux_sym_62 τ i)) ∧
  ∀ (O : ValuationSubring K) (Z : Set K) (ρ : K), Over k O → Frame k O Z τ ρ → f * ρ ^ m ∈ O →
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧ (∀ a e i, z a e i ≠ 0 ∧ z a e i ∈ Z) ∧
      AuxNs5216.aux_decl_196 k m τ f =
        ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD_2 k p (z a e) : PluriFormInternal k K p m)

def intermediateFieldNumberFieldMvpolyDef : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∃ l, aeval x (ψ l) ≠ 0) →
  ∃ (Y : AuxNs400 ℚ K) (Δ : AuxNs5216.AuxNs4000 Y) (j : Fin Δ.count) (π : Fin (Y.M + 1) → MvPolynomial ι ℚ),
    π 0 = 1 ∧ (∀ b, Y.x b = aeval x (π b)) ∧ Δ.weight j = 0 ∧
    (∀ O : ValuationSubring K, Over ℚ O → ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) ∨
      ∃ w, Δ.aux_decl_540 O j w ∧ O.valuation w < 1) ∧
    (∀ (F : Type) [Field F] [CharZero F] (T : Finset F) (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.finsetAevalDef T fun b => aeval y (π b)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (N : ℕ), 0 < N →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, O.valuation (N : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.auxDef_3628 (fun b => aeval y (π b)) ≤ Module.finrank ℚ F * Real.log N

def derivationSumDef_9 : Prop := ∀ (k E ι : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Finite ι] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (ξ : Fin p → E) (u : ι → E),
  Nonempty (AuxNs400 k E) → A.FG → IsTranscendenceBasis k (fun i => (τ i : E)) →
  (∀ i j, δ i (τ j) = if i = j then 1 else 0) → (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) →
  IsTranscendenceBasis k ξ →
  ∃ (t : E) (Δ : MvPolynomial (Fin p) k) (Z : aux_sym_280 p) (R : Subalgebra k E) (h : A ≤ R) (ev : AuxStruct22 p × ℂ → R →ₐ[k] ℂ),
    AuxNs5296 ξ t Δ Z ∧ (∀ i, u i ∈ R ∧ ∃ S : Polynomial (MvPolynomial (Fin p) k), auxDef_7241 ξ t S = aeval ξ Δ * u i) ∧
    (∀ S : Polynomial (MvPolynomial (Fin p) k), ∃ hS : auxDef_7241 ξ t S ∈ R,
      ∀ q ∈ Z.aux_sym_8060, ev q ⟨_, hS⟩ = aux_sym_636 (aux_sym_4501 S) q) ∧
    ∀ U σ, Z.auxDef_2664 U σ → (∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U) ∧
      ∃ V : AuxStruct22 p → Matrix (Fin p) (Fin p) ℂ, ContinuousOn V U ∧ ∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ (a : A) j,
        fderiv ℂ (fun y' => ev (y', σ y') (Subalgebra.inclusion h a)) y (aux_decl_1015 j) =
          ∑ i, V y j i * ev (y, σ y) (Subalgebra.inclusion h (δ i a))

def derivationMatrixDetDef_19 : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (AuxStruct22 p)) (Φ : AuxStruct22 p → A →ₐ[k] ℂ) (g : AuxStruct22 p → ℂ)
  (V : AuxStruct22 p → Matrix (Fin p) (Fin p) ℂ), 0 < p → derivationAlgHomComplexDef_3 δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U → ContinuousOn V U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (aux_decl_1015 j) = ∑ i, V y j i * Φ y (δ i a)) →
    AuxNs4801 U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, auxDef_2736 (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

def aux_sym_309 : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p M m j r : ℕ)
  (x : Fin M → E) (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : aux_sym_280 p)
  (X : Fin M → Polynomial (MvPolynomial (Fin p) k)) (S : Fin r → Polynomial (MvPolynomial (Fin p) ℂ)),
  AuxNs5296 ξ t Δ Z → (∀ b, auxDef_7241 ξ t (X b) = aeval ξ Δ * x b) → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ q ∈ Z.aux_sym_8060,
    ‖aux_sym_636 (S i) q‖ ^ 2 * aux_sym_1914 (Z.aux_sym_177 (fun b => aux_sym_4501 (X b)) 1 q) ^ m ≤ B * (1 + aux_sym_1914 q.1) ^ j) →
      ∃ w : Fin r → E, LinearIndependent k w ∧ ∀ a, AuxNs6166 k x ξ m j (w a)

def AuxNs1162 : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (Y : AuxNs400 k E)
  (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : aux_sym_280 p)
  (X : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k)) (w : AuxStruct22 p × ℂ → ℝ) (B : ℝ), 0 < p →
  IsTranscendenceBasis k ξ → AuxNs5296 ξ t Δ Z → X 0 = Polynomial.C Δ → (∀ b, auxDef_7241 ξ t (X b) = aeval ξ Δ * Y.x b) →
  Z.complexDistDef_25 w →
  (∀ q ∈ Z.aux_sym_8060, w q ≤ B + Real.log (1 + aux_sym_1914 q.1) - Real.log (aux_sym_1914 (Z.aux_sym_177 (fun b => aux_sym_4501 (X b)) 1 q))) →
    ∃ (m : ℕ) (s : E), s ≠ 0 ∧ AuxNs6166 k Y.x ξ (m + 1) m s

def AuxNs836 : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] [Nonempty J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A)
  (b : J → A), A.FG → (∀ j, b j ≠ 0 ∧ ∃ β, a j β ≠ 0) →
  ∃ (q : ℕ) (z : Fin (q + 1) → A) (Y : AuxNs400 k E) (X : Fin (Y.M + 1) → A), z 0 ≠ 0 ∧
    IntermediateField.adjoin k (Set.range fun i => (z i : E) / z 0) = ⊤ ∧ (∀ i, Y.x i = (X i : E) / X 0) ∧
    (∀ W : (A →ₐ[k] ℂ) → ℝ, (∀ φ, 0 ≤ W φ) → (∀ j, ∃ B : ℝ, ∀ φ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
      ∃ B : ℝ, ∀ φ, W φ * ∑ i, ‖φ (X i)‖ ^ 2 ≤ B * ∑ i, ‖φ (z i)‖ ^ 2) ∧
    ∀ (O : ValuationSubring E) (m : ℕ) (s : E), (∀ i, ∃ i', O.valuation (s * (X i : E) ^ (m + 1)) ≤
      O.valuation (z i' : E) ^ m) → ∀ i j, ∃ β,
        O.valuation (s * (z 0 : E) * (aux_sym_62 τ i : A) * (b j : E) ^ (m + 1)) ≤ O.valuation (a j β : E) ^ (m + 1)

structure AuxStruct83 : Prop where
  fld_2861 : AuxNs5216.finsetDef_4 → finsetDef_181
  fld_997 : AuxNs5216.auxDef_8498 → derivationAlgHomSumDef
  aux_sym_8051 : AuxNs376.AuxNs6543 → intermediateFieldDerivationAlgHomDef_6 → intermediateFieldDerivationMatrixDef_4
  reg : AuxNs5216.auxDef_196 → intermediateFieldDerivationAlgHomDef_6 → aux_sym_8954
  fld_1447 : intermediateFieldNumberFieldMvpolyDef
  fld_156 : AuxNs5216.numberFieldMvpolyFinrankDef_21 → aux_sym_8954 → intermediateFieldNumberFieldMvpolyDef → intermediateFieldNumberFieldFinrankDef_38
  aux_sym_1781 : AuxNs5779 → AuxNs2591 → auxDef_868 → derivationMvpolyPolyDef_3 → intermediateFieldDerivationAlgHomDef_6 → derivationSumDef_9
  fld_2664 : matrixComplexAnalyticDef_2 → derivationMatrixDetDef_19
  aux_sym_1762 : mvpolyPolyLinIndepDef_3 → aux_sym_309
  below : mvpolyPolyLinIndepDef_2 → linIndepDef_3 → aux_sym_309 → AuxNs1162
  aux_sym_7596 : AuxNs836
  fld_877 : AuxNs2882 → mvpolyPolyComplexDef_46 → derivationSumDef_9 → derivationMatrixDetDef_19 → AuxNs1162 → AuxNs836 → derivationAlgHomSubalgebraDef_2
  aux_sym_2230 : AuxNs1184 → aux_sym_8954 → mvpolyAlgHomComplexDef_13
  fld_934 : AuxNs5216.intermediateFieldMvpolyFinsetDef_3 → aux_sym_8954 → intermediateFieldNumberFieldMvpolyDef → intermediateFieldMvpolyFinsetDef_6

structure aux_sym_4781 : Prop where
  compactness : AuxNs5216.finsetDef_4
  aux_sym_8805 : AuxNs5216.auxDef_8498
  evaluation : AuxNs5216.auxDef_196
  aux_sym_8020 : AuxNs5216.numberFieldMvpolyFinrankDef_21
  aux_sym_5960 : AuxNs376.AuxNs6543
  aux_sym_4316 : AuxNs5779
  aux_sym_1723 : AuxNs2591
  aux_sym_10591 : auxDef_868
  aux_sym_8161 : derivationMvpolyPolyDef_3
  aux_sym_5244 : matrixComplexAnalyticDef_2
  aux_sym_6648 : mvpolyPolyLinIndepDef_3
  aux_sym_1015 : mvpolyPolyComplexDef_46
  aux_sym_8483 : mvpolyPolyLinIndepDef_2
  aux_sym_8731 : linIndepDef_3
  aux_sym_5028 : AuxNs2882
  aux_sym_3601 : AuxNs5216.intermediateFieldMvpolyFinsetDef_3

theorem aux_lem_11717 (hm : AuxNs643) (l : AuxStruct243) (g : AuxStruct313) (x : AuxStruct83) (a : aux_sym_4781) :
    (auxDef_267 ∧ numberFieldMvpolyFinrankDef_57 ∧ AuxNs3606 ∧ auxDef_4835 ∧ AuxNs3857) ∧ mvpolyAlgHomComplexDef_13 ∧ mvpolySubringFinsetDef :=
  have aux_sym_5923 := x.reg a.evaluation l.aux_sym_7306
  have aux_sym_3262 : aux_decl_673 := ⟨x.fld_2861 a.compactness, x.fld_997 a.aux_sym_8805,
    x.fld_156 a.aux_sym_8020 aux_sym_5923 x.fld_1447, x.aux_sym_8051 a.aux_sym_5960 l.aux_sym_7306,
    x.fld_877 a.aux_sym_5028 a.aux_sym_1015
      (x.aux_sym_1781 a.aux_sym_4316 a.aux_sym_1723 a.aux_sym_10591 a.aux_sym_8161 l.aux_sym_7306) (x.fld_2664 a.aux_sym_5244)
      (x.below a.aux_sym_8483 a.aux_sym_8731 (x.aux_sym_1762 a.aux_sym_6648)) x.aux_sym_7596⟩
  ⟨aux_lem_28438 hm l aux_sym_3262, x.aux_sym_2230 (aux_lem_17677 hm l aux_sym_3262) aux_sym_5923,
    aux_lem_8510 g l.fld_1699 l.fld_439 (l.fld_1029 l.fld_439) (aux_lem_17677 hm l aux_sym_3262)
      (x.fld_934 a.aux_sym_3601 aux_sym_5923 x.fld_1447)⟩

end aux_sym_4033

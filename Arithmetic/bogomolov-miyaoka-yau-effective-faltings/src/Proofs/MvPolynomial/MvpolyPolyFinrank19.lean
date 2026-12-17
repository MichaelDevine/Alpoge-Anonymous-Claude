import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix44
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open MvPolynomial Module AuxNs6291 AuxNs5946 AuxNs6225
open AuxNs6225.aux_sym_170 (aux_sym_7835)
open scoped Classical

def ringHomComplexDef_5 : Prop := ∀ (σ : aux_sym_7787 →+* ℂ) (r m n N : ℕ) (y : ℕ → aux_sym_7787), aux_sym_4546 r y → AuxNs11 r (σ ∘ y) (m + 1) n N →
  aux_decl_136 (fun i : Fin r => y (2 * i + 1)) ≤ aux_decl_136 (fun i : Fin r => y (2 * i)) +
    ht (fun i : Fin (2 * r) => y i) / (m + 1) + (N + 2).factorial

def auxDef_7252 : Prop := ∀ (P : Type) [AuxNs32 P] (I J : P → Type) [∀ π, Finite (I π)] [∀ π, Finite (J π)]
  (R : ∀ π, (I π ⊕ J π → ℂ) → Prop) (m : P → ℕ), AuxNs1384 I → AuxNs1384 J → complexDef_57 (fun π => I π ⊕ J π) R → AuxNs5212 m →
  ∃ C : P → ℝ, AuxNs5212 C ∧ ∀ π, (∀ (L : Subfield ℂ) (τ : ℂ), AuxNs311 L τ → ∀ s ≠ 0, ∀ t ≠ 0, R π (Sum.elim s t) →
    aux_decl_389 L τ t ≤ aux_decl_389 L τ s) → ∀ (σ : aux_sym_7787 →+* ℂ), ∀ s ≠ 0, ∀ t ≠ 0, R π (σ ∘ Sum.elim s t) →
      aux_decl_136 t ≤ aux_decl_136 s + ht (Sum.elim s t) / (m π + 1) + C π

def AuxNs1919 : Prop := ∀ (κ : Type) [Finite κ] (p : MvPolynomial (Option κ) ℤ) (σ : aux_sym_7787 →+* ℂ) (a : κ → aux_sym_7787)
  (y : aux_sym_7787) (t : ℂ), aeval (fun o : Option κ => o.elim y a) p = 0 →
  aeval (fun o : Option κ => o.elim t (σ ∘ a)) p ≠ 0 → ht ![y] ≤ (aux_sym_5460 p + 1) ^ 2 * (ht a + 1) ∧
    AuxNs9.numberFieldDef_25 fun F _ _ _ => (∀ j, AuxStruct101 F (a j)) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ aux_sym_5460 p ∧
      Polynomial.aeval y q = 0

def complexDef_423 (p : ∀ (P : Type) [AuxNs32 P] (V κ : P → Type) [∀ π, Finite (κ π)] (_ : ∀ π, κ π → V π),
    (∀ π, (V π → ℂ) → Prop) → Prop) : Prop := ∀ (P : Type) [AuxNs32 P] (V κ : P → Type) [∀ π, Finite (κ π)]
  (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), AuxNs1384 κ → complexDef_57 V R → (∀ π, AuxNs397 (a π) (R π)) → p P V κ a R

def auxDef_8351 : Prop := complexDef_423 fun P _ V _ _ a R => ∀ (I : P → Type) [∀ π, Finite (I π)] S, auxDef_8412 V I S →
  ∃ c : P → ℕ, AuxNs5212 c ∧ ∀ π (σ : aux_sym_7787 →+* ℂ) (y : V π → aux_sym_7787) v, R π (σ ∘ y) →
    ht (S π ⟨aux_sym_7787, y, v⟩) ≤ c π * (ht (y ∘ a π) + 1) ∧ AuxNs9.numberFieldDef_25 fun F _ _ _ => (∀ j, AuxStruct101 F (y (a π j))) → ∀ i,
      ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (show aux_sym_7787 from S π ⟨aux_sym_7787, y, v⟩ i) q = 0

def auxDef_132 : Prop := complexDef_423 fun P _ V _ _ a R => ∀ f, aux_sym_87 V f → ∃ C : P → ℝ, AuxNs5212 C ∧
  ∀ π (σ : aux_sym_7787 →+* ℂ) (y : V π → aux_sym_7787), R π (σ ∘ y) → AuxNs9.numberFieldDef_25 fun F _ _ _ => (∀ j, AuxStruct101 F (y (a π j))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C π * (ht (y ∘ a π) + 1)) ∧
      ∀ v : AbsoluteValue aux_sym_7787 ℝ, IsNonarchimedean v → v M * f π ⟨aux_sym_7787, y, v⟩ ≤ 1

def AuxNs228 : Prop := complexDef_423 fun P _ V _ _ a R => ∀ f (ε : P → ℝ), AuxNs3956 V f → (AuxNs5212 fun π => (ε π)⁻¹) →
  ∃ C : P → ℝ, AuxNs5212 C ∧ ∀ π, 0 < ε π → (∀ (L : Subfield ℂ) (τ : ℂ), AuxNs311 L τ → ∀ x, R π x →
    0 ≤ aux_sym_181 fun b : aux_sym_3292 L τ => f π ⟨ℂ, x, aux_sym_7835 b.1⟩) → ∀ (σ : aux_sym_7787 →+* ℂ) (y : V π → aux_sym_7787), R π (σ ∘ y) →
      AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ T : Ext E, (∀ v, AuxStruct101 E (y v)) → AuxStruct29.auxDef_241 T (fun v => f π ⟨aux_sym_7787, y, v⟩) ∧
        -(finrank ℚ E * (ε π * ht (y ∘ a π) + C π)) ≤ T.aux_sym_134 fun v => f π ⟨aux_sym_7787, y, v⟩

def auxDef_10084 : Prop := aux_sym_170.auxDef_208 → aux_sym_170.Integral → RingHomStruct3 → complexDef_653
def auxDef_5986 : Prop := AuxNs9.AuxNs1230 → AuxStruct29.finrankLogSumDef → RingHomStruct3 → ringHomComplexDef_5
def auxDef_1275 : Prop := AuxNs9.AuxNs1230 → auxDef_13715 → MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → subfieldComplexListDef → RingHomStruct3 → ringHomComplexDef_5 → auxDef_7252
def AuxNs2010 : Prop := AuxNs9.AuxNs1230 → AuxStruct29.finrankLogSumDef → AuxNs1919
def auxDef_1221 : Prop := AuxNs9.AuxNs1230 → AuxStruct29.AuxNs404 → MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → AuxNs141 → AuxNs1919 → auxDef_8351
def AuxNs2592 : Prop := AuxNs9.AuxNs1230 → aux_sym_170.polyFinrankLogDef → aux_decl_1014 → auxDef_8351 → auxDef_132
def auxDef_4231 : Prop := ValuationNormNnrealStruct → AuxNs9.AuxNs1230 → AuxStruct29.finrankLogSumDef → MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → aux_decl_1014 → auxDef_7252 →
  auxDef_8351 → AuxNs228

end aux_sym_5167.aux_sym_7037

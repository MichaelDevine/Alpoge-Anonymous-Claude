import Proofs.General.AuxLemmas259
import Proofs.Scheme.SchemeNumberFieldMatrix6
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq2
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open AuxNs1944 AuxNs372 AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 NumberField Module Height

def matrixLinearMapSumDef_3 {g : ℕ} (L : AddSubgroup (aux_sym_9092 (Fin g))) (φ : Fin 8 → aux_sym_9092 (Fin (8 * g)) →ₗ[ℚ] aux_sym_9092 (Fin g)) : Prop :=
  ∃ a : Matrix (Fin 4) (Fin 4) ℤ, ∀ b, b ∈ aux_sym_1701.AuxStruct291 _ ↔ ∀ i : Fin 4,
    aux_sym_574 L (φ (i.castAdd 4) b) ∧ φ (i.natAdd 4) b - ∑ j, a i j • φ (j.castAdd 4) b ∈ L

def AuxNs1558 : Prop := ∀ (K M : AuxStruct297) (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) (ε : ℚ → aux_sym_4014) (g : ℕ) (X : Ab M e ε (Fin g))
  (π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A), aux_sym_3305 A X π →
    ∃ W φ l, aux_sym_3254 X π W φ l ∧ (∀ γ, aux_sym_4831 A ε γ → aux_sym_10258 ε π φ γ) ∧ matrixLinearMapSumDef_3 π.ker φ

def matrixAlgHomComplexDef_3 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) c ε θ,
  aux_sym_6412 (algebraMap aux_sym_7787 ℂ) Ω c ε θ → AuxNs1904 Ω

def AuxNs2637 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (K M : AuxStruct297) [NumberField K] (A : AuxNs6036 K) (ε : ℚ → aux_sym_4014) (g : ℕ)
  (X : Ab M (algebraMap aux_sym_7787 ℂ) ε (Fin g)) π, aux_sym_3305 (⟨A.toOver, A.grp, A.proper, A.integral⟩ : AuxNs4256 K) X π →
    ∃ m u, 0 < m ∧ AuxNs1110 A (algebraMap K aux_sym_7787) X.Ω m u ∧
      ∀ b : aux_sym_9092 (Fin g), Dual.aux_sym_5201 X.Ω (Sum.elim b.1 b.2) ∈ u.ker ↔ b ∈ π.ker

def AuxNs4731 : Prop := ∀ (g l : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
  (L : AddSubgroup (aux_sym_9092 (Fin g))) (φ : Fin 8 → aux_sym_9092 (Fin (8 * g)) →ₗ[ℚ] aux_sym_9092 (Fin g)) (Λ : AddSubgroup (Fin g → ℂ)),
  aux_sym_4990 Ω → aux_sym_4990 W → AuxNs199 W Ω φ l → (∀ x : Fin 8 → aux_sym_9092 (Fin g), ∃ b, ∀ i, φ i b = x i) → matrixLinearMapSumDef_3 L φ →
  (∀ z ∈ Λ, AuxNs5872 Ω 1 z) → (∀ b : aux_sym_9092 (Fin g), Dual.aux_sym_5201 Ω (Sum.elim b.1 b.2) ∈ Λ ↔ b ∈ L) → ∃ T, matrixLinearMapComplexDef_6 Ω Λ W T

def AuxNs773 : Prop := ∀ (g R : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
  (y : aux_sym_10374 g R → L), matrixComplexDef_138 R W ≠ 0 → ringHomComplexDef_4 i (matrixComplexDef_138 R W) y →
    numberFieldFinrankRingHomDef_10 W R (2 * logHeight y / finrank ℚ L)

def auxDef_1349 (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let D := AuxNs5712.auxDef_743 (g + R g n + d)
  (4 * g + 1) * (D.factorial + AuxNs5712.auxDef_7910 D) + C (8 * g + n + R g n + D)

def AuxNs3254 : Prop := AuxNs5336 → AuxNs1558 → matrixAlgHomComplexDef_3 → AuxNs2637 → AuxNs4731 → AuxNs773 →
  ∀ (M₁ R : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Monotone C → (AuxNs6656.numberFieldMatrixFinrankDef_2 M₁ fun g n M d => C (g + n + M + d)) →
    (∀ g n, 0 < R g n ∧ 8 ∣ R g n ∧ M₁ (8 * g) n ∣ R g n) → intermediateFieldNumberFieldMatrixDef R (auxDef_1349 R C)

end aux_sym_5167.aux_sym_6953.Dual

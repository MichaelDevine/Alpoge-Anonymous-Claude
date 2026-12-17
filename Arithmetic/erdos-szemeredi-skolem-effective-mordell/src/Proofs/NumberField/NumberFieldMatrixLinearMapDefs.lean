import Proofs.NumberField.NumberFieldMatrixLinearMapDefs2
import Proofs.NumberField.NumberFieldMatrixLinearMap

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M L : AuxStruct297} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ}
  {ε : ℚ → aux_sym_4014} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)}

structure aux_sym_3254 (X : Ab M e ε (Fin g)) (π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A) (W : Matrix n n ℂ)
    (φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)) (l : ℕ) : Prop where
  aux_sym_8675 : aux_sym_3305 A X π
  sg : aux_sym_4990 W
  iso : AuxNs199 W X.Ω φ l
  aux_sym_1139 : ∀ x : ι → aux_sym_9092 (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ aux_sym_1701.AuxStruct291 n
  up : ∀ a ∈ aux_sym_1701.AuxStruct291 n, ∀ i, π (l • φ i a) = 0

def aux_sym_10258 (ε : ℚ → aux_sym_4014) (π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A) (φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)) (γ : AuxNs181 K) :
    Prop :=
  aux_sym_4831 A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (aux_sym_4960 a b)) = ε (aux_sym_4960 (U a) (U b))) →
    ∃ U' : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ aux_sym_1701.AuxStruct291 n → U' a - a ∈ aux_sym_1701.AuxStruct291 n

def aux_sym_8272 {C : Type} [AddCommGroup C] (w : AuxNs181 K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : aux_sym_4014 →+* PadicAlgCl p) (γ : AuxNs181 K), m < p → ringHomPrimeNormDef_7 i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end aux_sym_4240.aux_sym_7528

end

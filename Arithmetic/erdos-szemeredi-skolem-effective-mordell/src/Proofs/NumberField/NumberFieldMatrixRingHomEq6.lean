import Proofs.Matrix.MatrixLinearMapRingHom
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.IntermediateField.IntermediateFieldNumberField3

open Module Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917
open AuxNs1944 hiding aux_sym_4014
open IntermediateFieldNumberFieldNs10 (aux_sym_4014)
open scoped InnerProductSpace
noncomputable section
namespace aux_sym_4240

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AuxStruct297} [NumberField M] {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014}

structure Ab (M : AuxStruct297) (e : aux_sym_4014 →+* ℂ) (ε : ℚ → aux_sym_4014) (n : Type) [Fintype n] [DecidableEq n] where
  θ : aux_sym_9092 n → aux_sym_4014
  Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)
  Ω : Matrix n n ℂ
  c : ℂ
  aux_sym_7835 : aux_sym_3574 ε θ Φ
  aux_sym_5355 : aux_sym_6412 e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_12496 (t : ℚ) (a : aux_sym_9092 n) : aux_sym_152 (t • a) = (t : ℝ) • aux_sym_152 a := by ext <;> simp [aux_sym_152]

structure AuxNs3292 (Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)) (l : ℕ) (L : AddSubgroup (aux_sym_9092 n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, aux_sym_4960 a b = z
  le : ∀ a ∈ L, l • a ∈ AuxStruct291 n
  aux_sym_472 : ∀ g (a a' : aux_sym_9092 n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end aux_sym_4240

end

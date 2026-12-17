import Proofs.Computability.ComputableListDefs
set_option autoImplicit false
noncomputable section
namespace aux_sym_4970
open MvPolynomial
def aux_sym_3428 {α : Type} (e e' : ℕ → α) (n : ℕ) : α := if n % 2 = 0 then e (n / 2) else e' (n / 2)
inductive AuxStruct153 : Type
  | add | mul | one
  | not (φ : AuxStruct153) | and (φ ψ : AuxStruct153) | ex (φ : AuxStruct153) | all (φ : AuxStruct153)
  | aux_sym_9758 (f : ℕ → ℕ) (r : ℕ → ℕ → ℕ) (hf : Primrec f) (hr : Primrec₂ r) (φ : AuxStruct153)
def AuxStruct153.aux_sym_305 (K : Type) [Field K] : AuxStruct153 → ℕ → (ℕ → K) → Prop
  | .add, _, e => e 0 + e 1 = e 2
  | .mul, _, e => e 0 * e 1 = e 2
  | .one, _, e => e 0 = 1
  | .not φ, n, e => ¬ φ.aux_sym_305 K n e
  | .and φ ψ, n, e => φ.aux_sym_305 K n e ∧ ψ.aux_sym_305 K n e
  | .ex φ, n, e => ∃ e', φ.aux_sym_305 K n (aux_sym_3428 e e')
  | .all φ, n, e => ∀ i < n.unpair.2, φ.aux_sym_305 K (Nat.pair n.unpair.1 i) e
  | .aux_sym_9758 f r _ _ φ, n, e => φ.aux_sym_305 K (f n) fun i => e (r n i)
abbrev E := ℕ → ℂ
def aux_sym_8606 {α : Type} (enc : α → ℕ) (P : α → E → Prop) : Prop := ∃ φ : AuxStruct153, ∀ a e, P a e ↔ φ.aux_sym_305 ℂ (enc a) e
def aux_sym_8461 : Prop := ∀ (φ : AuxStruct153) (n : ℕ), ∃ T : Finset (Finset (MvPolynomial ℕ ℤ) × MvPolynomial ℕ ℤ), ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K),
  φ.aux_sym_305 K n e ↔ ∃ t ∈ T, (∀ p ∈ t.1, aeval e p = 0) ∧ aeval e t.2 ≠ 0
def auxDef_2600 : Prop := ∀ (φ : AuxStruct153) (n : ℕ → ℕ) (c : E), (∀ e, ∃ w, φ.aux_sym_305 ℂ (n w) (aux_sym_3428 c e)) → ∃ W, ∀ e, ∃ w ≤ W, φ.aux_sym_305 ℂ (n w) (aux_sym_3428 c e)
def computableDef_188 : Prop := ∀ P : ℕ × ℕ → E → Prop, aux_sym_8606 (fun a => Nat.pair a.1 a.2) P → (∀ k e, ∃ w, P (k, w) e) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k e, ∃ w ≤ G k, P (k, w) e
inductive aux_sym_8519 | n | k | e
abbrev aux_sym_10005 : aux_sym_8519 → Type
  | .n => ℕ
  | .k => ℂ
  | .e => E
abbrev aux_sym_6412 := AuxNs1903.AuxNs3011 aux_sym_10005
def aux_sym_225 (M : aux_sym_6412) (a : ℕ) : M.T .n := M.aux_sym_373 (n := .n) (0 : ℕ) (fun a _ : ℕ => a + 1) a
def aux_sym_2124 (M : aux_sym_6412) (e : M.T .e) (i : ℕ) : M.T .k := M.ap (a := .e) (b := .n) (c := .k) (fun e i => e i) e (aux_sym_225 M i)
def AuxNs1035 (M : aux_sym_6412) (F : Field (M.T .k)) : Prop := (∀ x y, F.add x y = M.ap (a := .k) (b := .k) (c := .k) (· + ·) x y) ∧
  (∀ x y, F.mul x y = M.ap (a := .k) (b := .k) (c := .k) (· * ·) x y) ∧ F.one = M.aux_sym_1771 (a := .k) (1 : ℂ)
def auxDef_380 : Prop := (∀ f : ℕ → ℕ → ℕ, Primrec₂ f → AuxNs1903.aux_sym_9184 fun M : aux_sym_6412 => ∀ a b, M.ap (a := .n) (b := .n) (c := .n) f (aux_sym_225 M a) (aux_sym_225 M b) = aux_sym_225 M (f a b)) ∧
  AuxNs1903.aux_sym_9184 fun M : aux_sym_6412 => ∀ x a, M.aux_sym_1168 (a := .n) (b := .n) (· < ·) x (aux_sym_225 M a) ↔ ∃ i < a, x = aux_sym_225 M i
def auxDef_9620 : Prop := AuxNs1903.aux_sym_9184 fun M : aux_sym_6412 => (∃ F : Field (M.T .k), AuxNs1035 M F ∧ @IsAlgClosed _ F ∧ @CharZero _ F.toDivisionRing.toRing.toAddGroupWithOne.toAddMonoidWithOne) ∧
  ∀ (v : ℕ → M.T .k) (m : ℕ), ∃ e, ∀ i < m, aux_sym_2124 M e i = v i
def auxDef_1254 : Prop := ∀ φ : AuxStruct153, AuxNs1903.aux_sym_9184 fun M : aux_sym_6412 => ∀ F : Field (M.T .k), AuxNs1035 M F → ∀ a e,
  M.aux_sym_1168 (a := .n) (b := .e) (φ.aux_sym_305 ℂ) (aux_sym_225 M a) e ↔ @AuxStruct153.aux_sym_305 _ F φ a (aux_sym_2124 M e)
def auxDef_7186 : Prop := auxDef_380 → auxDef_9620 → auxDef_1254
def auxDef_9513 : Prop := AuxNs1903.computableDef_191 → aux_sym_8461 → auxDef_2600 → auxDef_380 → auxDef_9620 → auxDef_1254 → computableDef_188
end aux_sym_4970

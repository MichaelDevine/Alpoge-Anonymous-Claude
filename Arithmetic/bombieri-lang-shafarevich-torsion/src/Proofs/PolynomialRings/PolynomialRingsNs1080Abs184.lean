import Proofs.CoreArithmetic.CoreArithmeticNs1040CoreArithmeticNs1754
set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080
open MvPolynomial
def absDef_184 {α : Type} (e e' : ℕ → α) (n : ℕ) : α := if n % 2 = 0 then e (n / 2) else e' (n / 2)
inductive ArtinGaloisNs1316 : Type
  | add | mul | one
  | not (φ : ArtinGaloisNs1316) | and (φ ψ : ArtinGaloisNs1316) | ex (φ : ArtinGaloisNs1316) | all (φ : ArtinGaloisNs1316)
  | core_arithmetic_eq_lem_22754 (f : ℕ → ℕ) (r : ℕ → ℕ → ℕ) (hf : Primrec f) (hr : Primrec₂ r) (φ : ArtinGaloisNs1316)
def ArtinGaloisNs1316.IsSaturated (K : Type) [Field K] : ArtinGaloisNs1316 → ℕ → (ℕ → K) → Prop
  | .add, _, e => e 0 + e 1 = e 2
  | .mul, _, e => e 0 * e 1 = e 2
  | .one, _, e => e 0 = 1
  | .not φ, n, e => ¬ φ.IsSaturated K n e
  | .and φ ψ, n, e => φ.IsSaturated K n e ∧ ψ.IsSaturated K n e
  | .ex φ, n, e => ∃ e', φ.IsSaturated K n (absDef_184 e e')
  | .all φ, n, e => ∀ i < n.unpair.2, φ.IsSaturated K (Nat.pair n.unpair.1 i) e
  | .core_arithmetic_eq_lem_22754 f r _ _ φ, n, e => φ.IsSaturated K (f n) fun i => e (r n i)
abbrev E := ℕ → ℂ
def CoreArithmeticNs3170 {α : Type} (enc : α → ℕ) (P : α → E → Prop) : Prop := ∃ φ : ArtinGaloisNs1316, ∀ a e, P a e ↔ φ.IsSaturated ℂ (enc a) e
def IsMvpolyPolyIffPred26 : Prop := ∀ (φ : ArtinGaloisNs1316) (n : ℕ), ∃ T : Finset (Finset (MvPolynomial ℕ ℤ) × MvPolynomial ℕ ℤ), ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K),
  φ.IsSaturated K n e ↔ ∃ t ∈ T, (∀ p ∈ t.1, aeval e p = 0) ∧ aeval e t.2 ≠ 0
def IsExpMonoSuppEventuallyPred : Prop := ∀ (φ : ArtinGaloisNs1316) (n : ℕ → ℕ) (c : E), (∀ e, ∃ w, φ.IsSaturated ℂ (n w) (absDef_184 c e)) → ∃ W, ∀ e, ∃ w ≤ W, φ.IsSaturated ℂ (n w) (absDef_184 c e)
def IsComputableAbsExistsPred : Prop := ∀ P : ℕ × ℕ → E → Prop, CoreArithmeticNs3170 (fun a => Nat.pair a.1 a.2) P → (∀ k e, ∃ w, P (k, w) e) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k e, ∃ w ≤ G k, P (k, w) e
inductive AbsAbsVariant | n | k | e
abbrev MatrixLinearNs2678 : AbsAbsVariant → Type
  | .n => ℕ
  | .k => ℂ
  | .e => E
abbrev MatrixLinearNs1644 := CoreArithmeticNs1040.CoreArithmeticNs1754 MatrixLinearNs2678
def val_iff_lem_8 (M : MatrixLinearNs1644) (a : ℕ) : M.T .n := M.abelian_heights_le_lem_14 (n := .n) (0 : ℕ) (fun a _ : ℕ => a + 1) a
def polynomial_rings_eq_lem_1228 (M : MatrixLinearNs1644) (e : M.T .e) (i : ℕ) : M.T .k := M.ap (a := .e) (b := .n) (c := .k) (fun e i => e i) e (val_iff_lem_8 M i)
def MatrixLinearNs364 (M : MatrixLinearNs1644) (F : Field (M.T .k)) : Prop := (∀ x y, F.add x y = M.ap (a := .k) (b := .k) (c := .k) (· + ·) x y) ∧
  (∀ x y, F.mul x y = M.ap (a := .k) (b := .k) (c := .k) (· * ·) x y) ∧ F.one = M.matrix_linear_le_lem_368 (a := .k) (1 : ℂ)
def IsPolynomialRingsEqPred18 : Prop := (∀ f : ℕ → ℕ → ℕ, Primrec₂ f → CoreArithmeticNs1040.PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ a b, M.ap (a := .n) (b := .n) (c := .n) f (val_iff_lem_8 M a) (val_iff_lem_8 M b) = val_iff_lem_8 M (f a b)) ∧
  CoreArithmeticNs1040.PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ x a, M.matrix_linear_iff_lem_120 (a := .n) (b := .n) (· < ·) x (val_iff_lem_8 M a) ↔ ∃ i < a, x = val_iff_lem_8 M i
def IsPolyDiscrFinrankExistsPred2 : Prop := CoreArithmeticNs1040.PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => (∃ F : Field (M.T .k), MatrixLinearNs364 M F ∧ @IsAlgClosed _ F ∧ @CharZero _ F.toDivisionRing.toRing.toAddGroupWithOne.toAddMonoidWithOne) ∧
  ∀ (v : ℕ → M.T .k) (m : ℕ), ∃ e, ∀ i < m, polynomial_rings_eq_lem_1228 M e i = v i
def IsPolynomialRingsEqPred76 : Prop := ∀ φ : ArtinGaloisNs1316, CoreArithmeticNs1040.PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ F : Field (M.T .k), MatrixLinearNs364 M F → ∀ a e,
  M.matrix_linear_iff_lem_120 (a := .n) (b := .e) (φ.IsSaturated ℂ) (val_iff_lem_8 M a) e ↔ @ArtinGaloisNs1316.IsSaturated _ F φ a (polynomial_rings_eq_lem_1228 M e)
def IsPolynomialRingsEqPred808 : Prop := IsPolynomialRingsEqPred18 → IsPolyDiscrFinrankExistsPred2 → IsPolynomialRingsEqPred76
def IsPolynomialRingsEqPred1122 : Prop := CoreArithmeticNs1040.ComputableStruct12 → IsMvpolyPolyIffPred26 → IsExpMonoSuppEventuallyPred → IsPolynomialRingsEqPred18 → IsPolyDiscrFinrankExistsPred2 → IsPolynomialRingsEqPred76 → IsComputableAbsExistsPred
end PolynomialRingsNs1080

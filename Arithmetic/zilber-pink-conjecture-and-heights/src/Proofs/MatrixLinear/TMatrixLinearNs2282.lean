import Mathlib

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds.T
open Finset

class Sc where
  F : ℕ → ℕ
  mono : Monotone F
  le : ∀ R, ack 6 R ≤ F R
def MatrixLinearNs2282 [Sc] (k R : ℕ) : ℕ := Sc.F^[k] R
structure CoreArithmeticNs2664 where
  p : ℕ → Prop
  mono : ∀ {R R'}, p R → R ≤ R' → p R'
class Sized2 (α : Type*) where
  CoreArithmeticNs3798 : α → CoreArithmeticNs2664
def CoreArithmeticNs3798 {α : Type*} [Sized2 α] (x : α) : CoreArithmeticNs2664 := Sized2.CoreArithmeticNs3798 x
def CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (S T : CoreArithmeticNs2664) : CoreArithmeticNs2664 := ⟨fun R => S.p R ∧ T.p R, fun h l => ⟨S.mono h.1 l, T.mono h.2 l⟩⟩
def CoreArithmeticNs2664.top : CoreArithmeticNs2664 := ⟨fun _ => True, fun _ _ => trivial⟩
def CoreArithmeticNs2664.all {ι : Sort*} (T : ι → CoreArithmeticNs2664) : CoreArithmeticNs2664 := ⟨fun R => ∀ i, (T i).p R, fun h l i => (T i).mono (h i) l⟩
def CoreArithmeticNs2664.convexMeasureDef_16 (p : ℕ → Prop) : CoreArithmeticNs2664 := ⟨fun R => ∃ R' ≤ R, p R', fun ⟨r, a, b⟩ l => ⟨r, a.trans l, b⟩⟩
class ArtinGaloisNs846 (S T : CoreArithmeticNs2664) : Prop where
  le : ∀ R, S.p R → T.p R
class CombinatoricsGraphNs772 (a b : Bool) : Prop where
  eq : a = b
instance (a : Bool) : CombinatoricsGraphNs772 a a := ⟨rfl⟩
class Le (j k : ℕ) : Prop where
  le : j ≤ k
class MatrixLinearNs1814 (j : ℕ) : Prop
instance (priority := 10) (j : ℕ) : MatrixLinearNs1814 j := ⟨⟩
instance (i j : ℕ) [MatrixLinearNs1814 i] [MatrixLinearNs1814 j] : MatrixLinearNs1814 (Nat.add i j) := ⟨⟩
instance {j k : ℕ} [MatrixLinearNs1814 j] [MatrixLinearNs1814 k] [h : CombinatoricsGraphNs772 (Nat.ble j k) true] : Le j k := ⟨Nat.le_of_ble_eq_true h.eq⟩
class MatrixLinearNs1520 (j m : ℕ) : Prop where
  le : j ≤ m
class MatrixLinearNs2450 (j m : ℕ) (n : outParam ℕ) : Prop where
  le : j ≤ n * m
section
variable {i j k m n c d : ℕ}
instance [MatrixLinearNs1814 j] : MatrixLinearNs1814 (Nat.mul n j) := ⟨⟩
instance : MatrixLinearNs1520 j j := ⟨le_rfl⟩
instance [h : CombinatoricsGraphNs772 (Nat.ble j m) true] : MatrixLinearNs1520 j m := ⟨Nat.le_of_ble_eq_true h.eq⟩
instance [h : MatrixLinearNs1520 j m] : MatrixLinearNs1520 j (Nat.add m i) := ⟨h.le.trans (m.le_add_right i)⟩
instance [h : MatrixLinearNs1520 j m] : MatrixLinearNs1520 j (Nat.add i m) := ⟨h.le.trans (m.le_add_left i)⟩
instance [x : MatrixLinearNs2450 i m c] [y : MatrixLinearNs2450 j m d] : MatrixLinearNs2450 (Nat.add i j) m (Nat.add c d) := ⟨(Nat.add_le_add x.le y.le).trans (Nat.add_mul c d m).ge⟩
instance [x : MatrixLinearNs2450 j m c] : MatrixLinearNs2450 (Nat.mul n j) m (Nat.mul n c) := ⟨(Nat.mul_le_mul_left n x.le).trans (Nat.mul_assoc n c m).ge⟩
instance [h : MatrixLinearNs1520 j m] : MatrixLinearNs2450 j m 1 := ⟨h.le.trans (one_mul m).ge⟩
instance (priority := 10) [MatrixLinearNs1814 j] [x : MatrixLinearNs2450 j m c] [h : CombinatoricsGraphNs772 (Nat.ble c n) true] : Le j (Nat.mul n m) :=
  ⟨x.le.trans (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true h.eq))⟩
end
abbrev convex_measure_le_lem_54 (h : ℕ) : ℕ := Nat.pow (Nat.pow 10 100) h
instance ArtinGaloisNs846.self {S : CoreArithmeticNs2664} : ArtinGaloisNs846 S S := ⟨fun _ => id⟩
instance ArtinGaloisNs846.computable_eq_lem_10 {S T U : CoreArithmeticNs2664} [x : ArtinGaloisNs846 S T] : ArtinGaloisNs846 (S.core_arithmetic_eq_lem_264 U) T := ⟨fun R s => x.le R s.1⟩
instance ArtinGaloisNs846.snd {S T U : CoreArithmeticNs2664} [x : ArtinGaloisNs846 S T] : ArtinGaloisNs846 (U.core_arithmetic_eq_lem_264 S) T := ⟨fun R s => x.le R s.2⟩
section
variable [Sc]
class ArtinGaloisNs1958 (S T : CoreArithmeticNs2664) (k : ℕ) : Prop where
  le : ∀ R, S.p R → T.p (MatrixLinearNs2282 k R)
class AbelianHeightsNs314 (S T : CoreArithmeticNs2664) (k : outParam ℕ) : Prop where
  le : ∀ R, S.p R → T.p (MatrixLinearNs2282 k R)
inductive WittSubspaceNs304 {β : Type*} (S : CoreArithmeticNs2664) (k : ℕ) (F : β → CoreArithmeticNs2664) (P : β → Prop) : Prop
  | intro (c : β) [b : ArtinGaloisNs1958 S (F c) k] (h : P c)

variable {S T U V : CoreArithmeticNs2664} {i j k a b R R' : ℕ} {α β : Type*}
theorem inj_eq_lem_186 (i j R : ℕ) : MatrixLinearNs2282 (i + j) R = MatrixLinearNs2282 i (MatrixLinearNs2282 j R) := Function.iterate_add_apply _ _ _ _
theorem matrix_linear_le_lem_576 (k R : ℕ) : R ≤ MatrixLinearNs2282 k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le.trans (Sc.le n)) k R
theorem mono_eq_lem_126 (h : j ≤ k) (h' : R ≤ R') : MatrixLinearNs2282 j R ≤ MatrixLinearNs2282 k R' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact (Sc.mono.iterate j h').trans (inj_eq_lem_186 d j R' ▸ matrix_linear_le_lem_576 d _)
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (M : ℕ) : (M + 2) ^ (M + 2) ≤ MatrixLinearNs2282 1 M ∧ 250 ≤ MatrixLinearNs2282 1 M := by
  have h : _ < ack 6 M := (ack_ack_lt_ack_max_add_two 3 3 M).trans_le (ack_mono_left M (show max 3 3 + 2 ≤ 6 by decide))
  have e : 8 ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right two_pos (show 3 ≤ M + 3 by omega)
  have s : ∀ n, (n + 2) * (n + 2) + 1 ≤ 2 ^ (n + 3) := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; nlinarith
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)] at h
  have u := Nat.pow_le_pow_right two_pos (s M)
  have v := Nat.pow_le_pow_right two_pos e
  have w := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M + 2)).le (M + 2)
  rw [← pow_mul] at w
  rw [pow_succ] at u
  exact ⟨le_trans (by omega) (Sc.le M), le_trans (by omega) (Sc.le M)⟩
theorem AbelianHeightsNs314.core_arithmetic_mem_lem_1114 (h : ∀ R, T.p R → U.p R) [x : AbelianHeightsNs314 S T i] : AbelianHeightsNs314 S U i := ⟨fun R s => h _ (x.le R s)⟩
theorem AbelianHeightsNs314.up (h : ∀ R, T.p R → U.p ((R + 2) ^ (R + 2))) [x : AbelianHeightsNs314 S T i] : AbelianHeightsNs314 S U (Nat.add 1 i) :=
  ⟨fun R s => U.mono (h _ (x.le R s)) ((matrix_linear_mem_of_mvpoly_poly_lem_134 _).1.trans_eq (inj_eq_lem_186 1 i R).symm)⟩
instance (priority := 50) ArtinGaloisNs1958.convexMeasureDef_16 [CombinatoricsGraphNs772 (Nat.ble k k) true] [x : AbelianHeightsNs314 S T j] [Le j k] : ArtinGaloisNs1958 S T k := ⟨fun R s => T.mono (x.le R s) (mono_eq_lem_126 Le.le le_rfl)⟩
instance (priority := 100) AbelianHeightsNs314.coreArithmeticDef_56 [x : ArtinGaloisNs1958 U T i] [y : AbelianHeightsNs314 S U j] : AbelianHeightsNs314 S T (Nat.add i j) :=
  ⟨fun R s => T.mono (x.le _ (y.le R s)) (inj_eq_lem_186 i j R).ge⟩
instance (priority := 2000) AbelianHeightsNs314.self [x : ArtinGaloisNs846 S T] : AbelianHeightsNs314 S T 0 := ⟨x.le⟩
instance AbelianHeightsNs314.top : AbelianHeightsNs314 S .top 0 := ⟨fun _ _ => trivial⟩
instance AbelianHeightsNs314.core_arithmetic_eq_lem_264 [x : AbelianHeightsNs314 S T i] [y : AbelianHeightsNs314 S U j] : AbelianHeightsNs314 S (T.core_arithmetic_eq_lem_264 U) (Nat.add i j) :=
  ⟨fun R s => ⟨T.mono (x.le R s) (mono_eq_lem_126 (i.le_add_right j) le_rfl), U.mono (y.le R s) (mono_eq_lem_126 (j.le_add_left i) le_rfl)⟩⟩
theorem AbelianHeightsNs314.val_sum_le_lem_4 (h : ∀ R, T.p R → U.p R → V.p ((R + 2) ^ (R + 2))) [AbelianHeightsNs314 S T i] [AbelianHeightsNs314 S U j] : AbelianHeightsNs314 S V (Nat.add 1 (Nat.add i j)) :=
  .up (T := T.core_arithmetic_eq_lem_264 U) fun R s => h R s.1 s.2
theorem ArtinGaloisNs1958.mono (x : ArtinGaloisNs1958 S T j) (h : j ≤ k) : ArtinGaloisNs1958 S T k := ⟨fun R s => T.mono (x.le R s) (mono_eq_lem_126 h le_rfl)⟩
instance (priority := 40) ArtinGaloisNs1958.polynomialRingsDef_42 [CombinatoricsGraphNs772 (Nat.ble a a) true] [x : AbelianHeightsNs314 S T j] [Le j (Nat.mul a k)] : ArtinGaloisNs1958 S T (Nat.mul a k) :=
  ArtinGaloisNs1958.mono ⟨x.le⟩ Le.le
class Ext (S U T V : CoreArithmeticNs2664) : Prop where
  IsMvpolyPolyCardExistsPred10 : ∀ {i}, AbelianHeightsNs314 S U i → AbelianHeightsNs314 T V i
instance : Ext S U S U := ⟨id⟩
instance {W : CoreArithmeticNs2664} [e : Ext S U T V] : Ext S U (W.core_arithmetic_eq_lem_264 T) (W.core_arithmetic_eq_lem_264 V) := ⟨fun x => ⟨fun R s => ⟨W.mono s.1 (matrix_linear_le_lem_576 _ R), (e.IsMvpolyPolyCardExistsPred10 x).le R s.2⟩⟩⟩

namespace WittSubspaceNs304
variable {F : β → CoreArithmeticNs2664} {P Q : β → Prop}
theorem ex (h : WittSubspaceNs304 S k F P) : ∃ c, ArtinGaloisNs1958 S (F c) k ∧ P c := by obtain ⟨c, h⟩ := h; exact ⟨c, inferInstance, h⟩
theorem core_arithmetic_eq_lem_15082 (h : WittSubspaceNs304 S k F P) : ∃ c, P c := h.ex.imp fun _ => And.right
theorem elim {q : Prop} (h : WittSubspaceNs304 S k F P) (f : ∀ c, P c → [ArtinGaloisNs1958 S (F c) k] → q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem core_arithmetic_eq_lem_240 (h : WittSubspaceNs304 T i F P) (f : ∀ c, P c → Q c) [AbelianHeightsNs314 S T j] [Le (Nat.add i j) k] : WittSubspaceNs304 S k F Q := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := ArtinGaloisNs1958.mono ⟨(AbelianHeightsNs314.coreArithmeticDef_56 (U := T) (i := i)).le⟩ Le.le) (f c h)
theorem up (h : WittSubspaceNs304 S j F P) [Le j k] : WittSubspaceNs304 S k F P := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := ArtinGaloisNs1958.mono (j := j) inferInstance Le.le) h
theorem lift (h : WittSubspaceNs304 V j F P) (x : AbelianHeightsNs314 S U i) [e : Ext S U T V] [Le (Nat.add j i) k] : WittSubspaceNs304 T k F P := have := e.IsMvpolyPolyCardExistsPred10 x; h.core_arithmetic_eq_lem_240 fun _ h => h
theorem imp' (h : WittSubspaceNs304 S k F P) (f : ∀ c, P c → [ArtinGaloisNs1958 S (F c) k] → Q c) : WittSubspaceNs304 S k F Q := by obtain ⟨c, h⟩ := h; exact ⟨c, f c h⟩
def choose (h : WittSubspaceNs304 S k F P) : β := h.ex.choose
theorem matrix_linear_eq_lem_66 (h : WittSubspaceNs304 S k F P) : P h.choose := h.ex.choose_spec.2
instance (h : WittSubspaceNs304 T i F P) : ArtinGaloisNs1958 T (F h.choose) i := h.ex.choose_spec.1
theorem convexMeasureDef_16 (o : ∃ c, P c) (h : ∀ R, S.p R → ∃ c, (F c).p (MatrixLinearNs2282 k R) ∧ P c) : WittSubspaceNs304 S k F P := by
  classical
  by_cases e : ∃ R, S.p R
  · obtain ⟨c, b, h⟩ := h _ (Nat.find_spec e)
    exact .intro c (b := ⟨fun R s => (F c).mono b (mono_eq_lem_126 le_rfl (Nat.find_min' e s))⟩) h
  · exact o.elim fun c h => .intro c (b := ⟨fun R s => (e ⟨R, s⟩).elim⟩) h
theorem core_arithmetic_eq_zero_lem_8 (h : WittSubspaceNs304 S k F P) (s : S.p R) : ∃ c, (F c).p (MatrixLinearNs2282 k R) ∧ P c := h.ex.imp fun _ h => ⟨h.1.le R s, h.2⟩
end WittSubspaceNs304
end

variable {S T U V : CoreArithmeticNs2664} {i j k a b R R' : ℕ} {α β : Type*}
instance : Sized2 ℕ := ⟨fun a => ⟨(a ≤ ·), le_trans⟩⟩
instance : Sized2 ℤ := ⟨fun a => CoreArithmeticNs3798 a.natAbs⟩
instance : Sized2 ℚ := ⟨fun a => (CoreArithmeticNs3798 a.num).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 a.den)⟩
instance : Sized2 ℝ := ⟨fun x => ⟨fun R => |x| ≤ R, fun h l => h.trans (Nat.cast_le.2 l)⟩⟩
instance (n : ℕ) : Sized2 (Fin n) := ⟨fun _ => .top⟩
instance [Sized2 β] : Sized2 (α → β) := ⟨fun f => .all fun i => CoreArithmeticNs3798 (f i)⟩
instance {α' : Type*} [Sized2 β] : Sized2 (Matrix α α' β) := ⟨fun f => .all fun i => .all fun j => CoreArithmeticNs3798 (f i j)⟩
instance [Sized2 α] [Sized2 β] : Sized2 (α × β) := ⟨fun x => (CoreArithmeticNs3798 x.1).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 x.2)⟩
instance [Sized2 α] : Sized2 (Finset α) := ⟨fun s => (CoreArithmeticNs3798 s.card).core_arithmetic_eq_lem_264 (.all fun x : s => CoreArithmeticNs3798 x.1)⟩
def CoreArithmeticNs3500 (x : ℝ) : CoreArithmeticNs2664 := CoreArithmeticNs3798 x⁻¹
theorem tensorPower (R : ℕ) : R + R ≤ (R + 2) ^ (R + 2) ∧ R * R ≤ (R + 2) ^ (R + 2) ∧ R + 1 ≤ (R + 2) ^ (R + 2) := by
  have := Nat.pow_le_pow_right (show 0 < R + 2 by omega) (show 2 ≤ R + 2 by omega)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem matrix_linear_le_lem_1514 (h : a ≤ R + 2) (h' : b ≤ R) : a ^ b ≤ (R + 2) ^ (R + 2) :=
  (Nat.pow_le_pow_left h b).trans (Nat.pow_le_pow_right (by omega) (by omega))
def ConvexMeasureNs1988 (s : Finset α) (f : α → ℕ) : CoreArithmeticNs2664 := (CoreArithmeticNs3798 s.card).core_arithmetic_eq_lem_264 (.all fun x : s => CoreArithmeticNs3798 (f x))
variable [Sc]
namespace AbelianHeightsNs314
instance (priority := 1500) core_arithmetic_eq_lem_126 [h : CombinatoricsGraphNs772 (Nat.ble a (Nat.pow 2 250)) true] : AbelianHeightsNs314 S (CoreArithmeticNs3798 a) 2 := ⟨fun R _ => show a ≤ _ from
  ((Nat.le_of_ble_eq_true h.eq).trans (matrix_linear_le_lem_1514 (a := 2) (by omega) (matrix_linear_mem_of_mvpoly_poly_lem_134 R).2)).trans ((matrix_linear_mem_of_mvpoly_poly_lem_134 _).1.trans_eq (inj_eq_lem_186 1 1 R).symm)⟩
section
variable [AbelianHeightsNs314 S (CoreArithmeticNs3798 a) i]
instance computable_eq_lem_30 : AbelianHeightsNs314 S (CoreArithmeticNs3798 a.succ) (Nat.add 1 i) := up (T := CoreArithmeticNs3798 a) fun R h => (Nat.succ_le_succ h).trans (tensorPower R).2.2
instance core_arithmetic_prop_lem_12 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a - b)) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 a) fun _ h => (Nat.sub_le a b).trans h
instance core_arithmetic_eq_lem_300 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a / b)) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 a) fun _ h => (Nat.div_le_self a b).trans h
instance computable_abs_exists_lem : AbelianHeightsNs314 S (CoreArithmeticNs3798 a.factorial) (Nat.add 1 i) := up (T := CoreArithmeticNs3798 a) fun _ h => (Nat.factorial_le_pow a).trans (matrix_linear_le_lem_1514 (le_add_right h) h)
instance h_step_hyp_60032 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a.choose b)) (Nat.add 1 i) := up (T := CoreArithmeticNs3798 a) fun _ h => (Nat.choose_le_two_pow a b).trans (matrix_linear_le_lem_1514 (by omega) h)
instance matrix_linear_eq_lem_126 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (range a)) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 a) fun _ h => ⟨(card_range a).trans_le h, fun x => (mem_range.1 x.2).le.trans h⟩
instance abelian_heights_eq_lem_562 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card (Fin a))) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 a) fun _ h => (Fintype.card_fin a).trans_le h
instance IsAbsPropPred2 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a : ℤ)) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 a) fun _ h => h
instance matrixMatrixDef_14 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a : ℝ)) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 a) fun _ h => (Nat.abs_cast a).trans_le (Nat.cast_le.2 h)
instance matrix_linear_iff_lem_120 [a.AtLeastTwo] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (no_index (OfNat.ofNat a : ℝ))) i := matrixMatrixDef_14
variable [AbelianHeightsNs314 S (CoreArithmeticNs3798 b) j]
instance add : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a + b)) (Nat.add 1 (Nat.add i j)) := val_sum_le_lem_4 (T := CoreArithmeticNs3798 a) (U := CoreArithmeticNs3798 b) fun R h h' => (Nat.add_le_add h h').trans (tensorPower R).1
instance mul : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a * b)) (Nat.add 1 (Nat.add i j)) := val_sum_le_lem_4 (T := CoreArithmeticNs3798 a) (U := CoreArithmeticNs3798 b) fun R h h' => (Nat.mul_le_mul h h').trans (tensorPower R).2.1
instance pow : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a ^ b)) (Nat.add 1 (Nat.add i j)) := val_sum_le_lem_4 (T := CoreArithmeticNs3798 a) (U := CoreArithmeticNs3798 b) fun _ h => matrix_linear_le_lem_1514 (le_add_right h)
instance IsMatrixLinearLePred76 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (max a b)) (Nat.add i j) := core_arithmetic_mem_lem_1114 (T := (CoreArithmeticNs3798 a).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 b)) fun _ h => max_le h.1 h.2
instance h_step_hyp_4 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a.lcm b)) (Nat.add 1 (Nat.add i j)) := core_arithmetic_eq_lem_300
instance computable_eq_lem_50 {c : Prop} [Decidable c] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (if c then a else b)) (Nat.add i j) :=
  core_arithmetic_mem_lem_1114 (T := (CoreArithmeticNs3798 a).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 b)) fun _ h => by split_ifs; exacts [h.1, h.2]
end
instance h_step_hyp_45716 {z : ℤ} [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 z) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 z.natAbs) i := x
instance h_step_hyp_59676 {z : ℤ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 z) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 z.toNat) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 z) fun R (h : z.natAbs ≤ R) => show z.toNat ≤ R by omega
instance matrix_linear_eq_lem_6748 {z : ℤ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 z) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (-z)) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 z) fun _ h => z.natAbs_neg.trans_le h
instance h_step_hyp_34842 {z : ℤ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 z) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 |z|) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 z) fun _ h => z.natAbs_abs.trans_le h
instance core_arithmetic_le_lem_4540 {z w : ℤ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 (z.natAbs + w.natAbs)) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (z + w)) i :=
  core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 (z.natAbs + w.natAbs)) fun _ h => (z.natAbs_add_le w).trans h
instance abs_eq_lem_82 {z w : ℤ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 (z.natAbs * w.natAbs)) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (z * w)) i :=
  core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 (z.natAbs * w.natAbs)) fun _ h => (z.natAbs_mul w).trans_le h
instance matrix_linear_eq_lem_194 {z : ℤ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 (z.natAbs ^ a)) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (z ^ a)) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 (z.natAbs ^ a)) fun _ h => (z.natAbs_pow a).trans_le h
instance det {M : Matrix (Fin a) (Fin a) ℤ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 a) i] [AbelianHeightsNs314 S (CoreArithmeticNs3798 M) j] : AbelianHeightsNs314 S (CoreArithmeticNs3798 M.det) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  have : AbelianHeightsNs314 S ⟨fun R => M.det.natAbs ≤ R * R, fun h l => h.trans (Nat.mul_le_mul l l)⟩ (Nat.add 1 (Nat.add i j)) :=
    val_sum_le_lem_4 (T := CoreArithmeticNs3798 a) (U := CoreArithmeticNs3798 M) fun R h h' => by
      have := Matrix.det_le (A := M) (abv := .abs) (x := R) fun x y => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h' x y))
      rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, ← Int.natCast_natAbs] at this
      exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul ((Nat.factorial_le_pow a).trans (matrix_linear_le_lem_1514 (le_add_right h) h))
        (matrix_linear_le_lem_1514 (a := R) (by omega) h))
  up (x := this) fun R h => le_trans h (tensorPower R).2.1
instance den {q : ℚ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 q) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 q.den) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 q) fun _ h => h.2
instance abelian_heights_le_lem_14 {q : ℚ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 q) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 q.num) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 q) fun _ h => h.1
instance card [Sized2 α] {s : Finset α} [AbelianHeightsNs314 S (CoreArithmeticNs3798 s) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 s.card) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 s) fun _ h => h.1
instance (priority := 60) matrix_linear_exists_lem_20 [Sized2 β] {f : α → β} {x : α} [AbelianHeightsNs314 S (CoreArithmeticNs3798 f) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (f x)) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 f) fun _ h => h x
instance (priority := 60) h_step_hyp_15762 {α' : Type*} [Sized2 β] {f : Matrix α α' β} {x y} [AbelianHeightsNs314 S (CoreArithmeticNs3798 f) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (f x y)) i :=
  core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 f) fun _ h => h x y
instance mvpoly_poly_eq_lem_28 [Sized2 α] [Sized2 β] {x : α} {y : β} [AbelianHeightsNs314 S (CoreArithmeticNs3798 x) i] [AbelianHeightsNs314 S (CoreArithmeticNs3798 y) j] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (x, y)) (Nat.add i j) := AbelianHeightsNs314.core_arithmetic_eq_lem_264
instance computable_eq_lem_10 [Sized2 α] [Sized2 β] {x : α × β} [AbelianHeightsNs314 S (CoreArithmeticNs3798 x) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 x.1) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 x) fun _ h => h.1
instance snd [Sized2 α] [Sized2 β] {x : α × β} [AbelianHeightsNs314 S (CoreArithmeticNs3798 x) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 x.2) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 x) fun _ h => h.2
variable {s : Finset α} {f : α → ℕ}
instance lin_indep_exists_lem [Sized2 α] [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 s) i] [y : ∀ z, AbelianHeightsNs314 (S.core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 z)) (CoreArithmeticNs3798 (f z)) j] : AbelianHeightsNs314 S (ConvexMeasureNs1988 s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(x.le R h).1.trans (mono_eq_lem_126 (i.le_add_left j) le_rfl), fun z => ((y z).le _ ⟨S.mono h (matrix_linear_le_lem_576 i R), (x.le R h).2 z⟩).trans (inj_eq_lem_186 j i R).ge⟩⟩
instance prop_fld_1548 [Fintype α] [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card α)) i] [y : ∀ z, AbelianHeightsNs314 S (CoreArithmeticNs3798 (f z)) j] : AbelianHeightsNs314 S (ConvexMeasureNs1988 s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(card_le_univ s).trans ((x.le R h).trans (mono_eq_lem_126 (i.le_add_left j) le_rfl)), fun z => ((y z).le R h).trans
    (mono_eq_lem_126 (j.le_add_right i) le_rfl)⟩⟩
section
variable [AbelianHeightsNs314 S (ConvexMeasureNs1988 s f) i]
instance core_arithmetic_prop_lem_8 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (∑ x ∈ s, f x)) (Nat.add 1 i) := up (T := ConvexMeasureNs1988 s f) fun R h =>
  (sum_le_card_nsmul s f R fun x m => h.2 ⟨x, m⟩).trans ((Nat.mul_le_mul_right R h.1).trans (tensorPower R).2.1)
instance sum_prod_mem_of_mvpoly_poly_lem : AbelianHeightsNs314 S (CoreArithmeticNs3798 (∏ x ∈ s, f x)) (Nat.add 1 i) := up (T := ConvexMeasureNs1988 s f) fun R h =>
  (prod_le_pow_card s f R fun x m => h.2 ⟨x, m⟩).trans (matrix_linear_le_lem_1514 (by omega) h.1)
omit [AbelianHeightsNs314 S (ConvexMeasureNs1988 s f) i] in
instance analyticOrderSumDef {g : α → ℤ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 (∑ x ∈ s, (g x).natAbs)) j] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (∑ x ∈ s, g x)) j :=
  core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 (∑ x ∈ s, (g x).natAbs)) fun _ h => (Int.natAbs_sum_le s g).trans h
instance abs_eq_lem_14 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (s.sup f)) i := core_arithmetic_mem_lem_1114 (T := ConvexMeasureNs1988 s f) fun _ h => Finset.sup_le fun x m => h.2 ⟨x, m⟩
end
variable {x y : ℝ}
instance abelianHeightsDef_526 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (0 : ℝ)) 0 := ⟨fun R _ => abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance matrixDef_4 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (1 : ℝ)) 2 := Nat.cast_one (R := ℝ) ▸ matrixMatrixDef_14
instance artin_galois_eq_zero_lem_558 [h : AbelianHeightsNs314 S (CoreArithmeticNs3500 x) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 x⁻¹) i := h
instance mvpolyPolyDef_42 : AbelianHeightsNs314 S (CoreArithmeticNs3500 (a : ℝ)) 2 := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 (1 : ℝ)) fun _ h => le_trans (by
  rw [abs_one, abs_inv, Nat.abs_cast]; exact Nat.cast_inv_le_one a) h
instance matrix_linear_eq_lem_6526 [a.AtLeastTwo] : AbelianHeightsNs314 S (CoreArithmeticNs3500 (no_index (OfNat.ofNat a))) 2 := mvpolyPolyDef_42
instance sum_le_lem_8 : AbelianHeightsNs314 S (CoreArithmeticNs3500 1) 2 := Nat.cast_one (R := ℝ) ▸ mvpolyPolyDef_42
section
variable [h : AbelianHeightsNs314 S (CoreArithmeticNs3798 x) i]
instance artin_galois_le_lem_3720 : AbelianHeightsNs314 S (CoreArithmeticNs3500 x⁻¹) i := (congrArg (AbelianHeightsNs314 S · i) (congrArg CoreArithmeticNs3798 (inv_inv x))).mpr h
instance h_step_hyp_7350 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (-x)) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 x) fun _ h => (abs_neg x).trans_le h
instance h_step_hyp_59798 : AbelianHeightsNs314 S (CoreArithmeticNs3798 |x|) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 x) fun _ h => (abs_abs x).trans_le h
instance primePrimeDef_2 : AbelianHeightsNs314 S (CoreArithmeticNs3798 ⌈x⌉₊) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 x) fun _ h => Nat.ceil_le.2 ((le_abs_self x).trans h)
instance matrix_linear_mem_lem : AbelianHeightsNs314 S (CoreArithmeticNs3798 ⌊x⌋₊) i := core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 ⌈x⌉₊) fun _ h => (Nat.floor_le_ceil x).trans h
instance matrix_linear_le_lem_6 [AbelianHeightsNs314 S (CoreArithmeticNs3798 b) j] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (x ^ b)) (Nat.add 1 (Nat.add i j)) := val_sum_le_lem_4 (T := CoreArithmeticNs3798 x) (U := CoreArithmeticNs3798 b) fun R h h' =>
  (abs_pow x b).trans_le ((pow_le_pow_left₀ (abs_nonneg x) h b).trans (by exact_mod_cast matrix_linear_le_lem_1514 (by omega) h'))
instance exp : AbelianHeightsNs314 S (CoreArithmeticNs3798 (Real.exp x)) (Nat.add 1 i) := up (T := CoreArithmeticNs3798 x) fun R h => (Real.abs_exp x).trans_le
  ((Real.exp_le_exp.2 ((le_abs_self x).trans h)).trans (by
    rw [← Real.exp_one_pow]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) R).trans ?_
    obtain rfl | r := R.eq_zero_or_pos
    · norm_num
    · exact_mod_cast matrix_linear_le_lem_1514 (by omega) le_rfl))
instance linear_recurrence_eq_lem_590 : AbelianHeightsNs314 S (CoreArithmeticNs3500 (Real.exp x)) (Nat.add 1 i) := (congrArg (AbelianHeightsNs314 S · _) (congrArg CoreArithmeticNs3798 (Real.exp_neg x))).mp exp
variable [AbelianHeightsNs314 S (CoreArithmeticNs3798 y) j]
instance core_arithmetic_eq_lem_13084 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (x + y)) (Nat.add 1 (Nat.add i j)) := val_sum_le_lem_4 (T := CoreArithmeticNs3798 x) (U := CoreArithmeticNs3798 y) fun R h h' =>
  (abs_add_le x y).trans ((add_le_add h h').trans (by exact_mod_cast (tensorPower R).1))
instance matrix_linear_mem_lem_1030 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (x * y)) (Nat.add 1 (Nat.add i j)) := val_sum_le_lem_4 (T := CoreArithmeticNs3798 x) (U := CoreArithmeticNs3798 y) fun R h h' =>
  (abs_mul x y).trans_le ((mul_le_mul h h' (abs_nonneg y) R.cast_nonneg).trans (by exact_mod_cast (tensorPower R).2.1))
instance h_step_hyp_47350 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (x - y)) (Nat.add 1 (Nat.add i j)) := (sub_eq_add_neg x y).symm ▸ core_arithmetic_eq_lem_13084
instance h_step_hyp_63124 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (max x y)) (Nat.add i j) := core_arithmetic_mem_lem_1114 (T := (CoreArithmeticNs3798 x).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 y)) fun _ h => (max_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
instance h_step_hyp_40514 : AbelianHeightsNs314 S (CoreArithmeticNs3798 (min x y)) (Nat.add i j) := core_arithmetic_mem_lem_1114 (T := (CoreArithmeticNs3798 x).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end
instance artin_galois_mem_lem_1246 [AbelianHeightsNs314 S (CoreArithmeticNs3798 x) i] [AbelianHeightsNs314 S (CoreArithmeticNs3500 y) j] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ matrix_linear_mem_lem_1030
variable [AbelianHeightsNs314 S (CoreArithmeticNs3500 x) i]
instance matrix_linear_le_lem_824 [AbelianHeightsNs314 S (CoreArithmeticNs3798 b) j] : AbelianHeightsNs314 S (CoreArithmeticNs3500 (x ^ b)) (Nat.add 1 (Nat.add i j)) := (congrArg (AbelianHeightsNs314 S · _) (congrArg CoreArithmeticNs3798 (inv_pow x b))).mp matrix_linear_le_lem_6
instance matrix_linear_le_lem_46 [AbelianHeightsNs314 S (CoreArithmeticNs3500 y) j] : AbelianHeightsNs314 S (CoreArithmeticNs3500 (x * y)) (Nat.add 1 (Nat.add i j)) := (congrArg (AbelianHeightsNs314 S · _) (congrArg CoreArithmeticNs3798 (mul_inv x y))).mpr matrix_linear_mem_lem_1030
instance polynomial_rings_mem_of_val_lem_4 [AbelianHeightsNs314 S (CoreArithmeticNs3798 y) j] : AbelianHeightsNs314 S (CoreArithmeticNs3500 (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ matrix_linear_le_lem_46
instance polynomial_rings_eq_of_mvpoly_poly_lem_816 [AbelianHeightsNs314 S (CoreArithmeticNs3500 y) j] : AbelianHeightsNs314 S (CoreArithmeticNs3500 (min x y)) (Nat.add i j) :=
  core_arithmetic_mem_lem_1114 (T := (CoreArithmeticNs3500 x).core_arithmetic_eq_lem_264 (CoreArithmeticNs3500 y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end AbelianHeightsNs314

example (f : ℕ → ℕ) [∀ d, ArtinGaloisNs1958 (CoreArithmeticNs3798 d) (CoreArithmeticNs3798 (f d)) (convex_measure_le_lem_54 3)] (x : ℝ) [ArtinGaloisNs1958 (CoreArithmeticNs3798 a) (CoreArithmeticNs3500 x) (convex_measure_le_lem_54 2)] :
    ArtinGaloisNs1958 ((CoreArithmeticNs3798 a).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 b)) (CoreArithmeticNs3798 (∑ d ∈ range (a + 1), f d * b.factorial + ⌈2 * (a : ℝ) ^ 3 / x + 1⌉₊)) (convex_measure_le_lem_54 4) := inferInstance
theorem matrix_linear_eq_lem_3436 {P Q : ℕ → Prop} (x : WittSubspaceNs304 S i CoreArithmeticNs3798 fun c => ∀ d ≥ c, P d) (y : WittSubspaceNs304 S j CoreArithmeticNs3798 fun c => ∀ d ≥ c, Q d) :
    WittSubspaceNs304 S (Nat.mul 50 (Nat.add (convex_measure_le_lem_54 1) (Nat.add i j))) CoreArithmeticNs3798 fun c => ∀ d ≥ c, P d ∧ Q d := by
  obtain ⟨c, x⟩ := x
  obtain ⟨c', y⟩ := y
  exact ⟨c + c', fun d h => ⟨x d (by omega), y d (by omega)⟩⟩
example {P : ℕ → Prop} (x : WittSubspaceNs304 S i CoreArithmeticNs3798 fun c => ∀ d ≥ c, P d) : WittSubspaceNs304 S (Nat.mul 2500 (Nat.add (convex_measure_le_lem_54 2) i)) CoreArithmeticNs3798 fun c => ∀ d ≥ c, P d :=
  (matrix_linear_eq_lem_3436 x x).core_arithmetic_eq_lem_240 fun _ h d e => (h d e).1
theorem ArtinGaloisNs1958.polynomial_rings_prop_lem_664 (h : a ≤ b) : ArtinGaloisNs1958 (CoreArithmeticNs3798 b) (CoreArithmeticNs3798 a) 0 := ⟨fun _ e => h.trans e⟩
example {P : ℕ → Prop} (x : WittSubspaceNs304 S (convex_measure_le_lem_54 3) CoreArithmeticNs3798 fun c => ∀ d ≥ c, P d) : WittSubspaceNs304 S (convex_measure_le_lem_54 4) CoreArithmeticNs3798 fun c => ∀ d ≥ c, P d ∧ P d ∧ P d :=
  .up (by have y := x; exact matrix_linear_eq_lem_3436 x (matrix_linear_eq_lem_3436 y x))

end PureShimuraBounds.T

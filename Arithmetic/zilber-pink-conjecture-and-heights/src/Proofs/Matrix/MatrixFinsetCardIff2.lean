import Proofs.General.Subgroup9
import Proofs.Finset.ExpFinsetCardEq2

set_option autoImplicit false
namespace aux_sym_4729.B
open aux_sym_3620 (aux_sym_6058 E Le)
variable {B B' j k R : ℕ} {p q : ℚ}

theorem aux_iff_lem_1300 : aux_sym_4554 B q ↔ ∃ (a : ℤ) (d : ℕ), a.natAbs ≤ B ∧ 0 < d ∧ d ≤ B ∧ q = a / d := by
  refine ⟨fun h => ⟨_, _, h.1, q.den_pos, h.2, q.num_div_den.symm⟩, ?_⟩
  rintro ⟨a, d, h1, d0, h2, rfl⟩
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  refine ⟨?_, (Nat.le_of_dvd d0 (Int.natCast_dvd_natCast.1 (Rat.den_dvd a d))).trans h2⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  · exact (Nat.le_of_dvd (Int.natAbs_pos.2 a0) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a (by exact_mod_cast d0.ne')))).trans h1
theorem aux_lem_31587 (h : aux_sym_4554 B q) (l : B ≤ B') : aux_sym_4554 B' q := ⟨h.1.trans l, h.2.trans l⟩
theorem aux_lem_20228 {a : ℤ} (h : |a| ≤ B) (l : 0 < B) : aux_sym_4554 B a := ⟨by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h, l⟩
theorem aux_le_lem_797 (h : aux_sym_4554 B q) : |q| ≤ B := by
  rw [← q.num_div_den, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)).trans (Nat.cast_le.2 h.1)
theorem aux_lem_19297 (h : aux_sym_4554 B p) (h' : aux_sym_4554 B' q) : aux_sym_4554 (B * B') (p * q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := aux_iff_lem_1300.1 h
  obtain ⟨b, e, aux_sym_8407, e0, e1, rfl⟩ := aux_iff_lem_1300.1 h'
  exact aux_iff_lem_1300.2 ⟨a * b, d * e, (Int.natAbs_mul a b).trans_le (Nat.mul_le_mul a1 aux_sym_8407), by positivity, Nat.mul_le_mul d1 e1, by
    push_cast; rw [div_mul_div_comm]⟩
theorem aux_lem_16521 (h : aux_sym_4554 B p) (h' : aux_sym_4554 B' q) : aux_sym_4554 (B * B' + B * B') (p + q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := aux_iff_lem_1300.1 h
  obtain ⟨b, e, aux_sym_8407, e0, e1, rfl⟩ := aux_iff_lem_1300.1 h'
  refine aux_iff_lem_1300.2 ⟨a * e + d * b, d * e, (Int.natAbs_add_le _ _).trans ?_, by positivity,
    (Nat.mul_le_mul d1 e1).trans (Nat.le_add_right _ _), by push_cast; field_simp⟩
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul a1 e1) (Nat.mul_le_mul d1 aux_sym_8407)
theorem aux_lem_17697 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, aux_sym_4554 B (f i)) : aux_sym_4554 ((B + B) ^ s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', add_mul]
    exact aux_lem_16521 (h a) ih
def aux_sym_3383 (j R : ℕ) (q : ℚ) : Prop := ∃ B, aux_sym_4554 B q ∧ Le j R B
def AuxNs643 {a b : Type} (j R : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, aux_sym_3383 j R (A x y)
namespace aux_sym_3383
theorem aux_decl_256 (h : aux_sym_4554 B q) (l : B ≤ R) : aux_sym_3383 j R q := ⟨B, h, .aux_decl_256 l⟩
theorem mono (h : aux_sym_3383 j R q) (l : j ≤ k := by omega) : aux_sym_3383 k R q := h.imp fun _ a => ⟨a.1, a.2.mono l⟩
theorem aux_sym_249 (b : aux_sym_6058 R) (h : aux_sym_3383 j R q) : aux_sym_4554 (aux_sym_3620.aux_sym_8248 j R) q := h.elim fun _ a => aux_lem_31587 a.1 (a.2 b)
theorem aux_sym_302 (b : aux_sym_6058 R) (h : aux_sym_3383 j (E k R) q) (l : j ≤ 99 := by omega) : aux_sym_4554 (E (k + 1) R) q :=
  h.elim fun _ a => aux_lem_31587 a.1 (aux_sym_3620.aux_sym_302 b (a.2.mono l))
theorem mul (h : aux_sym_3383 j R p) (h' : aux_sym_3383 j R q) : aux_sym_3383 (j + 1) R (p * q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, aux_lem_19297 a a', b.mul b'⟩
theorem add (h : aux_sym_3383 j R p) (h' : aux_sym_3383 j R q) : aux_sym_3383 (j + 2) R (p + q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, aux_lem_16521 a a', (b.mul b').add (b.mul b')⟩
theorem aux_sym_191 (h : aux_sym_3383 j R q) : aux_sym_3383 j R (-q) := h.imp fun _ a => ⟨⟨by simpa using a.1.1, a.1.2⟩, a.2⟩
theorem aux_sym_60 (h : aux_sym_3383 j R p) (h' : aux_sym_3383 j R q) : aux_sym_3383 (j + 2) R (p - q) := sub_eq_add_neg p q ▸ h.add h'.aux_sym_191
theorem aux_lem_591 (c : Prop) [Decidable c] (h : aux_sym_3383 j R p) : aux_sym_3383 j R (if c then p else 0) := by
  split_ifs
  exacts [h, ⟨1, ⟨by simp, by simp⟩, .aux_sym_373⟩]
theorem aux_sym_62 : aux_sym_3383 j R 1 := ⟨1, ⟨by simp, by simp⟩, .aux_sym_373⟩
theorem aux_sym_39 {ι : Type} [Fintype ι] {f : ι → ℚ} (b : aux_sym_6058 R) (c : Le j R (Fintype.card ι)) (h : ∀ i, aux_sym_3383 j R (f i)) :
    aux_sym_3383 (j + 3) R (∑ i, f i) := ⟨_, aux_lem_17697 _ fun i => (h i).aux_sym_249 b, (Le.add (fun _ => le_rfl) fun _ => le_rfl).pow (c.mono (by omega))⟩
end aux_sym_3383
namespace AuxNs643
variable {a b c : Type} {A A' : Matrix a b ℚ}
theorem mono (h : AuxNs643 j R A) (l : j ≤ k := by omega) : AuxNs643 k R A := fun x y => (h x y).mono l
theorem add (h : AuxNs643 j R A) (h' : AuxNs643 j R A') : AuxNs643 (j + 2) R (A + A') := fun x y => (h x y).add (h' x y)
theorem aux_sym_60 (h : AuxNs643 j R A) (h' : AuxNs643 j R A') : AuxNs643 (j + 2) R (A - A') := fun x y => (h x y).aux_sym_60 (h' x y)
theorem smul (h : aux_sym_3383 j R q) (h' : AuxNs643 j R A) : AuxNs643 (j + 1) R (q • A) := fun x y => h.mul (h' x y)
theorem aux_sym_62 [DecidableEq a] : AuxNs643 j R (1 : Matrix a a ℚ) := fun _ _ => aux_sym_3383.aux_lem_591 _ aux_sym_3383.aux_sym_62
theorem mul [Fintype b] {C : Matrix b c ℚ} (g : aux_sym_6058 R) (l : Fintype.card b ≤ R) (h : AuxNs643 j R A) (h' : AuxNs643 j R C) :
    AuxNs643 (j + 4) R (A * C) := fun x y => aux_sym_3383.aux_sym_39 g (.aux_decl_256 l) fun i => (h x i).mul (h' i y)
theorem aux_sym_39 {ι : Type} [Fintype ι] {f : ι → Matrix a b ℚ} (g : aux_sym_6058 R) (l : Fintype.card ι ≤ R) (h : ∀ i, AuxNs643 j R (f i)) :
    AuxNs643 (j + 3) R (∑ i, f i) := fun x y => by rw [Matrix.sum_apply]; exact aux_sym_3383.aux_sym_39 g (.aux_decl_256 l) fun i => h i x y
end AuxNs643

end aux_sym_4729.B

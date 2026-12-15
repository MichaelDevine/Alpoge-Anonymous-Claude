import Proofs.CoreArithmetic.PureShimuraBoundsAbelianHeightsNs252
import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs

set_option autoImplicit false
namespace PureShimuraBounds.B
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)
variable {B B' j k R : ℕ} {p q : ℚ}

theorem abs_iff_lem_140 : AbelianHeightsNs252 B q ↔ ∃ (a : ℤ) (d : ℕ), a.natAbs ≤ B ∧ 0 < d ∧ d ≤ B ∧ q = a / d := by
  refine ⟨fun h => ⟨_, _, h.1, q.den_pos, h.2, q.num_div_den.symm⟩, ?_⟩
  rintro ⟨a, d, h1, d0, h2, rfl⟩
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  refine ⟨?_, (Nat.le_of_dvd d0 (Int.natCast_dvd_natCast.1 (Rat.den_dvd a d))).trans h2⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  · exact (Nat.le_of_dvd (Int.natAbs_pos.2 a0) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a (by exact_mod_cast d0.ne')))).trans h1
theorem artin_galois_le_lem_3564 (h : AbelianHeightsNs252 B q) (l : B ≤ B') : AbelianHeightsNs252 B' q := ⟨h.1.trans l, h.2.trans l⟩
theorem finrank_le_of_norm_lem_4 {a : ℤ} (h : |a| ≤ B) (l : 0 < B) : AbelianHeightsNs252 B a := ⟨by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h, l⟩
theorem abs_exists_lem_40 (h : AbelianHeightsNs252 B q) : |q| ≤ B := by
  rw [← q.num_div_den, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)).trans (Nat.cast_le.2 h.1)
theorem combinatorics_graph_eq_lem_3564 (h : AbelianHeightsNs252 B p) (h' : AbelianHeightsNs252 B' q) : AbelianHeightsNs252 (B * B') (p * q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := abs_iff_lem_140.1 h
  obtain ⟨b, e, mvpoly_poly_eq_lem_1986, e0, e1, rfl⟩ := abs_iff_lem_140.1 h'
  exact abs_iff_lem_140.2 ⟨a * b, d * e, (Int.natAbs_mul a b).trans_le (Nat.mul_le_mul a1 mvpoly_poly_eq_lem_1986), by positivity, Nat.mul_le_mul d1 e1, by
    push_cast; rw [div_mul_div_comm]⟩
theorem combinatorics_graph_eq_lem_3044 (h : AbelianHeightsNs252 B p) (h' : AbelianHeightsNs252 B' q) : AbelianHeightsNs252 (B * B' + B * B') (p + q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := abs_iff_lem_140.1 h
  obtain ⟨b, e, mvpoly_poly_eq_lem_1986, e0, e1, rfl⟩ := abs_iff_lem_140.1 h'
  refine abs_iff_lem_140.2 ⟨a * e + d * b, d * e, (Int.natAbs_add_le _ _).trans ?_, by positivity,
    (Nat.mul_le_mul d1 e1).trans (Nat.le_add_right _ _), by push_cast; field_simp⟩
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul a1 e1) (Nat.mul_le_mul d1 mvpoly_poly_eq_lem_1986)
theorem artin_galois_eq_lem_5532 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, AbelianHeightsNs252 B (f i)) : AbelianHeightsNs252 ((B + B) ^ s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', add_mul]
    exact combinatorics_graph_eq_lem_3044 (h a) ih
def CombinatoricsGraphNs332 (j R : ℕ) (q : ℚ) : Prop := ∃ B, AbelianHeightsNs252 B q ∧ Le j R B
def MatrixLinearNs206 {a b : Type} (j R : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, CombinatoricsGraphNs332 j R (A x y)
namespace CombinatoricsGraphNs332
theorem coreArithmeticDef_56 (h : AbelianHeightsNs252 B q) (l : B ≤ R) : CombinatoricsGraphNs332 j R q := ⟨B, h, .coreArithmeticDef_56 l⟩
theorem mono (h : CombinatoricsGraphNs332 j R q) (l : j ≤ k := by omega) : CombinatoricsGraphNs332 k R q := h.imp fun _ a => ⟨a.1, a.2.mono l⟩
theorem core_arithmetic_eq_zero_lem_8 (b : ContainsSpecialLinear R) (h : CombinatoricsGraphNs332 j R q) : AbelianHeightsNs252 (CoreArithmeticNs1418.absDef_436 j R) q := h.elim fun _ a => artin_galois_le_lem_3564 a.1 (a.2 b)
theorem matrix_linear_eq_lem_192 (b : ContainsSpecialLinear R) (h : CombinatoricsGraphNs332 j (E k R) q) (l : j ≤ 99 := by omega) : AbelianHeightsNs252 (E (k + 1) R) q :=
  h.elim fun _ a => artin_galois_le_lem_3564 a.1 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 b (a.2.mono l))
theorem mul (h : CombinatoricsGraphNs332 j R p) (h' : CombinatoricsGraphNs332 j R q) : CombinatoricsGraphNs332 (j + 1) R (p * q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, combinatorics_graph_eq_lem_3564 a a', b.mul b'⟩
theorem add (h : CombinatoricsGraphNs332 j R p) (h' : CombinatoricsGraphNs332 j R q) : CombinatoricsGraphNs332 (j + 2) R (p + q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, combinatorics_graph_eq_lem_3044 a a', (b.mul b').add (b.mul b')⟩
theorem mvpoly_poly_eq_lem_14 (h : CombinatoricsGraphNs332 j R q) : CombinatoricsGraphNs332 j R (-q) := h.imp fun _ a => ⟨⟨by simpa using a.1.1, a.1.2⟩, a.2⟩
theorem core_arithmetic_prop_lem_12 (h : CombinatoricsGraphNs332 j R p) (h' : CombinatoricsGraphNs332 j R q) : CombinatoricsGraphNs332 (j + 2) R (p - q) := sub_eq_add_neg p q ▸ h.add h'.mvpoly_poly_eq_lem_14
theorem computable_eq_lem_50 (c : Prop) [Decidable c] (h : CombinatoricsGraphNs332 j R p) : CombinatoricsGraphNs332 j R (if c then p else 0) := by
  split_ifs
  exacts [h, ⟨1, ⟨by simp, by simp⟩, .abelian_heights_le_lem_14⟩]
theorem mvpoly_poly_eq_lem : CombinatoricsGraphNs332 j R 1 := ⟨1, ⟨by simp, by simp⟩, .abelian_heights_le_lem_14⟩
theorem core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] {f : ι → ℚ} (b : ContainsSpecialLinear R) (c : Le j R (Fintype.card ι)) (h : ∀ i, CombinatoricsGraphNs332 j R (f i)) :
    CombinatoricsGraphNs332 (j + 3) R (∑ i, f i) := ⟨_, artin_galois_eq_lem_5532 _ fun i => (h i).core_arithmetic_eq_zero_lem_8 b, (Le.add (fun _ => le_rfl) fun _ => le_rfl).pow (c.mono (by omega))⟩
end CombinatoricsGraphNs332
namespace MatrixLinearNs206
variable {a b c : Type} {A A' : Matrix a b ℚ}
theorem mono (h : MatrixLinearNs206 j R A) (l : j ≤ k := by omega) : MatrixLinearNs206 k R A := fun x y => (h x y).mono l
theorem add (h : MatrixLinearNs206 j R A) (h' : MatrixLinearNs206 j R A') : MatrixLinearNs206 (j + 2) R (A + A') := fun x y => (h x y).add (h' x y)
theorem core_arithmetic_prop_lem_12 (h : MatrixLinearNs206 j R A) (h' : MatrixLinearNs206 j R A') : MatrixLinearNs206 (j + 2) R (A - A') := fun x y => (h x y).core_arithmetic_prop_lem_12 (h' x y)
theorem smul (h : CombinatoricsGraphNs332 j R q) (h' : MatrixLinearNs206 j R A) : MatrixLinearNs206 (j + 1) R (q • A) := fun x y => h.mul (h' x y)
theorem mvpoly_poly_eq_lem [DecidableEq a] : MatrixLinearNs206 j R (1 : Matrix a a ℚ) := fun _ _ => CombinatoricsGraphNs332.computable_eq_lem_50 _ CombinatoricsGraphNs332.mvpoly_poly_eq_lem
theorem mul [Fintype b] {C : Matrix b c ℚ} (g : ContainsSpecialLinear R) (l : Fintype.card b ≤ R) (h : MatrixLinearNs206 j R A) (h' : MatrixLinearNs206 j R C) :
    MatrixLinearNs206 (j + 4) R (A * C) := fun x y => CombinatoricsGraphNs332.core_arithmetic_prop_lem_8 g (.coreArithmeticDef_56 l) fun i => (h x i).mul (h' i y)
theorem core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] {f : ι → Matrix a b ℚ} (g : ContainsSpecialLinear R) (l : Fintype.card ι ≤ R) (h : ∀ i, MatrixLinearNs206 j R (f i)) :
    MatrixLinearNs206 (j + 3) R (∑ i, f i) := fun x y => by rw [Matrix.sum_apply]; exact CombinatoricsGraphNs332.core_arithmetic_prop_lem_8 g (.coreArithmeticDef_56 l) fun i => h i x y
end MatrixLinearNs206

end PureShimuraBounds.B

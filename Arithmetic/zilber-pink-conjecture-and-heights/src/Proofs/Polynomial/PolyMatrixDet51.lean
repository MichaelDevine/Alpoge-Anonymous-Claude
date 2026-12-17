module
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq62
public import Proofs.Polynomial.PolyMatrixDet53

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs1156
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev AuxNs36 : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev AuxStruct13 : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def zmodDef_38 : AuxStruct13 p → OnePoint (ZMod p) → AuxNs36 p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem aux_injective_lem_378 (x : AuxStruct13 p) : Function.Injective (zmodDef_38 x) := by
  intro t t' h
  rcases x with j | ⟨a, b⟩ <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [zmodDef_38]

private theorem zmod_sum_eq_lem_6 {β : Type} [AddCommMonoid β] (g : OnePoint (ZMod p) → β) :
    ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a := Fintype.sum_option g

theorem sum_eq_lem_678 (f : AuxNs36 p → ℝ) : ∑ x, ∑ t, f (zmodDef_38 x t) = (p + 1) * ∑ l, f l := by
  have shift : ∀ s b : ZMod p, ∑ a : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := fun s b =>
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have off : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      p * ∑ s : ZMod p, ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    simp only [shift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, zmod_sum_eq_lem_6, zmodDef_38,
    OnePoint.elim_infty, OnePoint.elim_some]
  simp only [Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def matrixDef_51 (l : AuxNs36 p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => zmodDef_184 p x.1 x.2

theorem det_ne_zero_lem_33 (l : AuxNs36 p) : (matrixDef_51 K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [matrixDef_51]
  · induction j using OnePoint.rec <;> simp [matrixDef_51, zmodDef_184, Matrix.det_fin_three]

variable (K) in
def aux_sym_288 : AuxStruct13 p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem det_lem_44 (x : AuxStruct13 p) : (aux_sym_288 K x).det ≠ 0 := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec; skip] <;> simp [aux_sym_288, Matrix.det_fin_three]

theorem matrix_exists_of_zmod_lem (x : AuxStruct13 p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (matrixDef_51 K (zmodDef_38 x t) 0) (aux_sym_288 K x) =
    ![c * aux_sym_439 (aux_sym_138 p t) 0 0, c * aux_sym_439 (aux_sym_138 p t) 0 1, 0] := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec <;> induction t using OnePoint.rec;
      induction t using OnePoint.rec] <;>
    first
    | (refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [zmodDef_38, matrixDef_51, zmodDef_184, aux_sym_288, aux_sym_439, aux_sym_138, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three]; done)
    | (refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [zmodDef_38, matrixDef_51, zmodDef_184, aux_sym_288, aux_sym_439, aux_sym_138, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three])

theorem matrix_eq_zero_lem_19 {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, hij⟩ := h
  set D := H i 2 * H' j 2 - H j 2 * H' i 2
  have hD : D ≠ 0 := sub_ne_zero.2 hij
  have ev : ∀ G : Matrix (Fin 3) (Fin 3) K,
      Matrix.vecMul (fun k => ((if k = i then H' j 2 else 0) - (if k = j then H' i 2 else 0)) / D) G 2 =
        (G i 2 * H' j 2 - G j 2 * H' i 2) / D := fun G => by
    simp only [Matrix.vecMul, dotProduct, div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨_, (ev H).trans (div_self hD), (ev H').trans ?_⟩
  rw [mul_comm (H' i 2), sub_self, zero_div]

theorem matrix_eq_zero_lem_7 (x y : AuxStruct13 p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (aux_sym_288 K x) 2 = 1 ∧ Matrix.vecMul l (aux_sym_288 K y) 2 = 0 := by
  apply matrix_eq_zero_lem_19
  have inj := (algebraMap (ZMod p) K).injective
  rcases x with j | ⟨a, b⟩ <;> rcases y with j' | ⟨a', b'⟩
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec
    · exact absurd rfl h
    iterate 2 exact ⟨1, 2, by simp [aux_sym_288]⟩
    rename_i s' s
    have hs : s ≠ s' := fun e => h (by rw [e])
    exact ⟨1, 2, by simp [aux_sym_288, inj.eq_iff, hs.symm]⟩
  · induction j using OnePoint.rec
    exacts [⟨0, 1, by simp [aux_sym_288]⟩, ⟨0, 2, by simp [aux_sym_288]⟩]
  · induction j' using OnePoint.rec
    exacts [⟨0, 1, by simp [aux_sym_288]⟩, ⟨0, 2, by simp [aux_sym_288]⟩]
  · by_cases ha : a = a'
    · subst ha
      have hb : b ≠ b' := fun e => h (by rw [e])
      exact ⟨0, 2, by simp [aux_sym_288, inj.eq_iff, hb.symm]⟩
    · exact ⟨0, 1, by simp [aux_sym_288, inj.eq_iff, Ne.symm ha]⟩

theorem aux_decl_171 [Infinite K] {z : AuxNs36 p → M.F} {R : ℕ} (hz : ∀ l, AuxNs2652 (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.aux_sym_127 - (n + 1) * ∑ l, aux_decl_680 (z l) R - p * ∑ l, aux_decl_620 (z l) R +
      ∑ x, aux_decl_620 (aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p fun t => z (zmodDef_38 x t)) R OnePoint.infty) ((p + 1) * R) ≤
    aux_sym_6360 (⨅ l, matrixDef_254 (matrixDef_51 K l) (z l) R n : M.Sub (aux_sym_87 n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (AuxStruct13 p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn2
  obtain ⟨S, hS⟩ := matrix_eq_of_card_lem_2 (H := aux_sym_288 K) (fun x => det_lem_44 x) (fun x y h => matrix_eq_zero_lem_7 x y h) q hn
  have loc := i_inf_sum_le_of_matrix_lem (M := M) (fun l => matrixDef_254 (matrixDef_51 K l) (z l) R n) zmodDef_38 aux_injective_lem_378
    (fun x => matrixDef_8 (aux_sym_288 K x) q n) S hS (fun x t => matrixDef_119 (aux_sym_439 (aux_sym_138 p t)) (z (zmodDef_38 x t)) R q)
    fun x t => by
      obtain ⟨c, hc⟩ := matrix_exists_of_zmod_lem (K := K) x t
      exact le_of_matrix_det_lem_45 (by rw [det_eq_lem_43]; exact one_ne_zero) hc _ R q n
  rw [Finset.sum_congr rfl fun x _ => i_inf_sum_of_zmod_lem (fun t => hz (zmodDef_38 x t)) le_rfl,
    Finset.sum_sub_distrib, sum_eq_lem_678 fun l => aux_decl_620 (z l) R] at loc
  have col : ∀ l, auxDef_3518 (matrixDef_254 (matrixDef_51 K l) (z l) R n) = (n + 1) * aux_decl_680 (z l) R - aux_decl_620 (z l) R :=
    fun l => eq_of_matrix_det_lem_70 (det_ne_zero_lem_33 l) (hz l) (by omega)
  simp only [col, Finset.sum_sub_distrib, ← Finset.mul_sum] at loc
  unfold auxDef_3518 at loc
  rw [aux_eq_lem_930, card_eq_lem_79] at loc
  linarith

end AuxNs1156
end aux_sym_4249.aux_sym_1256

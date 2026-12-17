import Mathlib.RingTheory.PowerBasis
import Proofs.Matrix.MatrixDetTrace18

namespace AuxNs4304.AuxNs2639

open Polynomial

variable {s : ℕ} {f : Fin (s + 1) → ℤ}

private def aux_sym_7892 : aux_sym_5890 f →ₗ[ℚ] Fin (s + 1) → ℚ where
  toFun x i := x.1 i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem sum_eq_lem_304 (x y : aux_sym_5890 f) (i : Fin (s + 1)) :
    aux_sym_7892 (x * y) i = ∑ k, x.1 i k * aux_sym_7892 y k :=
  Matrix.mul_apply (M := x.1) (N := y.1)

private theorem matrix_lt_lem_6 : ∀ (n : ℕ) (h : n < s + 1), aux_sym_7892 (aux_sym_196 f ^ n) = Pi.single ⟨n, h⟩ 1
  | 0, _ => funext fun i => by
    rw [pow_zero, Pi.single_apply]
    exact Matrix.one_apply
  | n + 1, h => funext fun i => by
    have ne : (⟨n, by omega⟩ : Fin (s + 1)) ≠ Fin.last s := Fin.ne_of_val_ne (by simp; omega)
    rw [pow_succ', sum_eq_lem_304, matrix_lt_lem_6 n (by omega)]
    simp [Pi.single_apply, aux_sym_196, matrixDef_129, ne, Fin.ext_iff (a := i)]

private theorem aux_eq_lem_13101 (x : aux_sym_5890 f) (i j : Fin (s + 1)) :
    aux_sym_7892 (x * aux_sym_196 f ^ j.1) i = x.1 i j := by
  rw [sum_eq_lem_304, matrix_lt_lem_6 _ j.2]
  simp [Pi.single_apply]

private theorem aux_injective_lem_16 : Function.Injective (aux_sym_7892 (f := f)) := fun x y h =>
  Subtype.ext (Matrix.ext fun i j => by
    rw [← aux_eq_lem_13101, ← aux_eq_lem_13101, mul_comm x, mul_comm y, sum_eq_lem_304, sum_eq_lem_304, h])

private theorem sum_eq_lem_262 (v : Fin (s + 1) → ℚ) : aux_sym_7892 (∑ i, v i • aux_sym_196 f ^ i.1) = v := by
  rw [map_sum]
  simp only [map_smul, matrix_lt_lem_6 _ (Fin.isLt _), ← Pi.single_smul, smul_eq_mul, mul_one, Fin.eta]
  exact Finset.univ_sum_single v

private noncomputable def aux_decl_210 : Module.Basis (Fin (s + 1)) ℚ (aux_sym_5890 f) :=
  .ofEquivFun (.ofBijective aux_sym_7892 ⟨aux_injective_lem_16, fun v => ⟨_, sum_eq_lem_262 v⟩⟩)

private theorem aux_eq_lem_94 (x : aux_sym_5890 f) (i : Fin (s + 1)) : aux_decl_210.repr x i = aux_sym_7892 x i := rfl

private theorem aux_eq_lem_239 (i : Fin (s + 1)) : aux_decl_210 i = aux_sym_196 f ^ i.1 :=
  aux_injective_lem_16 (funext fun j => by
    rw [← aux_eq_lem_94, Module.Basis.repr_self, matrix_lt_lem_6 _ i.2, Finsupp.single_eq_pi_single])

private theorem aux_eq_lem_2227 (i : Fin (s + 1)) : aux_sym_7892 (aux_sym_196 f ^ (s + 1)) i = f i := by
  rw [pow_succ']
  exact (aux_eq_lem_13101 (aux_sym_196 f) i (Fin.last s)).trans (ite_eq_left rfl)

theorem aux_lem_3189 : aux_sym_196 f ^ (s + 1) = ∑ i, f i • aux_sym_196 f ^ i.1 := by
  refine (aux_injective_lem_16 ((funext aux_eq_lem_2227).trans (sum_eq_lem_262 fun i => (f i : ℚ)).symm)).trans
    ?_
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, zsmul_eq_mul, map_intCast]

theorem sum_lem_32 (v : Fin (s + 1) → ℚ) (j : Fin (s + 1)) :
    (∑ i, v i • aux_sym_196 f ^ i.1 : aux_sym_5890 f).1 j 0 = v j :=
  congrFun (sum_eq_lem_262 v) j

theorem aux_eq_lem_4250 (x : aux_sym_5890 f) : aux_sym_114 (aux_sym_196 f) x = x :=
  aux_injective_lem_16 (sum_eq_lem_262 _)

theorem alg_hom_eq_lem_17 {A : Type} [CommRing A] [Algebra ℚ A] {r : A} (h : r ^ (s + 1) = ∑ i,
    f i • r ^ i.1) :
    ∃ ψ : aux_sym_5890 f →ₐ[ℚ] A, ψ (aux_sym_196 f) = r ∧ ∀ x, ψ x = ∑ i, x.1 i 0 • r ^ i.1 := by
  let powers : PowerBasis ℚ (aux_sym_5890 f) := ⟨aux_sym_196 f, s + 1, aux_decl_210, aux_eq_lem_239⟩
  have zero : aeval r (minpoly ℚ powers.gen) = 0 := by
    rw [← PowerBasis.minpolyGen_eq, PowerBasis.minpolyGen]
    simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← Algebra.smul_def]
    refine sub_eq_zero.2 (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← Int.cast_smul_eq_zsmul ℚ, ← aux_eq_lem_2227]
    rfl
  have gen : powers.lift r zero (aux_sym_196 f) = r := powers.lift_gen r zero
  refine ⟨powers.lift r zero, gen, fun x => ?_⟩
  conv_lhs => rw [← aux_eq_lem_4250 x, aux_sym_114]
  simp only [map_sum, map_smul, map_pow, gen]

theorem aux_lem_44 : ∃ b : Module.Basis (Fin (s + 1)) ℚ (aux_sym_5890 f), (∀ i, b i = aux_sym_196 f ^ i.1) ∧
    ∀ x, Algebra.leftMulMatrix b x = x.1 :=
  ⟨aux_decl_210, aux_eq_lem_239, fun x => Matrix.ext fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul, aux_eq_lem_94, aux_eq_lem_239, aux_eq_lem_13101]⟩

end AuxNs4304.AuxNs2639

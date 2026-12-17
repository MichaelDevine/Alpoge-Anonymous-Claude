module

public import Proofs.Measure.MeasureMatrixFilterLe2
public import Proofs.Polynomial.PolyMatrixDet16
public import Proofs.Prime.PrimeCoprimeLogEq
import Proofs.Matrix.MatrixLogFinsetIff
import Proofs.Matrix.MatrixSubmoduleEnnrealEq2
import Proofs.Matrix.MatrixEnnrealSumEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} (d : AuxNs273 A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
  [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem matrix_eq_lem_108 (t : J → Matrix κ ι ℤ) :
    aux_sym_9362 ℚ (blockDiagonal t) = blockDiagonal fun j => aux_sym_9362 ℚ (t j) := blockDiagonal_map t _ Int.cast_zero

theorem matrix_sum_eq_lem_23 {S : J → A.M.Sub ι} (hS : ∀ j, A.AuxNs457 (S j)) (t : J → Matrix κ ι ℤ) :
    d.aux_sym_10069 (AuxStruct26.Sub.aux_decl_151 S) (blockDiagonal t) = ∑ j, d.aux_sym_10069 (S j) (t j) := by
  have h_step_5657 : aux_sym_4418 (blockDiagonal t) (AuxStruct26.Sub.aux_decl_151 S) = AuxStruct26.Sub.aux_decl_151 fun j => aux_sym_4418 (t j) (S j) := by
    rw [aux_sym_4418, matrix_eq_lem_108, matrix_eq_lem_25]
  have aux_sym_5181 : aux_decl_255 (blockDiagonal t) (AuxStruct26.Sub.aux_decl_151 S) = AuxStruct26.Sub.aux_decl_151 fun j => aux_decl_255 (t j) (S j) := by
    rw [aux_decl_255, matrix_eq_lem_108, ← aux_eq_lem_14133, matrix_eq_lem_333, ← aux_eq_lem_2226]
  have aux_sym_9836 : ∀ ℓ, A.aux_sym_9836 ℓ (blockDiagonal t) (AuxStruct26.Sub.aux_decl_151 S) = ∑ j, A.aux_sym_9836 ℓ (t j) (S j) := fun ℓ => by
    rw [aux_sym_279.aux_sym_9836, show AuxStruct26.Sub.map _ _ = _ from h_step_5657, aux_eq_lem_6194, aux_eq_lem_6194, matrix_eq_lem_25, AuxStruct318.sum_eq_lem_805]
    exact ENNReal.toReal_sum fun j _ => aux_ne_lem_227 ℓ (d.summable _ _ (hS j))
  have tau : A.aux_sym_358 (blockDiagonal t) (AuxStruct26.Sub.aux_decl_151 S) = ∑ j, A.aux_sym_358 (t j) (S j) := by
    simp only [aux_sym_279.aux_sym_358, aux_sym_9836, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun j _ => log_of_matrix_lem (d.summable _ _ (hS j))
  rw [AuxNs273.aux_sym_10069, h_step_5657, aux_sym_5181, tau, d.sum_eq_lem_175 hS, d.sum_eq_lem_175 fun j => of_matrix_lem_368 _ (hS j),
    d.sum_eq_lem_175 fun j => of_matrix_lem_316 _ (hS j)]
  simp only [AuxNs273.aux_sym_10069, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem matrix_sum_eq_lem_9 {S : J → A.M.Sub ι} (hS : ∀ j, A.AuxNs457 (S j)) (t : J → Matrix κ ι ℚ) :
    d.matrixLogDef_4 (AuxStruct26.Sub.aux_decl_151 S) (blockDiagonal t) = ∑ j, d.matrixLogDef_4 (S j) (t j) := by
  let N : ℤ := matrixProdDef_7 (blockDiagonal t)
  have hN₀ : N ≠ 0 := Int.natCast_ne_zero.2 (lt_of_matrix_lem_8 _).ne'
  let t' : J → Matrix κ ι ℤ := fun j => of fun k i => aux_sym_4669 (blockDiagonal t) (k, j) (i, j)
  have cast : ∀ j, aux_sym_9362 ℚ (t' j) = (N : ℚ) • t j := fun j => by
    ext k i
    simpa [N, t'] using congrFun (congrFun (eq_of_matrix_lem_804 (blockDiagonal t)) (k, j)) (i, j)
  rw [d.log_eq_of_matrix_lem_3 (aux_lem_31152 hS) hN₀ (t' := blockDiagonal t')
    (by rw [matrix_eq_lem_108, ← blockDiagonal_smul]; exact congrArg _ (funext cast)), matrix_sum_eq_lem_23 d hS,
    matrix_eq_lem_25, aux_sym_3844.sum_eq_lem_443, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (d.log_eq_of_matrix_lem_3 (hS j) hN₀ (cast j)).symm

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem log_card_le_lem_6 (h₀ : A.AuxNs457 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit} (hU : A.AuxNs457 U)
    {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : matrixDef_16 t (q / c : ℚ)) :
    d.matrixLogDef_4 (aux_decl_764 S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - aux_sym_3844.aux_sym_6360 U) * Real.log c + aux_sym_3844.aux_sym_6360 U * Real.log q +
      d.matrixLogDef_4 S₀ t - d.aux_decl_785 S₀ t U + 3 * aux_sym_9945 (2 * Fintype.card ι + 1) := by
  have e : fromCols (c • t) (q • (1 : Matrix Unit Unit ℚ)) = c • fromCols t ((q / c) • 1) := by
    ext k (i | i) <;> simp [mul_div_cancel₀ _ hc.ne']
  have top : (aux_decl_764 S₀ U).map (fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ))) = ⊤ := by
    rw [matrix_eq_lem_72, ht, top_sup_eq]
  have h := (abs_le.1 (d.log_card_le_lem_99 h₀ ht hU (div_pos hq hc) hn)).2
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.2 hq).ne' hc'.ne'] at h
  rw [e, d.log_eq_of_matrix_lem_2 (aux_lem_33532 h₀ hU) _ hc.ne', top, show aux_sym_3844.aux_sym_6360 (⊤ : A.M.Sub Unit) = 1 from A.mass,
    abs_of_pos hc']
  linarith

theorem card_sum_le_of_matrix_lem {Γ : A.M.Sub ι'} (hΓ : A.AuxNs457 Γ) (h₀ : A.AuxNs457 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    {U : J → A.M.Sub Unit} (hU : ∀ j, A.AuxNs457 (U j)) {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ}
    (hc : ∀ j, c j ≠ 0) (hg : ∀ j, matrixDef_16 (g j) 1) (aux_sym_5060 : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((aux_decl_764 Γ (aux_sym_10033.aux_sym_3244 U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.matrixLogDef_4 (aux_decl_764 Γ (aux_sym_10033.aux_sym_3244 U)) (fromCols r (q • 1)) ≤ ∑ j, d.matrixLogDef_4 (aux_decl_764 S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * aux_sym_9945 ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  have hS := aux_lem_33532 hΓ (aux_lem_25029 hU)
  let B : J → Matrix (ι ⊕ Unit) (ι' ⊕ J) ℚ := fun j => fromBlocks (g j) 0 0 (matrixDef_26 ℚ fun _ => j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := of fun p => B p.2 p.1
  let T : J → Matrix Unit (ι ⊕ Unit) ℚ := fun j => fromCols (c j • t) (q • 1)
  have aux_sym_6674 : blockDiagonal T * G = matrixDef_26 ℚ (Prod.snd : Unit × J → J) * fromCols r (q • 1) := by
    ext ⟨k, j⟩ i
    have : (blockDiagonal T * G) (k, j) i = (T j * B j) k i := by
      simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, G]
    rw [this, eq_of_matrix_lem_103, fromCols_mul_fromBlocks]
    cases i <;> simp [hr, matrixDef_26, one_apply, eq_comm]
  have norm : matrixDef_16 G 1 := fun p => AuxNs3892.of_matrix_lem_383 (hg p.2) AuxNs3892.matrix_lem_92 AuxNs3892.matrix_lem_92
    (fun k i => by rw [matrixDef_26]; split_ifs <;> simp) p.1
  have le : (aux_decl_764 Γ (aux_sym_10033.aux_sym_3244 U)).map G ≤ AuxStruct26.Sub.aux_decl_151 fun j => aux_decl_764 S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine aux_sym_46.2 fun j => ?_
    change aux_sym_47 A.M.W (B j) x ∈ _
    rw [aux_sym_5362, aux_sym_2933, aux_sym_2933, add_zero, zero_add, aux_eq_lem_2384]
    exact ⟨aux_sym_5060 j ⟨_, hx.1, rfl⟩, AuxNs3892.aux_iff_lem_857.1 hx.2 j⟩
  have top' : (AuxStruct26.Sub.aux_decl_151 fun j => aux_decl_764 S₀ (U j)).map (blockDiagonal T) = ⊤ := by
    rw [matrix_eq_lem_25, ← aux_eq_lem_347]
    congr 1
    funext j
    rw [matrix_eq_lem_72, eq_of_matrix_lem_555 (hc j).isUnit, ht, top_sup_eq]
  have snd : Function.Injective (Prod.snd : Unit × J → J) := Prod.snd_injective
  have mon := d.aux_sym_176 (aux_lem_31152 fun j => aux_lem_33532 h₀ (hU j)) hS (t := blockDiagonal T) (t' := blockDiagonal T * G)
    one_pos norm le (by rw [sub_self, matrix_eq_lem]; exact le_top)
    (by rw [top', aux_sym_6674, ← AuxStruct26.Sub.aux_eq_lem_195, top, AuxStruct26.Sub.eq_of_matrix_lem_8 (matrix_eq_lem_219 snd)])
  have perm := d.eq_of_matrix_lem_158 (Equiv.refl _) (Equiv.uniqueProd J Unit).symm hS (fromCols r (q • 1))
  rw [aux_sym_10005.aux_eq_lem_1975] at perm
  rw [matrix_sum_eq_lem_9 d fun j => aux_lem_33532 h₀ (hU j), aux_sym_6674, eq_of_matrix_lem_103, Real.log_one, mul_zero, add_zero, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at mon
  exact perm.ge.trans mon

omit [DecidableEq J] in
theorem aux_lem_4866 (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, matrixDef_16 t (q / c j : ℚ) := by
  obtain ⟨q, hq⟩ := Finite.exists_le fun p : J × ι => |t () p.2| * c p.1
  refine ⟨max q 1, lt_max_of_lt_right one_pos, fun j k i => ?_⟩
  rw [← Rat.cast_abs, Rat.cast_le, le_div_iff₀ (hc j)]
  exact le_max_of_le_left (hq (j, i))

end AuxNs2728
end aux_sym_4249

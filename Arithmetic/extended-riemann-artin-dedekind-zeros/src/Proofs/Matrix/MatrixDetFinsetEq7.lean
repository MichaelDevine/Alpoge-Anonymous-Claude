module
public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Matrix.MatrixSubmoduleRingHom6
import Proofs.General.AuxModule21
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace AuxNs4796
open aux_sym_279 aux_sym_10033 AuxStruct26.Sub

theorem matrix_eq_lem_64 {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * auxDef_4167 α β e = 1 := by
  obtain ⟨x, y, hxy⟩ := h.pow (m := e) (n := e)
  set m := auxDef_4167 α β e
  set U : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.succ id
  set L : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.castSucc id
  have hU : U.det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U, m, auxDef_4167]
    · intro i j hij
      simp only [U, m, auxDef_4167, Matrix.submatrix_apply, id, Fin.val_succ]
      have : (j : ℕ) < i := hij
      split_ifs <;> omega
  have hL : L.det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L, m, auxDef_4167]
    · intro i j hij
      simp only [L, m, auxDef_4167, Matrix.submatrix_apply, id, Fin.val_castSucc]
      have : (i : ℕ) < j := hij
      split_ifs <;> omega
  let aux_sym_6045 : Matrix (Fin e) (Fin (e + 1)) ℤ := matrixDef_26 ℤ Fin.succ
  let aux_sym_5374 : Matrix (Fin e) (Fin (e + 1)) ℤ := matrixDef_26 ℤ Fin.castSucc
  have h_step_36880 : aux_sym_6045 * m = U := eq_of_matrix_lem_103 _ _
  have hPL : aux_sym_5374 * m = L := eq_of_matrix_lem_103 _ _
  refine ⟨(x • U.adjugate) * aux_sym_6045 + (y • L.adjugate) * aux_sym_5374, ?_⟩
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_step_36880, hPL, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.adjugate_mul, Matrix.adjugate_mul, hU, hL, smul_smul, smul_smul,
    ← add_smul, hxy, one_smul]

theorem matrix_eq_of_det_lem_5 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    matrixDef_277 g.adjugate e * matrixDef_277 g e = 1 := by
  rw [← eq_of_matrix_lem_552, Matrix.mul_adjugate, hg, one_smul, matrix_eq_lem_212]

theorem aux_eq_lem_2212 (p : ℤ × ℤ) (e : ℕ) : aux_sym_9362 ℚ (aux_sym_8762 p e) = aux_sym_8762 (aux_sym_154 p) e :=
  eq_of_ring_hom_lem_368 (Int.castRingHom ℚ) p e

theorem aux_eq_lem_938 (α β : ℤ) (e : ℕ) : aux_sym_9362 ℚ (auxDef_4167 α β e) = auxDef_4167 (α : ℚ) β e :=
  eq_of_ring_hom_lem_163 (Int.castRingHom ℚ) α β e

theorem eq_of_matrix_lem_456 (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : aux_sym_9362 ℚ (matrixDef_277 g e) = matrixDef_277 (aux_sym_9362 ℚ g) e :=
  eq_of_matrix_ring_hom_lem_38 (Int.castRingHom ℚ) g e

theorem aux_sym_9938 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => aux_sym_47 M.W t x i) ∈ N.1 := by
  have hx : (fun _ : Unit => aux_sym_47 M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext u
    simp [aux_sym_9294]
  exact hx ▸ N.1.sum_mem fun j _ => h j

theorem aux_mem_lem_1645 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, ← smul_smul]
  exact N.1.smul_mem b h

theorem matrix_mem_lem_7 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by funext u; simp [aux_sym_9294]⟩

variable {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}

theorem aux_eq_lem_9052 (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.aux_sym_378 v (aux_sym_154 p) := by
  simp [AuxNs3693.u, aux_sym_10033.AuxStruct29.aux_sym_378, E.cast v, aux_sym_154]

theorem aux_ne_zero_lem_900 (hp : E.aux_sym_10349 (aux_sym_154 p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← aux_eq_lem_9052, h, Int.cast_zero])

theorem aux_eq_lem_1661 (hp : E.aux_sym_10349 (aux_sym_154 p)) (j : ℕ) :
    aux_decl_255 (aux_sym_8762 p (j + 1)) (E.aux_decl_973 (j + 1)) = aux_sym_4418 (auxDef_4167 p.2 (-p.1) j) (E.aux_decl_973 j) := by
  have hneg : E.aux_sym_10349 (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
      simp [aux_sym_154, Prod.ext_iff, h.1, h.2]
    · simp only [aux_sym_10033.AuxStruct29.aux_sym_378, aux_sym_154] at h ⊢
      linear_combination -h
  have hm : aux_sym_9362 ℚ (auxDef_4167 p.2 (-p.1) j) = auxDef_4167 (p.2 : ℚ) (-(p.1 : ℚ)) j := by
    rw [aux_eq_lem_938, Int.cast_neg]
  rw [aux_decl_255, aux_sym_4418, aux_eq_lem_2212, hm, aux_eq_lem_10214 hp.1, ← aux_sym_10033.AuxStruct29.aux_eq_lem_15587 E.toAuxStruct29 hneg j,
      aux_eq_lem_36, inf_comm]
  rfl

theorem aux_eq_lem_13550 (hp : E.aux_sym_10349 (aux_sym_154 p)) (j : ℕ) :
    aux_sym_4418 (aux_sym_8762 p (j + 1)) (E.aux_decl_973 (j + 1)) = (E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j) := by
  have hidx : E.aux_sym_204 ((E.aux_sym_5734 : ℝ) - j) = j + 1 := by
    have hc : ⌈((E.aux_sym_5734 : ℝ) - j)⌉ = (E.aux_sym_5734 : ℤ) - j := by
      exact_mod_cast Int.ceil_intCast ((E.aux_sym_5734 : ℤ) - j)
    simp only [aux_sym_10033.AuxStruct29.aux_sym_204, hc]
    omega
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_9223 E.toAuxStruct29 hp, hidx, aux_sym_4418, aux_eq_lem_2212]

theorem aux_lem_3719 (hp : E.aux_sym_10349 (aux_sym_154 p)) : AuxNs2652 (E.aux_sym_347 (aux_sym_154 p)) E.aux_sym_5734 :=
  aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 hp ▸ aux_sym_10033.AuxStruct29.aux_lem_3719 E.toAuxStruct29 hp.1

theorem sum_eq_lem_765 (hp : E.aux_sym_10349 (aux_sym_154 p)) : (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181 = ∑ v, (E.z v).aux_sym_181 :=
  aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 hp ▸ aux_sym_10033.AuxStruct29.sum_eq_lem_765 E.toAuxStruct29 hp.1

theorem finset_sum_eq_lem_159 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  symm
  refine Finset.sum_nbij' (fun j : ℕ => (R : ℤ) - j)
      (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ioc] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro j _
    simp
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    push_cast
    rfl

theorem finset_sum_eq_lem_91 {y : A.M.F} {R : ℕ} (hy : AuxNs2652 y R) :
    ∑ j ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (y.step (R - j)) = R + y.aux_sym_181 := by
  rw [← hy.aux_sym_5814, A.mass, mul_one, add_comm]

theorem finset_sum_eq_lem_128 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n : ℝ) + 1 - 1 - n = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem finset_sum_mem_lem_47 (hp : E.aux_sym_10349 (aux_sym_154 p)) :
    ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) - j * aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j))) =
      aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)) ^ 2 - E.aux_sym_5734 ^ 2 := by
  have hl (j : ℕ) :
      aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) = ∑ i ∈ Finset.range j, aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - i)) := by
    rw [aux_sym_10033.AuxStruct29.finset_sum_eq_lem_157 E.toAuxStruct29 hp.1 j, aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 hp]
  have hn := (aux_lem_3719 E hp).aux_sym_9005
  rw [A.mass, mul_one] at hn
  simp only [hl, Finset.sum_sub_distrib, finset_sum_eq_lem_128]
  rw [hn, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    push_cast
    ring

theorem aux_le_lem_5372 {y : A.M.F} {R : ℕ} (hy : AuxNs2652 y R) : |y.aux_sym_181| ≤ R := by
  have hs := finset_sum_eq_lem_91 hy
  have hlo : 0 ≤ ∑ j ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (y.step (R - j)) :=
    Finset.sum_nonneg fun j _ => aux_sym_3844.aux_le_lem_9167 _
  have hhi :
      ∑ j ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (y.step (R - j)) ≤ ∑ j ∈ Finset.range (2 * R), (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => (aux_sym_3844.aux_le_lem_1915 le_top).trans_eq A.mass
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hhi
  push_cast at hhi
  rw [abs_le]
  constructor <;> linarith

theorem aux_le_lem_2853 {y : A.M.F} {R : ℕ} (hy : AuxNs2652 y R) : aux_sym_2804 y.aux_sym_2728 ≤ R := by
  have hw : y.AuxNs381 R :=
    { low := fun a ha => top_le_iff.1 (hy.2.1.ge.trans (y.anti ha))
      high := fun a ha => by
        have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
        have h3 : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
        exact le_bot_iff.1 ((hy.1 a).le.trans ((y.anti h3).trans hy.2.2.le)) }
  exact (aux_sym_6440.aux_le_lem_2853 (L := A.M.Sub Unit) A.mass y).trans
      (hw.aux_sym_9458 (Nat.cast_nonneg R) A.mass.le)

end AuxNs4796
end aux_sym_4249

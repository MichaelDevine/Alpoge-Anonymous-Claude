module

public import Proofs.Measure.MeasureEventuallyFilter10
public import Proofs.Matrix.MatrixLinearMapRingHom11
import Proofs.General.AuxModule21
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace AuxNs4796
open aux_sym_279 aux_sym_10033 AuxStruct26.Sub

theorem matrix_eq_lem_64 {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * auxDef_4167 α β e = 1 := by
  have low : ((auxDef_4167 α β e).submatrix Fin.castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
    · simp [auxDef_4167]
    · have : (i : ℕ) < j := hij
      simp [auxDef_4167, this.ne, show (i : ℕ) ≠ j + 1 by omega]
  have high : ((auxDef_4167 α β e).submatrix Fin.succ id).det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · simp [auxDef_4167]
    · have : (j : ℕ) < i := hij
      simp [auxDef_4167, this.ne', show (i : ℕ) + 1 ≠ j by omega]
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  have aux_sym_6674 : ∀ f : Fin e → Fin (e + 1), ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ,
      s * auxDef_4167 α β e = ((auxDef_4167 α β e).submatrix f id).det • (1 : Matrix (Fin e) (Fin e) ℤ) := fun f =>
    ⟨_, (Matrix.mul_assoc (Matrix.adjugate _) (matrixDef_26 ℤ f) _).trans (by rw [eq_of_matrix_lem_103, Matrix.adjugate_mul])⟩
  obtain ⟨s, hs⟩ := aux_sym_6674 Fin.succ
  obtain ⟨s', hs'⟩ := aux_sym_6674 Fin.castSucc
  refine ⟨a • s + b • s', ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs, hs', low, high, smul_smul, smul_smul, ← add_smul, hab,
    one_smul]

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
  have sum : (fun _ : Unit => aux_sym_47 M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext
    simp [aux_sym_9294]
  exact sum ▸ N.1.sum_mem fun j _ => h j

theorem aux_mem_lem_1645 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, mul_smul]
  exact N.1.smul_mem b h

theorem matrix_mem_lem_7 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by rw [aux_eq_lem_12521, aux_sym_324]⟩

variable {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}

theorem aux_eq_lem_9052 (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.aux_sym_378 v (aux_sym_154 p) := by
  simp [AuxNs3693.u, AuxStruct29.aux_sym_378, E.cast, aux_sym_9362, aux_sym_154]

theorem aux_ne_zero_lem_900 (hp : E.aux_sym_10349 (aux_sym_154 p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← aux_eq_lem_9052, h, Int.cast_zero])

theorem aux_eq_lem_1661 (hp : E.aux_sym_10349 (aux_sym_154 p)) (j : ℕ) :
    aux_decl_255 (aux_sym_8762 p (j + 1)) (E.aux_decl_973 (j + 1)) = aux_sym_4418 (auxDef_4167 p.2 (-p.1) j) (E.aux_decl_973 j) := by
  have off : E.aux_sym_10349 (((-p.1 : ℤ) : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simpa [aux_sym_154, Prod.ext_iff] using h
    · simp only [AuxStruct29.aux_sym_378, aux_sym_154, Int.cast_neg] at h ⊢
      linarith
  rw [aux_decl_255, aux_sym_4418, aux_eq_lem_2212, aux_eq_lem_10214 hp.1, aux_eq_lem_938, ← E.aux_eq_lem_15587 off j, aux_eq_lem_36, inf_comm,
    Int.cast_neg]
  rfl

theorem aux_eq_lem_13550 (hp : E.aux_sym_10349 (aux_sym_154 p)) (j : ℕ) :
    aux_sym_4418 (aux_sym_8762 p (j + 1)) (E.aux_decl_973 (j + 1)) = (E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j) := by
  have idx : E.aux_sym_204 (E.aux_sym_5734 - j) = j + 1 := by
    rw [AuxStruct29.aux_sym_204, show (E.aux_sym_5734 - j : ℝ) = ((E.aux_sym_5734 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [E.aux_eq_lem_9223 hp, aux_sym_4418, aux_eq_lem_2212]
  exact congrArg (fun e => (E.aux_decl_973 e).map (aux_sym_8762 (aux_sym_154 p) e)) idx.symm

theorem aux_lem_3719 (hp : E.aux_sym_10349 (aux_sym_154 p)) : AuxNs2652 (E.aux_sym_347 (aux_sym_154 p)) E.aux_sym_5734 := E.aux_eq_lem_13012 hp ▸ E.aux_lem_3719 hp.1

theorem sum_eq_lem_765 (hp : E.aux_sym_10349 (aux_sym_154 p)) : (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181 = ∑ v, (E.z v).aux_sym_181 :=
  E.aux_eq_lem_13012 hp ▸ E.sum_eq_lem_765 hp.1

theorem finset_sum_eq_lem_159 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem finset_sum_eq_lem_91 {y : A.M.F} {R : ℕ} (hy : AuxNs2652 y R) :
    ∑ j ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (y.step (R - j)) = R + y.aux_sym_181 := by
  rw [← hy.aux_sym_5814, A.mass, mul_one, add_comm]

theorem finset_sum_eq_lem_128 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem finset_sum_mem_lem_47 (hp : E.aux_sym_10349 (aux_sym_154 p)) :
    ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) - j * aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j))) =
      aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)) ^ 2 - E.aux_sym_5734 ^ 2 := by
  simp only [E.finset_sum_eq_lem_157 hp.1, E.aux_eq_lem_13012 hp]
  rw [(aux_lem_3719 E hp).aux_sym_9005, A.mass, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, finset_sum_eq_lem_128,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem aux_le_lem_5372 {y : A.M.F} {R : ℕ} (hy : AuxNs2652 y R) : |y.aux_sym_181| ≤ R := by
  have sum := finset_sum_eq_lem_91 hy
  have low : 0 ≤ ∑ j ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (y.step (R - j)) :=
    Finset.sum_nonneg fun _ _ => aux_sym_3844.aux_le_lem_9167 _
  have high := Finset.sum_le_card_nsmul (Finset.range (2 * R)) (fun j => aux_sym_3844.aux_sym_6360 (y.step (R - j))) 1
    fun _ _ => (aux_sym_3844.aux_le_lem_1915 le_top).trans_eq A.mass
  rw [Finset.card_range, nsmul_one, Nat.cast_mul, Nat.cast_two] at high
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem aux_le_lem_2853 {y : A.M.F} {R : ℕ} (hy : AuxNs2652 y R) : aux_sym_2804 y.aux_sym_2728 ≤ R := by
  have hy' := aux_iff_lem_984.2 hy
  have aux_sym_7862 : y.AuxNs381 R := ⟨fun _ ha => top_le_iff.1 (hy'.2.1 ▸ y.anti ha), hy'.2.2⟩
  have one : aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  exact (aux_sym_6440.aux_le_lem_2853 one y).trans (aux_sym_7862.aux_sym_9458 R.cast_nonneg one.le)

end AuxNs4796
end aux_sym_4249

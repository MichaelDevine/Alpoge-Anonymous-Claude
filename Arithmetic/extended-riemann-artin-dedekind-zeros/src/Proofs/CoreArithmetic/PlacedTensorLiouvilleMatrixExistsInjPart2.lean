module

public import Mathlib

@[expose] public section

namespace PlacedTensorLiouville
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_exists_of_inj_lem [Fintype κ] {t : Matrix κ ι ℤ}
    (ht : Function.Injective t.mulVec) :
    ∃ (s : Matrix ι κ ℤ) (q : ℤ), q ≠ 0 ∧ s * t = q • (1 : Matrix ι ι ℤ) := by
  have hg : (tᵀ * t).det ≠ 0 := by
    intro h0
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_15664⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have h : t *ᵥ v ⬝ᵥ t *ᵥ v = 0 := calc
      _ = (v ᵥ* tᵀ) ⬝ᵥ t *ᵥ v := by rw [vecMul_transpose]
      _ = v ⬝ᵥ (tᵀ * t) *ᵥ v := by rw [← dotProduct_mulVec, mulVec_mulVec]
      _ = 0 := by rw [h_step_hyp_15664, dotProduct_zero]
    exact core_arithmetic_eq_lem_15176 (ht (by rw [dotProduct_self_eq_zero.mp h, mulVec_zero]))
  exact ⟨adjugate (tᵀ * t) * tᵀ, _, hg, by rw [Matrix.mul_assoc, adjugate_mul]⟩

private theorem core_arithmetic_prop_of_matrix_lem_90 {R : Type} [CommRing R] (Q : Matrix ι ι R → Prop) (one : Q 1)
    (mul : ∀ a b, Q a → Q b → Q (a * b)) (d : ι → R)
    (matrix_eq_lem_724 : ∀ i, Q (diagonal (Function.update 1 i (d i)))) : Q (diagonal d) := by
  have key : ∀ s : Finset ι, Q (diagonal fun k => if k ∈ s then d k else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one
    | insert a s ha ih =>
      convert mul _ _ (matrix_eq_lem_724 a) ih using 1
      rw [diagonal_mul_diagonal]
      congr 1; ext k
      by_cases hk : k = a <;> simp [hk, ha]
  simpa using key Finset.univ

theorem core_arithmetic_prop_of_matrix_det_lem_6 (P : Matrix ι ι ℤ → Prop) (one : P 1)
    (diag : ∀ i q, q ≠ 0 → P (diagonal (Function.update 1 i q)))
    (trans : ∀ i j c, i ≠ j → P (transvection i j c))
    (mul : ∀ a b, a.det ≠ 0 → b.det ≠ 0 → P a → P b → P (a * b))
    (cancel : ∀ (c : ℤ) a, c ≠ 0 → a.det ≠ 0 → P (c • 1) → P (c • a) → P a)
    {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : P p := by
  have coeff_ne_zero_of_val_lem : ∀ (a b : ℤ) (i k : ι), a ≠ 0 → b ≠ 0 → Function.update (fun _ => a) i b k ≠ 0 :=
    fun a b i k ha hb => by by_cases h : k = i <;> simp [h, ha, hb]
  have artin_galois_eq_lem_6384 : ∀ a b, a.det ≠ 0 ∧ P a → b.det ≠ 0 ∧ P b → (a * b).det ≠ 0 ∧ P (a * b) :=
    fun a b ha hb => ⟨by rw [det_mul]; exact mul_ne_zero ha.1 hb.1, mul a b ha.1 hb.1 ha.2 hb.2⟩
  have hD : ∀ d : ι → ℤ, (∀ k, d k ≠ 0) → (diagonal d).det ≠ 0 ∧ P (diagonal d) := fun d hd =>
    core_arithmetic_prop_of_matrix_lem_90 _ ⟨by simp, one⟩ artin_galois_eq_lem_6384 d fun i => ⟨by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => coeff_ne_zero_of_val_lem 1 _ i k one_ne_zero (hd i),
      diag i (d i) (hd i)⟩
  let Q : Matrix ι ι ℚ → Prop := fun M => ∃ c : ℤ, c ≠ 0 ∧ ∃ A : Matrix ι ι ℤ,
    (A.det ≠ 0 ∧ P A) ∧ A.map (Int.castRingHom ℚ) = (c : ℚ) • M
  have witt_subspace_eq_lem_1118 : ∀ a b, Q a → Q b → Q (a * b) := by
    rintro a b ⟨c, hc, A, hA, h_step_hyp_34548⟩ ⟨e, he, B, hB, hBe⟩
    refine ⟨c * e, mul_ne_zero hc he, A * B, artin_galois_eq_lem_6384 A B hA hB, ?_⟩
    rw [Matrix.map_mul, h_step_hyp_34548, hBe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have h_step_hyp_29618 : ∀ D : ι → ℚ, (diagonal D).det ≠ 0 → Q (diagonal D) := fun D hD0 => by
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hD0
    refine core_arithmetic_prop_of_matrix_lem_90 Q ⟨1, one_ne_zero, 1, ⟨by simp, one⟩, by simp⟩ witt_subspace_eq_lem_1118 D fun i => ?_
    have h := fun k => coeff_ne_zero_of_val_lem (D i).den _ i k (by positivity) (Rat.num_ne_zero.mpr (hD0 i (by simp)))
    refine ⟨(D i).den, by positivity, _, hD _ h, ?_⟩
    rw [diagonal_map (map_zero _), ← diagonal_smul]
    congr 1; ext k
    by_cases h : k = i <;> simp [h]
  have h_step_hyp_12566 : ∀ t : TransvectionStruct ι ℚ, Q t.toMatrix := by
    rintro ⟨i, j, hij, x⟩
    refine ⟨x.den, by positivity, _, artin_galois_eq_lem_6384 _ _ (artin_galois_eq_lem_6384 _ _ (hD _ fun k => coeff_ne_zero_of_val_lem x.den 1 i k
      (by positivity) one_ne_zero)
      ⟨by rw [det_transvection_of_ne _ _ hij]; simp, trans i j x.num hij⟩)
      (hD _ fun k => coeff_ne_zero_of_val_lem 1 x.den i k one_ne_zero (by positivity)), ?_⟩
    ext k l
    simp only [TransvectionStruct.toMatrix_mk, map_apply, mul_diagonal, diagonal_mul, transvection,
      Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, one_apply]
    by_cases hk : k = i <;> by_cases hl : l = j <;> by_cases artin_galois_exists_lem_838 : k = l <;>
      simp_all [Function.update_apply, hij.symm, eq_comm (a := i) (b := k),
        eq_comm (a := i) (b := l), eq_comm (a := j) (b := l)]
  obtain ⟨c, hc, A, ⟨-, h_step_hyp_15192⟩, mvpoly_poly_coeff_eq_lem_106⟩ := diagonal_transvection_induction_of_det_ne_zero Q
    (p.map (Int.castRingHom ℚ)) (fun h => hp (by simpa using (RingHom.map_det _ p).trans h))
    h_step_hyp_29618 h_step_hyp_12566 fun a b _ _ => witt_subspace_eq_lem_1118 a b
  obtain rfl : A = c • p :=
    map_injective (Int.castRingHom ℚ).injective_int (mvpoly_poly_coeff_eq_lem_106.trans (by ext; simp [-zsmul_eq_mul]))
  exact cancel c p hc hp (by rw [smul_one_eq_diagonal]; exact (hD _ fun _ => hc).2) h_step_hyp_15192

end PlacedTensorLiouville

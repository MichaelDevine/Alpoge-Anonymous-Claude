import Proofs.Matrix.MatrixSubgroupFinsetEq
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixDetTrace3

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs5199
open Matrix
open scoped Kronecker
open aux_sym_9078.aux_sym_7320 (AuxStruct297)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrix_eq_lem_172 {R : Type} [CommRing R] {m n : Type} (A : Matrix m n R) :
    blockDiagonal (fun _ : κ => A) = A ⊗ₖ (1 : Matrix κ κ R) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [blockDiagonal_apply, one_apply, mul_ite]

theorem matrix_eq_lem_18 {R : Type} [CommRing R] {μ m : Type} [Fintype μ] [DecidableEq μ] [Fintype m] [DecidableEq m]
    (e : μ ≃ m × κ) (A : Matrix m m R) : aux_sym_6671.aux_sym_4958.aux_decl_102 e R A = (blockDiagonal fun _ : κ => A).submatrix e e := by
  rw [aux_sym_6671.aux_sym_4958.aux_lem_13434, matrix_eq_lem_172]

theorem aux_lem_23662 {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (c : o → n) : X * Y.submatrix id c = (X * Y).submatrix id c := submatrix_mul_equiv X Y id (Equiv.refl m) c

theorem aux_lem_11712 {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) : X.submatrix r id * Y = (X * Y).submatrix r id := submatrix_mul_equiv X Y r (Equiv.refl m) id

theorem eq_of_matrix_lem_480 {R : Type} [Semiring R] {l m n o p : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) (c : p → n) : X.submatrix r id * Y.submatrix id c = (X * Y).submatrix r c :=
  submatrix_mul_equiv X Y r (Equiv.refl m) c

theorem matrix_eq_lem_224 {R : Type} [Ring R] {n o : Type} (a : Matrix ι n ℤ) (c : o → n × κ) :
    aux_sym_364 R ((blockDiagonal fun _ : κ => a).submatrix id c) = (blockDiagonal fun _ : κ => aux_sym_364 R a).submatrix id c := by
  ext; simp only [aux_sym_364, map_apply, submatrix_apply, blockDiagonal_apply, id]; split_ifs <;> simp

theorem pow (k : AuxStruct297) (L : aux_sym_10109 (aux_sym_4831 k) ι) (hm : aux_sym_7954 k L) : aux_sym_7954 k (L.pow κ) := by
  obtain ⟨h, τ, E, φ, hh, hs, hE, aux_sym_5952, hj, hρ⟩ := hm
  let ε : Fin (4 * card (ι × κ)) ≃ Fin h × κ :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, hh, mul_assoc])
  obtain ⟨hs', hcx⟩ := aux_sym_6671.aux_sym_4958.complex_eq_lem_561 ε hs
  refine ⟨_, aux_sym_6671.aux_sym_4958.aux_decl_102 ε ℂ τ, blockDiagonal fun _ : κ => E,
    fun i => (blockDiagonal fun _ : κ => φ i).submatrix id (aux_sym_6671.aux_sym_4958.aux_sym_2758 ε), rfl, hs', ?_, ?_, ?_, ?_⟩
  · rw [blockDiagonal_transpose]; simp only [hE]; exact blockDiagonal_neg _
  · rw [← aux_sym_6671.aux_sym_4958.aux_eq_lem_10050 ε ℚ, ← aux_sym_5952, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrix_eq_lem_18, matrix_eq_lem_224, transpose_submatrix, blockDiagonal_transpose, aux_lem_11712, eq_of_matrix_lem_480]
    simp only [blockDiagonal_mul]
  · intro i
    have hp : (L.pow κ).j = blockDiagonal fun _ : κ => L.j := rfl
    dsimp only; rw [hp]
    rw [hcx, matrix_eq_lem_18, matrix_eq_lem_224, Matrix.mul_neg, submatrix_mul_equiv, aux_lem_23662]
    simp only [← blockDiagonal_mul]
    have hk : (fun _ : κ => L.j * aux_sym_364 ℝ (φ i)) = -(fun _ : κ => aux_sym_364 ℝ (φ i) * aux_sym_9078.aux_sym_822 τ) :=
      funext fun _ => by rw [← hj i, Matrix.mul_neg]; rfl
    rw [hk, blockDiagonal_neg]; rfl
  · intro σ
    obtain ⟨u, ⟨u', hM, hr⟩, hu⟩ := hρ σ
    refine ⟨aux_sym_6671.aux_sym_4958.aux_decl_102 (aux_sym_6671.aux_sym_4958.aux_sym_2758 ε) aux_sym_6885 u, ⟨fun N => aux_sym_6671.aux_sym_4958.aux_decl_102 (aux_sym_6671.aux_sym_4958.aux_sym_2758 ε) ℤ (u' N),
      aux_sym_6671.aux_sym_4958.complex_of_ring_hom_lem_2 ε aux_sym_9078.aux_lem_18853 hM, fun N => ?_⟩, fun i => ?_⟩
    · show (aux_sym_6671.aux_sym_4958.aux_decl_102 _ aux_sym_6885 u).map (fun x : aux_sym_6885 => x.1 N) = (aux_sym_6671.aux_sym_4958.aux_decl_102 _ ℤ (u' N)).map (Int.cast : ℤ → ZMod (N : ℕ))
      rw [aux_sym_6671.aux_sym_4958.eq_of_matrix_lem_166 (aux_sym_6671.aux_sym_4958.aux_sym_2758 ε) (fun x : aux_sym_6885 => x.1 N) rfl u, aux_sym_6671.aux_sym_4958.eq_of_matrix_lem_166 (aux_sym_6671.aux_sym_4958.aux_sym_2758 ε) _ Int.cast_zero (u' N)]
      exact congrArg (aux_sym_6671.aux_sym_4958.aux_decl_102 (aux_sym_6671.aux_sym_4958.aux_sym_2758 ε) (ZMod (N : ℕ))) (hr N)
    · have hp : (L.pow κ).ρ σ = blockDiagonal fun _ : κ => L.ρ σ := rfl
      dsimp only; rw [hp]
      rw [matrix_eq_lem_18, matrix_eq_lem_224, submatrix_mul_equiv, aux_lem_23662]
      simp only [← blockDiagonal_mul, hu i]

end aux_sym_9716.P.AuxNs5199

theorem aux_sym_9716.P.aux_sym_7614 (aux_sym_2648 : aux_sym_9716.aux_sym_655) : aux_sym_9716.auxDef_7068 := fun k _ _ _ _ _ _ L =>
  ⟨fun L' hi hm => aux_sym_9716.P.AuxNs5199.aux_lem_7102 aux_sym_2648 k L L' hi hm, aux_sym_9716.P.AuxNs5199.pow k L⟩

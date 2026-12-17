import Proofs.Matrix.MatrixDefs
import Proofs.NumberField.NumberFieldMatrixDet15

namespace AuxNs4304

open Matrix AuxNs4254

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {N : ℕ}

section
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]

private def aux_decl_191 (M : Matrix ι ι (Matrix κ κ S)) : Matrix (κ × ι) (κ × ι) S := of fun p q => M p.2 q.2 p.1 q.1

omit [DecidableEq κ] [DecidableEq ι] in
private theorem eq_of_matrix_lem_419 (M M' : Matrix ι ι (Matrix κ κ S)) : aux_decl_191 (M * M') = aux_decl_191 M * aux_decl_191 M' := by
  ext p q
  simp [aux_decl_191, mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [CommRing S] in
private theorem matrix_bijective_lem : Function.Bijective (aux_decl_191 : Matrix ι ι (Matrix κ κ S) → _) :=
  ⟨fun _ _ e => by ext i k a b; exact congrFun₂ e (a, i) (b, k),
    fun T => ⟨of fun i k => of fun a b => T (a, i) (b, k), rfl⟩⟩

omit [Fintype κ] [DecidableEq κ] [Fintype ι] in
private theorem matrix_eq_lem_268 (A : Matrix κ κ S) :
    aux_decl_191 (diagonal fun _ : ι => A) = blockDiagonal fun _ => A := by
  ext p q
  simp only [aux_decl_191, of_apply, diagonal_apply, blockDiagonal_apply]
  split_ifs <;> rfl

private theorem of_matrix_lem_189 {T : Matrix κ κ ℤ} :
    T ∈ matrixSubringComapDef j ↔ j * T.map ((↑) : ℤ → ℝ) = T.map ((↑) : ℤ → ℝ) * j := by
  simp only [matrixSubringComapDef, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  rfl

private theorem matrix_iff_lem_6 {M : Matrix ι ι (Matrix κ κ ℤ)} :
    aux_decl_191 M ∈ matrixSubringComapDef (blockDiagonal fun _ : ι => j) ↔ ∀ i k, M i k ∈ matrixSubringComapDef j := by
  have e : (aux_decl_191 M).map ((↑) : ℤ → ℝ) = aux_decl_191 (M.map fun A => A.map (↑)) := rfl
  rw [of_matrix_lem_189, e, ← matrix_eq_lem_268, ← eq_of_matrix_lem_419, ← eq_of_matrix_lem_419, matrix_bijective_lem.1.eq_iff, ← ext_iff]
  simp only [diagonal_mul, mul_diagonal, map_apply, of_matrix_lem_189]

omit [DecidableEq κ] in
private theorem matrix_lem_44 {P : Matrix κ κ ℝ} (h : P.PosDef) : (blockDiagonal fun _ : ι => P).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_blockDiagonal_iff.2 fun _ => h.1) fun x hx => ?_
  have e : star x ⬝ᵥ (blockDiagonal fun _ : ι => P) *ᵥ x =
      ∑ i, star (fun a => x (a, i)) ⬝ᵥ P *ᵥ fun a => x (a, i) := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type_right, blockDiagonal_apply]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
  rw [e]
  exact Finset.sum_pos' (fun _ _ => h.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨p.2, Finset.mem_univ _, h.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, hp⟩)⟩

private theorem AuxNs186.aux_decl_196 (h : AuxNs186 j E) :
    AuxNs186 (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) where
  square := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
    simp only [h.square]
    rfl
  alternating := by
    rw [blockDiagonal_transpose, ← blockDiagonal_neg]
    simp only [h.alternating]
    rfl
  positive := by
    rw [blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
    exact matrix_lem_44 h.positive
  fld_1968 := by
    rw [det_blockDiagonal]
    exact IsUnit.prod_univ_iff.2 fun _ => h.fld_1968

end

private theorem AuxNs186.aux_lem_287 (h : AuxNs186 j E) {F Γ : Matrix κ κ ℤ} {d : ℕ} (hd : d ≠ 0)
    (hΓ : Γ ∈ matrixSubringComapDef j) (hF : IsUnit F.det) (alt : Fᵀ = -F) (e : d • F = Γᵀ * E * Γ) : AuxNs186 j F := by
  refine ⟨h.square, alt, ?_, hF⟩
  have aux_sym_6395 : Γ.det ≠ 0 := fun h0 => by
    have := congrArg det e
    rw [det_mul, h0, mul_zero, ← Nat.cast_smul_eq_nsmul ℤ, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hd)) hF.ne_zero this
  have hinj : Function.Injective (Γ.map ((↑) : ℤ → ℝ)).mulVec := by
    refine mulVec_injective_of_det_ne_zero ?_
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.2 aux_sym_6395
  have e' : (d : ℝ) • F.map ((↑) : ℤ → ℝ) = (Γ.map (↑))ᵀ * E.map (↑) * Γ.map (↑) := by
    ext a b
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun₂ e a b)
    simpa [mul_apply] using this
  have hpos := (h.positive.conjTranspose_mul_mul_same hinj).smul (inv_pos.2 (Nat.cast_pos.2 hd.bot_lt : (0 : ℝ) < d))
  rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, of_matrix_lem_189.1 hΓ, transpose_mul,
    mul_assoc jᵀ, mul_assoc jᵀ, ← e', Matrix.mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 hd)] at hpos

theorem AuxNs5113.of_matrix_lem_336 {ι : Type} [Fintype ι] [DecidableEq ι] (h : AuxNs186 j E) [StarRing (matrixSubringComapDef j)]
    (hs : ∀ x : matrixSubringComapDef j, E * (star x).1 = x.1ᵀ * E) (hN : AuxNs5113 (blockDiagonal fun _ : ι => j) N) :
    AuxNs4185 (matrixSubringComapDef j) ι N := by
  intro q hq
  let Ψ : Matrix ι ι (matrixSubringComapDef j) → Matrix (κ × ι) (κ × ι) ℤ := fun x => aux_decl_191 (x.map (matrixSubringComapDef j).subtype)
  have hP : AuxNs186 (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) := h.aux_decl_196
  set D : Matrix (κ × ι) (κ × ι) ℤ := blockDiagonal fun _ : ι => E with hD
  have hmul : ∀ x y, Ψ (x * y) = Ψ x * Ψ y := fun x y => by simp only [Ψ, Matrix.map_mul, eq_of_matrix_lem_419]
  have aux_sym_3753 : Ψ 1 = 1 := by
    simp only [Ψ, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (matrix_eq_lem_268 1).trans blockDiagonal_one
  have hmem : ∀ x, Ψ x ∈ matrixSubringComapDef (blockDiagonal fun _ : ι => j) := fun x => matrix_iff_lem_6.2 fun i k => (x i k).2
  have h_step_14244 : ∀ x, D * Ψ xᴴ = (Ψ x)ᵀ * D := fun x => by
    have e : (Ψ x)ᵀ = aux_decl_191 (of fun i k => (x k i).1ᵀ) := rfl
    rw [e, hD, ← matrix_eq_lem_268, ← eq_of_matrix_lem_419, ← eq_of_matrix_lem_419]
    congr 1
    ext1 i k
    rw [diagonal_mul, mul_diagonal]
    exact hs (x k i)
  obtain ⟨a, b, hab, U, hU, e⟩ := hN (fun k => D * Ψ (q k)) fun k => by
    obtain ⟨hu, hh, d, γ, hd, e⟩ := hq k
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    refine hP.aux_lem_287 hd (hmem γ) ?_ ?_ ?_
    · rw [det_mul]
      refine hP.fld_1968.mul (IsUnit.of_mul_eq_one (Ψ y).det ?_)
      rw [← det_mul, ← hmul, hy, aux_sym_3753, det_one]
    · rw [transpose_mul, hP.alternating, Matrix.mul_neg, ← h_step_14244, hh]
    · rw [← h_step_14244, mul_assoc, ← hmul, ← e, ← mul_smul_comm]
      rfl
  obtain ⟨M, rfl⟩ := matrix_bijective_lem.2 U
  let u : Matrix ι ι (matrixSubringComapDef j) := of fun i k => ⟨M i k, matrix_iff_lem_6.1 hU i k⟩
  refine ⟨a, b, hab, u, ?_⟩
  rw [show aux_decl_191 M = Ψ u from rfl, ← mul_assoc, ← h_step_14244, mul_assoc, mul_assoc, ← hmul, ← hmul,
    ((isUnit_iff_isUnit_det D).2 hP.fld_1968).mul_right_inj, ← mul_assoc] at e
  exact map_injective Subtype.val_injective (matrix_bijective_lem.1 e)

end AuxNs4304

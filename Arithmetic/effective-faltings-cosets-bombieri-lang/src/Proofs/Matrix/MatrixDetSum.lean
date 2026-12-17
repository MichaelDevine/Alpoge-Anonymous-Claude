module
public import Proofs.NumberField.NumberFieldMvpolyMatrix97

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open Function Matrix

namespace AuxNs1834

variable {F : Type} [Field F] {κ : Type} {n : ℕ}

def matrixDef_53 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → κ → F) j (I i)

theorem det_eq_lem_45 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) :
    (matrixDef_53 z y I).det = matrixDetDef_6 z y I :=
  rfl

omit [Field F] in
theorem aux_lem_4114 [CommRing F] [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (i : Fin (n + 1)) (l : κ) :
    (matrixDef_53 z y I).updateCol i (fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) =
      matrixDef_53 z y (update I i l) := by
  ext j i'
  rw [Matrix.updateCol_apply]
  by_cases h : i' = i
  · subst h
    simp [matrixDef_53]
  · simp [matrixDef_53, h]

theorem aux_lem_18533 [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ)
    (l : κ) (i : Fin (n + 1)) :
    ((matrixDef_53 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k l) i =
      matrixDetDef_6 z y (update I i l) / matrixDetDef_6 z y I := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
    Matrix.cramer_apply, aux_lem_4114, det_eq_lem_45, det_eq_lem_45, Ring.inverse_eq_inv',
    smul_eq_mul, div_eq_inv_mul]

theorem aux_eq_lem_2390 (z : κ → F) (y : Fin n → κ → F) (I : Fin (n + 1) → κ) (σ : Equiv.Perm (Fin (n + 1))) :
    matrixDetDef_6 z y (I ∘ σ) = Equiv.Perm.sign σ * matrixDetDef_6 z y I :=
  Matrix.det_permute' σ (matrixDef_53 z y I)

theorem aux_ne_zero_lem_489 [DecidableEq κ] (z : κ → F) (y : Fin n → κ → F) (b : κ) (hp : matrixDetDef_6 z y ≠ 0)
    (hb : z b ≠ 0) : ∃ I : Fin (n + 1) → κ, I 0 = b ∧ matrixDetDef_6 z y I ≠ 0 := by
  obtain ⟨I, hI⟩ := Function.ne_iff.mp hp
  replace hI : matrixDetDef_6 z y I ≠ 0 := hI
  set M := matrixDef_53 z y I
  set u := M⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b
  have aux_sym_6395 : IsUnit M.det := (isUnit_iff_ne_zero).mpr hI
  have hu : u ≠ 0 := by
    intro h0
    have h_step_19339 : M *ᵥ u = fun k => (Fin.cons z y : Fin (n + 1) → κ → F) k b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M aux_sym_6395, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h_step_19339
    exact hb (by simpa using (congrFun h_step_19339 0).symm)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hj' : matrixDetDef_6 z y (update I j b) ≠ 0 := by
    intro h0
    apply hj
    simp only [u, M, aux_lem_18533 z y I, h0, zero_div, Pi.zero_apply]
  refine ⟨update I j b ∘ Equiv.swap 0 j, by simp, ?_⟩
  rw [aux_eq_lem_2390]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 j)) with h | h <;> simp [h, hj']

theorem matrix_det_eq_lem_98 (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hM : M.det ≠ 0) :
    (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det * M.det = M 0 0 := by
  set A := M⁻¹.updateRow 0 (Pi.single 0 1)
  have h_step_32240 : A * M = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0) := by
    ext j i
    cases j using Fin.cases with
    | zero => simp [A, Matrix.mul_apply, Pi.single_apply]
    | succ j =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero j), Matrix.mul_apply]
      simp only [A, Matrix.updateRow_ne (Fin.succ_ne_zero j)]
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul M ((isUnit_iff_ne_zero).mpr hM)]
  have hA : A.det = (Matrix.of fun j k : Fin n => M⁻¹ j.succ k.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [A, Fin.succ_ne_zero, Matrix.submatrix]
  have hB : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).updateRow 0 (M 0)).det = M 0 0 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h1 : (Matrix.of fun i j : Fin n => if i = j then (1 : F) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    simp [Matrix.one_apply, Fin.succ_ne_zero, Matrix.submatrix, h1]
  rw [← hA, ← Matrix.det_mul, h_step_32240, hB]

end AuxNs1834

open AuxNs1834

theorem AuxNs209 : AuxNs1834 := by
  intro F _ v r n z y b hp hb
  obtain ⟨I₁, h_step_24772, hI₁⟩ := aux_ne_zero_lem_489 z y b hp hb
  have : Nonempty {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} := ⟨⟨I₁, h_step_24772⟩⟩
  obtain ⟨⟨I, h_step_7938⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (n + 1) → Fin (r + 1) // J 0 = b} => v (matrixDetDef_6 z y J)
  have hpos : 0 < v (matrixDetDef_6 z y I) :=
    (v.pos hI₁).trans_le (hmax ⟨I₁, h_step_24772⟩)
  have hI : matrixDetDef_6 z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (matrixDef_53 z y I)⁻¹ j.succ k.succ, fun j => (matrixDef_53 z y I)⁻¹ j.succ 0, fun j l => ?_, ?_⟩
  · have aux_sym_10077 : ∑ k, (Matrix.of fun j k : Fin n => (matrixDef_53 z y I)⁻¹ j.succ k.succ) j k * y k l +
        (matrixDef_53 z y I)⁻¹ j.succ 0 * z l =
        ((matrixDef_53 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → F) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [aux_sym_10077, aux_lem_18533 z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, h_step_7938]⟩
  · have aux_sym_6395 := matrix_det_eq_lem_98 (matrixDef_53 z y I) (by rwa [det_eq_lem_45])
    have h_step_4763 : matrixDef_53 z y I 0 0 = z b := by simp [matrixDef_53, h_step_7938]
    rw [det_eq_lem_45, h_step_4763] at aux_sym_6395
    rw [← aux_sym_6395, map_mul]
    exact mul_le_mul_of_nonneg_left 
      (le_ciSup (Set.finite_range fun J => v (matrixDetDef_6 z y J)).bddAbove I) (v.nonneg _)

end aux_sym_5167.AuxNs3151.AuxNs963

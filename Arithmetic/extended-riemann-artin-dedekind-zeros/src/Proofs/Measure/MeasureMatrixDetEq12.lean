module
public import Proofs.Measure.MeasureMatrixDet21
public import Proofs.Measure.MeasureZmodFilter11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

open Matrix aux_sym_4249.AuxNs4096

private theorem det_eq_lem_18 (r : ℕ) (u : ℤ) : (matrixDef_314 r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixDef_314]
  · intro i l hli
    simp [matrixDef_314, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

private def matrixDef_250 (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => matrixDef_314 r u).submatrix Prod.swap Prod.swap

private theorem det_eq_lem_2 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    (matrixDef_250 Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => matrixDef_314 r u)
  rw [matrixDef_250, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [det_eq_lem_18]

private theorem zmod_eq_lem_143 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ} (u : ℤ)
    (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((matrixDef_250 Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = aux_sym_8814 (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixDef_250, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

private theorem of_matrix_det_lem_47 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} [NeZero N]
    {E : aux_sym_1797 → σ → ZMod N} (hE : AuxNs2909 E) (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) :
    AuxNs2909 fun ω => M *ᵥ E ω :=
  aux_sym_1069.aux_lem_17925 hE
    { toFun := fun z => M *ᵥ z
      invFun := fun z => M⁻¹ *ᵥ z
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

private theorem det_zmod_eq_lem_3 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((matrixDef_250 Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (matrixDef_250 Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (matrixDef_250 Φ r u)
    from rfl, ← RingHom.map_det, det_eq_lem_2, map_one]

private theorem zmod_finset_of_prime_lem {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
    {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (a : Φ → aux_decl_584 r) (ha : ∀ φ i, AuxNs5949 n (a φ i))
    {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : AuxNs2909 E) (u : ℤ) :
    (aux_sym_4518 Finset.univ fun φ => Cone.aux_decl_413 S n (a φ) fun ω => aux_sym_8814 (u : ZMod (p ^ n)) fun l => E ω (φ, l)) =
      Cone.aux_decl_413 S n (fun q => a q.1 q.2) fun ω => (matrixDef_250 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω := by
  have hF : AuxNs2909 fun ω => (matrixDef_250 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω :=
    of_matrix_det_lem_47 hE _ (by rw [det_zmod_eq_lem_3]; exact isUnit_one)
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ :=
    S.eq_zero_of_zmod_lem_25 (E := fun q ω => ((matrixDef_250 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) hF
  have hu : ∀ q : Φ × Fin (r + 1), zmodPrimeNnrealDef_6 S n (a q.1 q.2)
      (fun ω => ((matrixDef_250 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) ∈ ℒ :=
    fun q => hmem q _ (aux_sym_9833.Cone.aux_sym_6999 S (ha q.1 q.2))
  rw [Cone.aux_decl_413, h_step_50765.finset_eq_lem_2 hu]
  refine aux_eq_lem_11186 fun φ _ => ?_
  rw [Cone.aux_decl_413]
  refine aux_eq_lem_11186 fun i _ => ?_
  simp only [zmod_eq_lem_143]

theorem le_of_zmod_nnreal_lem_14 {w : aux_sym_9833.AuxNs1686} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {r : ℕ} (a : Φ → aux_decl_584 r) (ha : ∀ φ i, AuxNs5949 n (a φ i)) {s : ℕ → ℝ → ℝ≥0} (hs : AuxNs5949 n s)
    (hle : ∀ φ i m μ, a φ i m μ ≤ s m μ) {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) (u : ℤ)
    {Γ : Type} {V : aux_sym_1797 → Γ} (hV : Loc V) :
    aux_sym_6129 (aux_sym_86.aux_sym_8110 (w := w) P n a E (some u)) (aux_sym_9505 (w.core P).W' V) ≤
      aux_sym_6129 (Cone.aux_decl_413 (w.sys P hP) n (fun _ => s) E) (aux_sym_9505 (w.core P).W' V) := by
  have h_step_24489 : aux_sym_86.aux_sym_8110 (w := w) P n a E (some u) = Cone.aux_decl_413 (w.sys P hP) n (fun q => a q.1 q.2)
      fun ω => (matrixDef_250 Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) *ᵥ E ω := by
    simp only [aux_sym_86.aux_sym_8110, hP, ↓reduceDIte]
    exact zmod_finset_of_prime_lem (w.sys P hP) a ha hE u
  rw [h_step_24489]
  have key := aux_sym_10207.AuxNs204.zmod_le_of_matrix_det_lem (w.sys P hP) (fun q => ha q.1 q.2) hs (fun q => hle q.1 q.2) (matrixDef_250 Φ r u)
    (by rw [det_eq_lem_2, Int.cast_one]; exact isUnit_one) hE hV
  exact key

end aux_sym_10207.AuxNs200.AuxNs6849

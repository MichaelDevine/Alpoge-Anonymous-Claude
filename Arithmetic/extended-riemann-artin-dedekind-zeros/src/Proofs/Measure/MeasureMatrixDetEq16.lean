module
public import Proofs.Measure.MeasureMatrixZmod8
public import Proofs.Measure.MeasureZmodFilter11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682.AuxNs802

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

open Matrix

section Frame

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem det_eq_lem_17 (r : ℕ) (u : ℤ) : (matrixDef_314 r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixDef_314]
  · intro i l hli
    simp [matrixDef_314, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

def matrixDef_61 (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) : Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => matrixDef_314 r u).submatrix Prod.swap Prod.swap

theorem det_eq_lem_23 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) : (matrixDef_61 Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => matrixDef_314 r u)
  rw [matrixDef_61, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [det_eq_lem_17]

theorem zmod_eq_lem_5 {N : ℕ} (u : ℤ) (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((matrixDef_61 Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = aux_sym_8814 (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixDef_61, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

theorem det_zmod_eq_lem_5 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((matrixDef_61 Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (matrixDef_61 Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (matrixDef_61 Φ r u)
    from rfl, ← RingHom.map_det, det_eq_lem_23, map_one]

end Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem of_matrix_det_lem_27 {N : ℕ} [NeZero N] {E₁ E₂ : aux_sym_1797 → σ → ZMod N} (h : AuxNs2909 fun o => (E₁ o, E₂ o))
    (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) : AuxNs2909 fun o => (M *ᵥ E₁ o, M *ᵥ E₂ o) :=
  aux_sym_1069.aux_lem_17925 h
    { toFun := fun z => (M *ᵥ z.1, M *ᵥ z.2)
      invFun := fun z => (M⁻¹ *ᵥ z.1, M⁻¹ *ᵥ z.2)
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

theorem of_zmod_lem_177 {N : ℕ} [NeZero N] {E₁ E₂ : aux_sym_1797 → σ → ZMod N} (h : AuxNs2909 fun o => (E₁ o, E₂ o)) :
    AuxNs2909 fun o => (E₁ o, E₁ o + E₂ o) :=
  aux_sym_1069.aux_lem_17925 h
    { toFun := fun x => (x.1, x.1 + x.2)
      invFun := fun x => (x.1, x.2 - x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem finset_of_zmod_lem_4 (S : aux_sym_10109 D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → aux_decl_584 r)
    (hb : ∀ φ i, AuxNs5949 n (b φ i)) {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    (aux_sym_4518 Finset.univ fun φ => Cone.aux_decl_413 S n (b φ) fun o l => E o (φ, l)) =
      Cone.aux_decl_413 S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), zmodPrimeNnrealDef_6 S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (aux_sym_9833.Cone.aux_sym_6999 S (hb q.1 q.2))
  rw [Cone.aux_decl_413, h_step_50765.finset_eq_lem_2 hu]
  rfl

theorem of_matrix_det_lem_9 (S : aux_sym_10109 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α))
    (M : Matrix σ σ (ZMod (p ^ n))) (hM : IsUnit M.det) {F₁ F₂ : aux_sym_1797 → σ → ZMod (p ^ n)}
    (h : AuxNs2909 fun o => (F₁ o, F₂ o)) :
    Cone.aux_decl_413 S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.aux_decl_413 S n A (fun o => M *ᵥ F₂ o) =
      Cone.aux_decl_413 S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.aux_decl_413 S n A (fun o => M *ᵥ (F₁ o + F₂ o)) := by
  rw [eq_of_zmod_nnreal_lem_59 S hA (of_matrix_det_lem_27 h M hM)]
  simp only [Matrix.mulVec_add]

theorem of_zmod_lem_99 {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)
    (a : Φ → aux_decl_584 r) (ha : ∀ φ, auxDef_3059 n (a φ)) {E₁ E₂ : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (h : AuxNs2909 fun o => (E₁ o, E₂ o)) (v : AuxNs269) :
    aux_sym_86.aux_sym_8110 (w := w) P n a E₁ v ⊞₂ aux_sym_86.aux_sym_8110 (w := w) P n a E₂ v =
      aux_sym_86.aux_sym_8110 (w := w) P n a E₁ v ⊞₂ aux_sym_86.aux_sym_8110 (w := w) P n a (fun o => E₁ o + E₂ o) v := by
  unfold aux_sym_86.aux_sym_8110
  split_ifs with h7
  · have h₁ : AuxNs2909 E₁ := aux_sym_1069.aux_sym_9113 h
    have h₂ : AuxNs2909 E₂ := aux_sym_1069.aux_sym_10511 h
    have h₃ : AuxNs2909 fun o => E₁ o + E₂ o := aux_sym_1069.aux_sym_10511 (of_zmod_lem_177 h)
    cases v with
    | none =>
      simp only [zmodDef_159, zmodDef_173]
      rw [finset_of_zmod_lem_4 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₁,
        finset_of_zmod_lem_4 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₂,
        finset_of_zmod_lem_4 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₃]
      have hA : ∀ q : Φ × Fin (r + 1), AuxNs5949 n ((a q.1 ∘ Fin.rev) q.2) := fun q => ha q.1 _
      have t1 := eq_of_zmod_nnreal_lem_59 (w.sys P h7) hA h
      exact t1
    | some u =>
      simp only [zmodDef_159, zmodDef_34]
      set M := (matrixDef_61 Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) with h_step_20107
      have hM : IsUnit M.det := by rw [h_step_20107, det_zmod_eq_lem_5]; exact isUnit_one
      have key : ∀ E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n),
          (fun φ => Cone.aux_decl_413 (w.sys P h7) n (a φ) fun o => aux_sym_8814 (u : ZMod ((P : ℕ) ^ n)) fun l => E o (φ, l)) =
            fun φ => Cone.aux_decl_413 (w.sys P h7) n (a φ) fun o l => (M *ᵥ E o) (φ, l) := by
        intro E
        funext φ
        congr 1
        funext o l
        rw [h_step_20107, zmod_eq_lem_5]
      have hu : ∀ {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, AuxNs2909 E → AuxNs2909 fun o => M *ᵥ E o :=
        fun hE => aux_sym_1069.aux_lem_17925 hE
          { toFun := fun z => M *ᵥ z
            invFun := fun z => M⁻¹ *ᵥ z
            left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
            right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }
      have hb : ∀ φ i, AuxNs5949 n (a φ i) := fun φ i => ha φ i
      rw [key, key, key, finset_of_zmod_lem_4 _ a hb (hu h₁), finset_of_zmod_lem_4 _ a hb (hu h₂), finset_of_zmod_lem_4 _ a hb (hu h₃)]
      have hA : ∀ q : Φ × Fin (r + 1), AuxNs5949 n (a q.1 q.2) := fun q => ha q.1 q.2
      have t1 := of_matrix_det_lem_9 (w.sys P h7) hA M hM h
      exact t1
  · rfl

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682.AuxNs802

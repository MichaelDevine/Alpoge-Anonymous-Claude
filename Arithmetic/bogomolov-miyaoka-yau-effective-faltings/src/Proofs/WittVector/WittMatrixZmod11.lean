import Proofs.Matrix.MatrixZmodPrime8

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs1200

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem aux_lem_15481 {A : Type} (t : AuxNs265 p) {w : Matrix Bool A (AuxNs265 p)} (hw : AuxNs564 w) :
    AuxNs564 (matrixDef_12 t w) := by
  unfold AuxNs564 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrixDef_12 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrixDef_12, matrixDef_287, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have aux_sym_3958 := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := aux_sym_3958 false
  have h1 := aux_sym_3958 true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem aux_le_lem_5172 {n : ℕ} (j : Fin n) (l : ℕ) :
    aux_sym_5807 (fun i => nnrealDef_161 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold aux_sym_5807 nnrealDef_161
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem aux_le_lem_4176 {n : ℕ} (j : Fin n) (l : ℕ) :
    aux_sym_5807 (fun i => nnrealDef_161 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold aux_sym_5807 nnrealDef_161
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have aux_sym_8036 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [aux_sym_8036]

theorem aux_lem_13554 {n : ℕ} (j : Fin n) :
    aux_sym_437 (fun i => nnrealDef_161 j (false, i)) fun i => nnrealDef_161 j (true, i) := by
  intro l
  rw [aux_le_lem_5172, aux_le_lem_5172, aux_le_lem_4176]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem aux_eq_lem_11295 {n : ℕ} (j : Fin n) (κ : ℝ) :
    AuxNs1028.aux_sym_127 n κ (fun i => nnrealDef_161 j (false, i)) - AuxNs1028.aux_sym_127 n κ (fun i => nnrealDef_161 j (true, i)) = κ := by
  have hX : AuxNs1028.aux_sym_127 n κ (fun i => nnrealDef_161 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold AuxNs1028.aux_sym_127 nnrealDef_161
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : AuxNs1028.aux_sym_127 n κ (fun i => nnrealDef_161 j (true, i)) = (j : ℕ) * κ := by
    unfold AuxNs1028.aux_sym_127 nnrealDef_161
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have aux_sym_8036 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [aux_sym_8036]
  rw [hX, hY]; ring

theorem eq_of_matrix_zmod_lem_44 {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}
    (hR : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    {w w' : Matrix Bool A (AuxNs265 p)} (j : Fin n) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w) (hw' : AuxNs564 w') :
    aux_sym_2804 (ξ Z w (nnrealDef_161 j)) = aux_sym_2804 (ξ Z w' (nnrealDef_161 j)) := by
  have h := hR.gram Z w (nnrealDef_161 j) (nnrealDef_161 j) aux_sym_5944 hw
  have h' := hR.gram Z w' (nnrealDef_161 j) (nnrealDef_161 j) aux_sym_5944 hw'
  rw [AuxNs3948.aux_sym_2604] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (AuxNs3948.aux_sym_6881 _) (AuxNs3948.aux_sym_6881 _) two_ne_zero).1 h

theorem dist_eq_of_nnreal_lem_10 {X : Type*} [MetricSpace X] [aux_sym_10020 X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * aux_sym_2804 x := by
  have h := aux_sym_10020.dist_nnreal_fld c 1 x
  rw [one_smul] at h
  rw [h, aux_sym_10020.aux_sym_2804, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end AuxNs1200

open AuxNs1200 in
theorem aux_lem_6135 : AuxNs1200 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s aux_sym_5944 hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (nnrealDef_161 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j)) s aux_sym_5944 hw inj
    (fun _ => aux_lem_13554 j) hN hs
  have aux_sym_3599 : ∀ t : AuxNs265 p, aux_sym_2804 (ξ Z (matrixDef_12 t w) (nnrealDef_161 j)) = aux_sym_2804 (ξ Z w (nnrealDef_161 j)) :=
    fun t => eq_of_matrix_zmod_lem_44 hR Z j aux_sym_5944 (aux_lem_15481 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, aux_eq_lem_11295]
  change _ = ∑ v, aux_sym_2804 (ξ Z w (nnrealDef_161 j)) * (aux_sym_2804 (ξ Z w (nnrealDef_161 j)) -
    dist (c v • ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j)) (ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j))) - κ
  simp only [dist_eq_of_nnreal_lem_10 (hc _), aux_sym_3599, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

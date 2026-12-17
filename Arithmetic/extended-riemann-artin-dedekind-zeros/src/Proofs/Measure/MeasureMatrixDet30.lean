module
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasureZmodPrime107
public import Proofs.Measure.MeasureIntegralZmod12
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Finset.NnrealFinset20
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1417
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

theorem det_of_matrix_lem_19 {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular OrderDual.toDual) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem det_of_matrix_lem_21 {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular id) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isUpperTriangular h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem of_matrix_det_lem_47 {F : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hF : AuxNs2909 F)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hC : IsUnit C.det) :
    AuxNs2909 fun ω => C *ᵥ F ω := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => C *ᵥ x
      invFun := fun x => C⁻¹ *ᵥ x
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
  exact hF.comp (aux_lem_18682 e)

theorem of_zmod_lem_102 {F : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    AuxNs2909 fun ω => F ω ∘ Fin.rev := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => x ∘ Fin.rev
      invFun := fun x => x ∘ Fin.rev
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  exact hF.comp (aux_lem_18682 e)

theorem aux_lem_25377 {F : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hF : AuxNs2909 F) (α : Fin (r + 1)) :
    AuxNs2909 fun ω => F ω α :=
  ((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 α

theorem of_zmod_lem_269 {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (s : ZMod (p ^ n)) :
    AuxNs2909 fun ω => aux_sym_8814 s (Z ω) :=
  of_matrix_det_lem_47 aux_sym_5944 (by rw [det_eq_lem_36]; exact isUnit_one)

theorem eq_of_zmod_lem_145 {a : aux_decl_584 r} (ha : auxDef_3059 n a) {Y : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (hY : AuxNs2909 Y) :
    aux_sym_9833.Cone.aux_decl_413 S n a Y = aux_sym_9833.Cone.aux_decl_413 S n (a ∘ Fin.rev) fun ω => Y ω ∘ Fin.rev := by
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun α ω => Y ω α) hY
  unfold aux_sym_9833.Cone.aux_decl_413
  conv_lhs => rw [← Finset.map_univ_equiv Fin.revPerm]
  rw [h_step_50765.eq_of_finset_lem_98 _ fun i _ => hmem _ _ (aux_sym_9833.Cone.aux_sym_6999 S (ha _))]
  rfl

theorem aux_eq_lem_6598 {R : Type*} [CommRing R] {α γ : Fin (r + 1)} (h : α ≠ γ) (x : R)
    (v : Fin (r + 1) → R) : transvection α γ x *ᵥ v = Function.update v α (v α + x * v γ) := by
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  ext k
  by_cases hk : k = α
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

omit [Fact p.Prime] in
theorem aux_le_lem_2876 {a : aux_decl_584 r} (aux_sym_8343 : AuxNs3837 p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ aux_decl_165 p, a m k μ ≤ a j k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a m k μ = a i.succ k μ := by rw [h1]
      _ ≤ a i.castSucc k μ := aux_sym_8343 i k μ hμ
      _ ≤ a j k μ := ih h2 (by simp [i]; omega) μ hμ

omit [Fact p.Prime] in
theorem aux_lem_6454 {a : aux_decl_584 r} (aux_sym_8343 : AuxNs3837 p a) : auxDef_11061 p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact aux_sym_8343 (Fin.rev i) j μ hμ

omit [Fact p.Prime] in
theorem aux_lem_23014 {a : aux_decl_584 r} (hra : auxDef_11061 p a) : AuxNs3837 p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact hra (Fin.rev i) j μ hμ

theorem zmod_finset_mem_lem {a : aux_decl_584 r} (ha : auxDef_3059 n a) (α : Fin (r + 1)) (β : (ZMod (p ^ n))ˣ)
    (c : Fin (r + 1) → ZMod (p ^ n)) (h_step_45747 : c α = 0)
    (hc : ∀ γ, c γ ≠ 0 → ∀ m, ∀ μ ∈ aux_decl_165 p, a α m μ ≤ a γ m μ) :
    ∀ (s : Finset (Fin (r + 1))) (G : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)), AuxNs2909 G →
      aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => Function.update (G ω) α (β * G ω α + ∑ γ ∈ s, c γ * G ω γ)) =
        aux_sym_9833.Cone.aux_decl_413 S n a G := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro G hG
    simp only [Finset.sum_empty, add_zero]
    unfold aux_sym_9833.Cone.aux_decl_413
    refine aux_eq_lem_11186 fun j _ => ?_
    by_cases hj : j = α
    · subst hj
      simp only [Function.update_self]
      exact aux_sym_9833.Cone.eq_of_zmod_lem_334 S (ha j) β (aux_lem_25377 hG j)
    · simp only [Function.update_of_ne hj]
  | insert γ s hγs ih =>
    intro G hG
    simp only [Finset.sum_insert hγs]
    by_cases h_step_34663 : c γ = 0
    · simp only [h_step_34663, zero_mul, zero_add]
      exact ih G hG
    have hαγ : α ≠ γ := fun h => h_step_34663 (h ▸ h_step_45747)
    set χ : ZMod (p ^ n) := (↑β⁻¹ : ZMod (p ^ n)) * c γ with hχ
    have hG' : AuxNs2909 fun ω => Function.update (G ω) α (G ω α + χ * G ω γ) := by
      have := of_matrix_det_lem_47 hG (C := transvection α γ χ) (by rw [show (transvection α γ χ).det = 1 from Matrix.det_transvection_of_ne α γ hαγ χ]; exact isUnit_one)
      simpa only [aux_eq_lem_6598 hαγ] using this
    have h_step_45126 := aux_sym_9833.Cone.zmod_lem_109 S ha hαγ 0 (fun m μ hμ => by simpa using hc γ h_step_34663 m μ hμ) 1 χ hG
    simp only [Units.val_one, one_mul, Fin.val_zero, pow_zero] at h_step_45126
    rw [← h_step_45126, ← ih _ hG']
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self]
    congr 1
    have hs : ∑ j ∈ s, c j * Function.update (G ω) α (G ω α + χ * G ω γ) j = ∑ j ∈ s, c j * G ω j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = α
      · subst hj
        simp [h_step_45747]
      · rw [Function.update_of_ne hj]
    rw [hs, hχ, mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, add_assoc]

def matrixZmodDef (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i => if k ≤ (i : ℕ) then T i else (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) i

omit [Fact p.Prime] in
theorem le_of_matrix_zmod_lem_2 (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ)
    (v : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    (matrixZmodDef T k *ᵥ v) i = if k ≤ (i : ℕ) then (T *ᵥ v) i else v i := by
  by_cases hk : k ≤ (i : ℕ)
  · simp only [Matrix.mulVec, matrixZmodDef, Matrix.of_apply, if_pos hk]
  · simp only [Matrix.mulVec, matrixZmodDef, Matrix.of_apply, if_neg hk]
    exact congrFun (Matrix.one_mulVec v) i

omit [Fact p.Prime] in
theorem det_of_matrix_zmod_lem_2 {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))}
    (hT : T.BlockTriangular OrderDual.toDual) (h_step_73 : ∀ i, IsUnit (T i i)) (k : ℕ) :
    IsUnit (matrixZmodDef T k).det := by
  refine det_of_matrix_lem_19 (fun i j hij => ?_) fun i => ?_
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [matrixZmodDef, Matrix.of_apply, if_pos hk]
      exact hT hij
    · simp only [matrixZmodDef, Matrix.of_apply, if_neg hk]
      exact Matrix.one_apply_ne fun h => by subst h; exact lt_irrefl _ hij
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [matrixZmodDef, Matrix.of_apply, if_pos hk]
      exact h_step_73 i
    · simp only [matrixZmodDef, Matrix.of_apply, if_neg hk, Matrix.one_apply_eq]
      exact isUnit_one

end aux_sym_10207.AuxNs829.AuxNs1417

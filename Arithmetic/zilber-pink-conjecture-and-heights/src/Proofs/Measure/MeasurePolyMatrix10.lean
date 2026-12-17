module
public import Proofs.Measure.MeasurePolyMatrixLt2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}
open AuxStruct26 AuxStruct26.Sub

section AuxNs2019
variable {u : Matrix (Fin 2) (Fin 2) K}

private def aux_sym_161 (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (polyMatrixDef_9 u 0 ^ (j : ℕ) * polyMatrixDef_9 u 1 ^ (e - 1 - j)).coeff i

private theorem coeff_le_lem_42 (hu : u 0 1 = 0) (i j n : ℕ) : (polyMatrixDef_9 u 0 ^ j * polyMatrixDef_9 u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (polyMatrixDef_9 u 1 ^ n).coeff (i - j) else 0 := by
  rw [show polyMatrixDef_9 u 0 ^ j = C (u 0 0 ^ j) * X ^ j by simp [polyMatrixDef_9, hu, mul_pow], mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem aux_lem_10940 (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * matrixDef_277 u e = aux_sym_161 u q e * trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc, boole_mul, mul_boole]
  rw [Finset.sum_eq_single ⟨i, i.2.trans_le h⟩ (by grind) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (by grind) (by simp)]
    simp [matrixDef_277, aux_sym_161]
  · rw [Finset.sum_eq_zero (by grind)]
    simp only [matrixDef_277, coeff_le_lem_42 hu, ite_eq_right_iff]
    omega

private theorem det_ne_zero_lem_37 (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (aux_sym_161 u q e).det ≠ 0 := by
  obtain ⟨h_step_44196, h_step_11541⟩ : u 0 0 ≠ 0 ∧ u 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, hu] using hd
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    simp [aux_sym_161, coeff_le_lem_42 hu, coeff_zero_eq_eval_zero]
    simp [polyMatrixDef_9, h_step_44196, h_step_11541]
  · intro i j hij
    simp only [aux_sym_161, coeff_le_lem_42 hu, ite_eq_right_iff]
    exact fun h' => absurd h' (not_le.2 hij)

private theorem aux_le_lem_10296 (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (aux_sym_3244 fun i : Fin q => X i).map (aux_sym_161 u q e) ≤ aux_sym_3244 fun i : Fin q => X i := by
  refine AuxStruct26.Sub.aux_iff_lem_16.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [aux_iff_lem_857] at hx ⊢
  intro i
  simp only [aux_sym_9294, ← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : (k : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hk (hx k))
  · simp [aux_sym_161, coeff_le_lem_42 hu, hk]
    exact Submodule.zero_mem _

private theorem le_of_matrix_det_lem_14 (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.matrixDef_212 (u * g) q X ≤ 𝔟.matrixDef_212 g q X := by
  classical
  have h_step_2567 : (u * g).det ≠ 0 := by simp [hd, hg]
  set D : M.Sub (Fin q) := aux_sym_3244 fun i : Fin q => X i
  set A : ℕ → M.Sub (Fin q) := fun e => ((𝔟.b e).aux_sym_254 (matrixDef_277 (u * g) e)).map (trunc K q e)
  have hA : Monotone A := 𝔟.aux_mono_lem_112 h_step_2567 q
  set F : ℕ → M.Sub (Fin q) := fun e => D ⊓ A e
  have hF : Monotone F := fun a b h => inf_le_inf_left D (hA h)
  have aux_sym_7917 : ∀ e, aux_sym_3844.aux_sym_6360 (F e) ≤ 𝔟.matrixDef_212 g q X := fun e => by
    refine (aux_sym_3844.aux_sym_4351.monotone (hF (Nat.le_add_right e q))).trans ?_
    rw [← aux_sym_3844.eq_of_matrix_lem_640 (AuxStruct26.Sub.eq_of_matrix_lem_11 (Matrix.nonsing_inv_mul _ (det_ne_zero_lem_37 hu hd q (e + q)).isUnit))]
    refine aux_sym_3844.aux_sym_4351.monotone ((AuxStruct26.Sub.le_of_matrix_lem_2 _ _ _).trans ?_)
    refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans (aux_le_lem_10296 hu q _ hX))
    simp only [A, AuxStruct26.Sub.aux_eq_lem_195, eq_of_matrix_lem_552, ← AuxStruct26.Sub.aux_eq_lem_255]
    rw [← aux_lem_10940 hu (Nat.le_add_left q e), ← AuxStruct26.Sub.aux_eq_lem_195]
    exact (AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.le_of_matrix_lem_3 _ _)).trans (le_iSup_of_le (e + q) le_rfl)
  obtain ⟨b, hb, hlim⟩ := aux_sym_3844.tendsto_nhds_le_lem_26 F hF ⟨_, Set.forall_mem_range.2 aux_sym_7917⟩
  rw [AuxNs4727.matrixDef_212, inf_comm]
  erw [aux_sym_7861.i_sup_eq_lem_11 hA.directed_le D]
  exact (aux_sym_3844.aux_sym_4351.monotone (iSup_le hb)).trans (le_of_tendsto' hlim aux_sym_7917)

private theorem le_of_matrix_det_lem_12 (𝔟 : AuxNs4727 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrixDef_212 g' q X ≤ 𝔟.matrixDef_212 g q X := by
  have hgu : IsUnit g.det := hg.isUnit
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    simp only [Matrix.mul_apply, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv g hgu]; simp
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hgu] using le_of_matrix_det_lem_14 𝔟 hg hu (by simp [hg, hg']) q hX

theorem AuxNs4727.eq_of_matrix_det_lem_78 (𝔟 : AuxNs4727 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrixDef_212 g' q X = 𝔟.matrixDef_212 g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1] at hg'
  refine le_antisymm (le_of_matrix_det_lem_12 𝔟 hg hg' h q hX) (le_of_matrix_det_lem_12 𝔟 hg' hg (a := a⁻¹) ?_ q hX)
  simp [h, smul_smul, ha]
end AuxNs2019

theorem aux_eq_lem_15231 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (aux_sym_3244 A) = aux_sym_3244 (M := N) fun j => φ.app Unit (A j) := by
  simp only [aux_sym_3244, ← Finset.inf_univ_eq_iInf, AuxStruct26.Hom.eq_of_finset_lem_359]
  congr 1; funext j; exact φ.matrix_fld_24 _ _

theorem AuxNs4727.eq_of_matrix_lem_649 (𝔟 : AuxNs4727 M) {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).matrixDef_212 g q (fun i => φ.app Unit (X i)) = 𝔟.matrixDef_212 g q X := by
  simp only [AuxNs4727.matrixDef_212, AuxNs4727.eq_of_matrix_lem_504 𝔟 φ hφ, ← aux_eq_lem_15231 φ fun i : Fin q => X i, ← AuxStruct26.Hom.aux_eq_lem_2067]
  exact aux_eq_lem_8930 φ hφ _ _

private theorem aux_lt_lem_1115 {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m := by
  nlinarith [j.2, r.2]

private theorem aux_iff_lem_685 {p m : ℕ} (a : AuxStruct302 M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, aux_lt_lem_1115 j r⟩) ∈ (a m).1 := by
  simp only [AuxStruct302.pull, aux_sym_3844.i_inf_iff_lem_3, AuxStruct26.Sub.iff_of_matrix_lem]
  refine forall_congr' fun r => ?_
  have hn : (p * m + p - 1 - r) / p = m := by
    exact Nat.div_eq_of_lt_le (by grind) (by grind)
  have hact : aux_sym_47 M.W (aux_sym_357 K p r (p * m)) x =
      (fun j : Fin m => x ⟨p * j + r, aux_lt_lem_1115 j r⟩) ∘ Fin.cast hn := by
    funext j
    rw [aux_sym_9294, Finset.sum_eq_single ⟨p * (Fin.cast hn j) + r, aux_lt_lem_1115 _ r⟩]
    · simp [aux_sym_357]
    · intro i _ hi
      simp only [aux_sym_357, ite_smul, one_smul, zero_smul, ite_eq_right_iff]
      grind
    · simp
  rw [hact]
  clear hact
  generalize (p * m + p - 1 - r) / p = n at hn ⊢
  subst hn
  rfl

theorem AuxNs4727.sum_lem_127 (𝔟 : AuxNs4727 M) (Λ : AuxNs1460 K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).matrixDef_212 (aux_sym_439 s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.matrixDef_212 (aux_sym_439 (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  set q := Λ.q
  set J := 𝔟.aux_sym_3864 (aux_sym_439 (Λ.up 1 s))
  let e : Fin m × Fin q ≃ Fin (q * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m q))
  have he : ∀ y : Fin m × Fin q, ((e y : Fin (q * m)) : ℕ) = q * y.1 + y.2 := fun y => by
    simp [e, finProdFinEquiv_apply_val, add_comm]
  have hS : AuxStruct26.Sub.aux_sym_254 (aux_sym_10991 K e.symm) (AuxStruct302.pull q J (q * m) ⊓ aux_sym_3244 fun i : Fin (q * m) => X i) =
      AuxStruct26.Sub.aux_decl_151 fun r : Fin q => J m ⊓ aux_sym_3244 fun j : Fin m => X (q * j + r) := by
    ext y
    simp only [AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.aux_sym_46, aux_iff_lem_685, aux_iff_lem_857,
      Function.comp_apply]
    have hy : ∀ (j : Fin m) (r : Fin q) (h), y (e.symm ⟨q * j + r, h⟩) = y (j, r) := fun j r h => by
      congr 1; rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [he])
    simp only [hy]
    rw [forall_and, ← e.forall_congr_right]
    simp [he, forall_comm (α := Fin m)]
  simp only [AuxNs4727.matrixDef_212, AuxNs4727.aux_eq_lem_2784]
  rw [← aux_sym_3844.aux_eq_lem_7229 e.symm, hS, aux_sym_3844.sum_eq_lem_443]

end aux_sym_10033
end aux_sym_4249

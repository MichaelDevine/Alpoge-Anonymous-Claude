module

public import Proofs.Measure.MeasurePolyMatrixLt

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
  rw [polyMatrixDef_9, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]

private theorem aux_lem_10940 (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * matrixDef_277 u e = aux_sym_161 u q e * trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, matrixDef_277, aux_sym_161]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e' : (k : ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [matrixDef_277, coeff_le_lem_42 hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]

private theorem det_ne_zero_lem_37 (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (aux_sym_161 u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [aux_sym_161, coeff_le_lem_42 hu, ite_eq_right (not_le.2 (show (i : ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [aux_sym_161, coeff_le_lem_42 hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [polyMatrixDef_9] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩

private theorem aux_le_lem_10296 (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (aux_sym_3244 fun i : Fin q => X i).map (aux_sym_161 u q e) ≤ aux_sym_3244 fun i : Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_857 _ _).2 fun i => ?_
  have sum : (fun _ : Unit => aux_sym_47 M.W (aux_sym_161 u q e) x i) = ∑ j, aux_sym_161 u q e i j • fun _ : Unit => x j := by
    funext _
    simp [aux_sym_9294]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : (j : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((aux_iff_lem_857 _ _).1 hx j))
  · rw [aux_sym_161, coeff_le_lem_42 hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _

private theorem le_of_matrix_det_lem_14 (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.matrixDef_212 (u * g) q X ≤ 𝔟.matrixDef_212 g q X := by
  have hg' : (u * g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.aux_mono_lem_112 hg' q
  rw [AuxNs4727.matrixDef_212, inf_comm, AuxNs4727.aux_sym_3864, aux_sym_7861.i_sup_eq_lem_11 mono.directed_le]
  refine (aux_sym_7861.i_sup_lem_6 (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (AuxStruct315.aux_sym_5520 (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker : AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (aux_sym_161 u q (max e q)) ⊥ = ⊥ :=
    eq_of_matrix_lem_11 (Matrix.nonsing_inv_mul _ (det_ne_zero_lem_37 hu hd q _).isUnit)
  rw [aux_sym_3844.aux_eq_lem_4150, ← aux_sym_3844.eq_of_matrix_lem_640 ker, AuxNs4727.matrixDef_212, inf_comm (𝔟.aux_sym_3864 g q)]
  refine AuxStruct315.aux_sym_5520 ((le_of_matrix_lem_2 _ _ _).trans (inf_le_inf (aux_le_lem_10296 hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.aux_eq_lem_195, ← aux_lem_10940 hu (le_max_right e q), ← Sub.aux_eq_lem_195, eq_of_matrix_lem_552, ← Sub.aux_eq_lem_255]
  exact Sub.aux_lem_91 _ (le_of_matrix_lem_3 _ _)

private theorem le_of_matrix_det_lem_12 (𝔟 : AuxNs4727 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrixDef_212 g' q X ≤ 𝔟.matrixDef_212 g q X := by
  have e : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd : (g' * g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact le_of_matrix_det_lem_14 𝔟 hg hu hd q hX

theorem AuxNs4727.eq_of_matrix_det_lem_78 (𝔟 : AuxNs4727 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrixDef_212 g' q X = 𝔟.matrixDef_212 g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (le_of_matrix_det_lem_12 𝔟 hg hg' h q hX)
    (le_of_matrix_det_lem_12 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end AuxNs2019

theorem aux_eq_lem_15231 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (aux_sym_3244 A) = aux_sym_3244 (M := N) fun j => φ.app Unit (A j) := by
  simp only [aux_sym_3244, ← Finset.inf_univ_eq_iInf, φ.eq_of_finset_lem_359]
  exact congrArg _ (funext fun j => φ.matrix_fld_24 _ _)

theorem AuxNs4727.eq_of_matrix_lem_649 (𝔟 : AuxNs4727 M) {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).matrixDef_212 g q (fun i => φ.app Unit (X i)) = 𝔟.matrixDef_212 g q X := by
  rw [AuxNs4727.matrixDef_212, AuxNs4727.matrixDef_212, 𝔟.eq_of_matrix_lem_504 φ hφ, ← aux_eq_lem_15231 φ fun i : Fin q => X i, ← φ.aux_eq_lem_2067, aux_eq_lem_8930 φ hφ]

private theorem aux_lt_lem_1115 {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)

private theorem aux_iff_lem_685 {p m : ℕ} (a : AuxStruct302 M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, aux_lt_lem_1115 j r⟩) ∈ (a m).1 := by
  rw [AuxStruct302.pull, aux_sym_3844.i_inf_iff_lem_3]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (aux_sym_47 M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, aux_lt_lem_1115 j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [eq_of_matrix_lem_220 (fun j => ⟨p * j + r, aux_lt_lem_1115 j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

theorem AuxNs4727.sum_lem_127 (𝔟 : AuxNs4727 M) (Λ : AuxNs1460 K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).matrixDef_212 (aux_sym_439 s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.matrixDef_212 (aux_sym_439 (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, aux_lt_lem_1115 j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [AuxNs4727.matrixDef_212]
  rw [← aux_sym_3844.sum_eq_lem_443, ← aux_sym_3844.aux_eq_lem_7229 e, 𝔟.aux_eq_lem_2784]
  congr 1
  refine aux_eq_lem_16641 fun x => ?_
  rw [aux_iff_lem_777, Sub.aux_sym_46]
  simp only [Sub.aux_iff_lem_49, aux_iff_lem_685, aux_iff_lem_857, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, aux_lt_lem_1115 j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

end aux_sym_10033
end aux_sym_4249

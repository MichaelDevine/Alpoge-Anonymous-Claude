module

public import Proofs.Measure.MeasurePolyMatrixEq3
public import Proofs.Polynomial.PolyMatrixDetLt
import Proofs.Polynomial.PolyMatrixDetEq8

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs231
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

theorem eq_of_poly_lem_283 (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n + 1 + j) j, show n + (j + 1) = n + 1 + j by ring, Nat.cast_add]
    ring

theorem of_poly_lem_91 (α β : K) (j : ℕ) (f : K[X]) : hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, eq_of_poly_lem_283,
    smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem of_poly_lem_221 (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, of_poly_lem_91, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j + 1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)

def polyLinearMapFinsetDef_3 (D : AuxStruct29 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, polyMatrixDef_9 (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem finset_prod_eq_of_poly_lem_2 (D : AuxStruct29 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    polyLinearMapFinsetDef_3 D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, polyMatrixDef_9 (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem lt_of_poly_lem_4 (D : AuxStruct29 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    (polyLinearMapFinsetDef_3 D v₀ j f).degree < (e + j * (k - 2) : ℕ) := lt_of_poly_lem_2 fun aux_sym_8036 => by
  have h₀ : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul aux_sym_8036
  have h₁ : j ≤ f.natDegree := not_lt.1 fun h => h₀ (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h₂ : f.natDegree < e := (natDegree_lt_iff_degree_lt (by rintro rfl; simp at h₀)).2 hf
  have h₃ : (∏ v ∈ Finset.univ.erase v₀, polyMatrixDef_9 (D.g v) 0).natDegree ≤ k - 2 + 1 := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => poly_le_of_matrix_lem_2 _ 0).trans ?_)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₄ := natDegree_pow_le_of_le j h₃
  have h₅ := natDegree_hasseDeriv_le f j
  refine natDegree_mul_le.trans_lt ?_
  rw [mul_add] at h₄
  omega

section Normal
variable (D : AuxStruct29 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem aux_le_lem_9001 (j e : ℕ) :
    (D.aux_decl_973 e).map (polyMatrixLinearMapDef (polyLinearMapFinsetDef_3 D v₀ j) e (e + j * (k - 2))) ≤ D.aux_decl_973 (e + j * (k - 2)) := by
  rw [i_inf_eq_lem_16, i_inf_eq_lem_16]
  refine le_iInf fun v => (AuxStruct26.Sub.aux_lem_91 _ (iInf_le _ v)).trans (le_of_poly_matrix_lem_2 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_)
  rcases eq_or_ne v v₀ with rfl | aux_sym_6589
  · refine ⟨polyLinearMapFinsetDef_3 D v j (polyMatrixDef_9 (D.g v) 1 ^ (e - 1 - i)),
      (lt_of_poly_lem_4 D hk v j (lt_of_matrix_lem_9 _ hi)).trans_le (Nat.cast_le.2 (by simp only [id]; omega)), ?_⟩
    rw [aux_decl_33, polyMatrixDef_9, h₀, C_0, zero_mul, zero_add, ← C_pow, id, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, C_pow]
  · have ha : D.g v 0 0 ≠ 0 := fun h => D.aux_sym_6434 aux_sym_6589 (by rw [h, h₀, zero_mul, mul_zero])
    obtain ⟨f, hf⟩ : polyMatrixDef_9 (D.g v) 0 ^ i ∣ polyLinearMapFinsetDef_3 D v₀ j (aux_decl_33 (D.g v) e i) :=
      (of_poly_lem_221 _ _ i j _).trans (mul_dvd_mul_right
        (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨aux_sym_6589, Finset.mem_univ v⟩)) j) _)
    refine ⟨f, lt_of_poly_lem_2 fun aux_sym_8036 => ?_, hf⟩
    have deg : (polyMatrixDef_9 (D.g v) 0).natDegree = 1 := natDegree_linear ha
    have hl : polyMatrixDef_9 (D.g v) 0 ^ i ≠ 0 := pow_ne_zero i (by rintro h; simp [h] at deg)
    have := (natDegree_lt_iff_degree_lt (hf ▸ mul_ne_zero hl aux_sym_8036)).2 (lt_of_poly_lem_4 D hk v₀ j (lt_of_matrix_lem_6 (D.g v) hi))
    rw [hf, natDegree_mul hl aux_sym_8036, natDegree_pow, deg] at this
    simp only [id]
    omega

theorem aux_le_lem_5238 (hoff : D.aux_sym_10349 (0, 1)) (e : ℕ) :
    D.aux_decl_973 e ≤ aux_sym_3244 fun j : Fin e => (D.aux_decl_973 (e + j * (k - 2))).map (aux_sym_8762 (0, 1) _) := by
  intro x hx
  refine (aux_iff_lem_857 _ _).2 fun j => ?_
  have hc : (∏ v ∈ Finset.univ.erase v₀, D.g v 0 1) ^ (j : ℕ) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [AuxStruct29.aux_sym_378] using hoff.2 v)
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  refine (Submodule.smul_mem_iff _ hc).1 ⟨_, aux_le_lem_9001 D hk h₀ j e ⟨x, hx, rfl⟩, funext fun _ => ?_⟩
  rw [aux_sym_9294, Finset.sum_eq_single ⟨0, hpos⟩ (fun r _ h => ?_) (by simp), aux_sym_9294,
    Finset.sum_eq_single j (fun i _ h => ?_) (by simp)]
  · rw [polyMatrixLinearMapDef, finset_prod_eq_of_poly_lem_2, mul_coeff_zero, hasseDeriv_coeff, coeff_zero_eq_eval_zero]
    simp [aux_sym_8762, eval_prod, polyMatrixDef_9]
  · simp [polyMatrixLinearMapDef, finset_prod_eq_of_poly_lem_2, hasseDeriv_coeff, coeff_X_pow, Fin.val_inj, h.symm]
  · have : (r : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [aux_sym_8762, this]
end Normal

theorem le_of_matrix_det_lem_29 (D : AuxStruct29 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e') (h : D.aux_decl_973 e ≤ aux_sym_3244 fun j : Fin e => A j) :
    D.aux_decl_813 e e' ≤ aux_sym_140 g A e' := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  refine iSup_le fun i => (AuxStruct26.Sub.aux_lem_91 _ (h.trans_eq (aux_eq_lem_9544 A e).symm)).trans ?_
  refine le_of_poly_matrix_lem_2 1 hg (LinearMap.mulLeft K (X ^ (i : ℕ))) id (fun _ _ h => hA h) fun r hr =>
    ⟨((g 0 0)⁻¹ ^ r) • X ^ (i : ℕ), (degree_smul_le _ _).trans_lt (poly_lt_lem_14 ?_), ?_⟩
  · have := i.2
    simp only [id]
    omega
  · have : (C (g 0 0) : K[X]) ^ r * C (g 0 0)⁻¹ ^ r = 1 := by rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hc, C_1, one_pow]
    simp only [LinearMap.mulLeft_apply, aux_decl_33, polyMatrixDef_9, h₁, id, smul_eq_C_mul, C_pow]
    simp only [Matrix.one_apply_eq, C_1, one_mul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, C_0,
      add_zero, one_ne_zero, zero_mul, zero_add, one_pow, mul_one, mul_pow]
    linear_combination (-X ^ r * X ^ (i : ℕ)) * this

theorem le_of_matrix_det_lem_39 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {q e : ℕ} (h : q ≤ e) :
    (aux_sym_140 g A e).map (matrixDef_76 g q e) ≤ aux_sym_3244 fun j : Fin q => A j := by
  have : matrixDef_76 g q e * matrixDef_277 g e = trunc K q e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (det_ne_zero_of_matrix_lem_22 hg e).isUnit
  rw [aux_sym_140, AuxStruct26.Sub.aux_eq_lem_195, this]
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_857 _ _).2 fun j => ?_
  rw [aux_sym_9294, Finset.sum_eq_single (j.castLE h) (fun i _ h => ?_) (by simp)]
  · simpa [trunc] using (aux_iff_lem_857 _ _).1 hx (j.castLE h)
  · rw [trunc, ite_eq_right fun h' => h (Fin.ext h'.symm), zero_smul]

theorem aux_eq_lem_9060 (D : AuxStruct29 M k) {β : ℝ} (h : D.aux_sym_204 β ≠ 0) (n : ℕ) : D.aux_sym_204 (β - n) = D.aux_sym_204 β + n := by
  simp only [AuxStruct29.aux_sym_204, Int.ceil_sub_natCast] at h ⊢
  omega

variable [Infinite K]
theorem le_of_matrix_det_lem_21 (D : AuxStruct29 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0) (hoff : D.aux_sym_10349 (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) : (D.aux_sym_228.step β).aux_sym_3864 g q ≤
      aux_sym_3244 fun j : Fin q => (D.aux_sym_228.aux_sym_347 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  have h_step_18213 : D.aux_sym_10349 (aux_sym_1536 g) :=
    ⟨by simp [aux_sym_1536, hc], fun v => by simpa [AuxStruct29.aux_sym_378, aux_sym_1536, h₁, hc] using hoff.2 v⟩
  refine (D.eq_of_matrix_det_lem_49 hg h_step_18213 (D.aux_sym_204 β) q q le_rfl).ge.trans ?_
  rcases eq_or_ne (D.aux_sym_204 β) 0 with h | h
  · rw [h, AuxStruct26.Sub.iff_of_matrix_lem_7]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  have mono : Monotone fun j : ℕ => (D.aux_decl_973 (D.aux_sym_204 β + j * (k - 2))).map (aux_sym_8762 (0, 1) _) := fun i j h =>
    D.aux_mono_lem_71 hoff.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  refine (AuxStruct26.Sub.aux_lem_91 _ (le_of_matrix_det_lem_29 D hg h₁ mono (Nat.le_add_right _ q) (aux_le_lem_5238 D hk h₀ hoff _))).trans
    ((le_of_matrix_det_lem_39 hg _ (Nat.le_add_left q _)).trans (aux_le_lem_1151 fun j => ?_))
  rw [AuxStruct29.aux_eq_lem_9634, D.aux_eq_lem_3714 _ hoff, ← aux_eq_lem_9060 D h, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat]

theorem le_of_matrix_det_lem_42 (D : AuxStruct29 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.aux_sym_10349 (aux_sym_1536 g)) (β : ℝ) (q : ℕ) : (D.aux_sym_228.step β).aux_sym_3864 g q ≤
      aux_sym_3244 fun j : Fin q => (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  let v₀ : Fin k := ⟨0, by omega⟩
  let γ : Matrix (Fin 2) (Fin 2) K := !![D.g v₀ 0 1, -g 0 1; -D.g v₀ 0 0, g 0 0]
  have row : ∀ (a : Matrix (Fin 2) (Fin 2) K) j, (a * γ) 0 j = a 0 0 * γ 0 j + a 0 1 * γ 1 j := fun a j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    simp only [γ, Matrix.det_fin_two_of] at h
    simp only [AuxStruct29.aux_sym_378, aux_sym_1536]
    linear_combination h)
  have aux_sym_6434 : Pairwise fun v w => (D.g v * γ) 0 0 * (D.g w * γ) 0 1 ≠ (D.g v * γ) 0 1 * (D.g w * γ) 0 0 :=
    fun v w h e => D.aux_sym_6434 h (mul_right_cancel₀ hγ (by
      simp only [row] at e
      rw [Matrix.det_fin_two]
      linear_combination e))
  let E : AuxStruct29 M k := ⟨fun v => D.g v * γ, fun v => by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) hγ, aux_sym_6434,
    D.z, D.R, D.int⟩
  have fib : E.aux_sym_228.aux_sym_347 (0, 1) = D.aux_sym_228.aux_sym_347 (aux_sym_1536 g) := by
    rw [eq_of_matrix_det_lem_36 D E γ hγ (fun _ => rfl) rfl]
    simp [γ, aux_sym_1536]
  have aux_sym_3864 : (E.aux_sym_228.step β).aux_sym_3864 (g * γ) q = (D.aux_sym_228.step β).aux_sym_3864 g q := by
    rw [aux_eq_lem_14601 D E (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) (fun _ => rfl) rfl]
    exact AuxNs4727.eq_of_matrix_lem_812 _ _ g q
  rw [← fib, ← aux_sym_3864]
  refine le_of_matrix_det_lem_21 E hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩
    (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ) ?_ β q
  · simp [E, row, γ, mul_comm]
  · simpa [E, row, γ, AuxStruct29.aux_sym_378, aux_sym_1536] using hoff.2 v
  · simp [row, γ, mul_comm]

end AuxNs231
end aux_sym_10033
end aux_sym_4249

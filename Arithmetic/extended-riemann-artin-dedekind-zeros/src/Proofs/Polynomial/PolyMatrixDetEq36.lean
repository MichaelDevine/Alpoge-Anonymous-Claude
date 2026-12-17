module
public import Proofs.Measure.MeasurePolyMatrixEq16
public import Proofs.Polynomial.PolyMatrixDetLt5
import Proofs.Polynomial.PolyDetPrimeEq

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
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ h aux_sym_8036
    have ha : a ≠ 0 := by rintro rfl; simp_all [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [hasseDeriv_X (k := a + 1) (by omega), zero_mul]
  · simp

theorem of_poly_lem_91 (α β : K) (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_add, map_smul, map_smul,
      eq_of_poly_lem_283]
  simp only [smul_eq_C_mul]; ring

theorem of_poly_lem_221 (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    obtain ⟨a, ha⟩ := ih (j + 1)
    obtain ⟨b, hb⟩ := ih j
    rw [show (C α * X + C β) ^ (i + 1) * f = (C α * X + C β) * ((C α * X + C β) ^ i * f) by ring,
      of_poly_lem_91]
    generalize C α * X + C β = l at *
    exact ⟨a + C α * b, by linear_combination l * ha + l * C α * hb⟩

def polyLinearMapFinsetDef_3 (D : AuxStruct29 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, polyMatrixDef_9 (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem finset_prod_eq_of_poly_lem_2 (D : AuxStruct29 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    polyLinearMapFinsetDef_3 D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, polyMatrixDef_9 (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem lt_of_poly_lem_4 (D : AuxStruct29 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ}
    (hf : f.degree < e) :
    (polyLinearMapFinsetDef_3 D v₀ j f).degree < (e + j * (k - 2) : ℕ) := by
  rw [finset_prod_eq_of_poly_lem_2]
  set P := ∏ v ∈ Finset.univ.erase v₀, polyMatrixDef_9 (D.g v) 0
  refine lt_of_poly_lem_2 fun aux_sym_8036 => ?_
  have h1 : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul aux_sym_8036
  have h2 : j ≤ f.natDegree := not_lt.1 fun h => h1 (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h3 := (natDegree_lt_iff_degree_lt fun h => h1 (by simp [h])).2 hf
  have h5 : P.natDegree ≤ k - 1 := (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ 1 fun v _ => poly_le_of_matrix_lem_2 _ _).trans
        (by simp [Finset.card_erase_of_mem])
  have := (natDegree_mul_le (p := P ^ j)).trans
    (add_le_add (natDegree_pow_le_of_le j h5) (natDegree_hasseDeriv_le f j))
  have h_step_256 : j * (k - 1) = j * (k - 2) + j := by rw [← Nat.mul_succ]; congr; omega
  omega

section Normal
variable (D : AuxStruct29 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem aux_le_lem_9001 (j e : ℕ) :
    (D.aux_decl_973 e).map (polyMatrixLinearMapDef (polyLinearMapFinsetDef_3 D v₀ j) e (e + j * (k - 2))) ≤ D.aux_decl_973 (e + j * (k - 2)) := by
  rw [i_inf_eq_lem_16, i_inf_eq_lem_16]
  refine le_iInf fun v => (AuxStruct26.Sub.aux_lem_91 _ (iInf_le _ v)).trans ?_
  refine le_of_poly_matrix_lem_2 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_
  have hT := lt_of_poly_lem_4 D hk v₀ j (lt_of_matrix_lem_6 (D.g v) hi)
  by_cases aux_sym_6589 : v = v₀
  · subst aux_sym_6589
    have hc : D.g v 0 1 ≠ 0 := fun h => D.det v (by simp [Matrix.det_fin_two, h₀, h])
    have hl : polyMatrixDef_9 (D.g v) 0 = C (D.g v 0 1) := by simp [polyMatrixDef_9, h₀]
    refine ⟨C ((D.g v 0 1)⁻¹ ^ i) * polyLinearMapFinsetDef_3 D v j (aux_decl_33 (D.g v) e i), ?_, ?_⟩
    · rw [degree_C_mul (pow_ne_zero _ (inv_ne_zero hc))]
      have hb : (aux_decl_33 (D.g v) e i).degree < (e - i : ℕ) :=
        lt_of_poly_lem (by rw [hl, ← C_pow, natDegree_C]) (lt_of_matrix_lem_9 (D.g v) hi) le_rfl
      simpa [show e - i + j * (k - 2) = e + j * (k - 2) - i by omega] using lt_of_poly_lem_4 D hk v j hb
    · show _ = polyMatrixDef_9 (D.g v) 0 ^ i * _
      rw [hl, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc]
      simp
  · have hα : D.g v 0 0 ≠ 0 := fun h => D.aux_sym_6434 aux_sym_6589 (by rw [h, h₀]; ring)
    obtain ⟨w, hw⟩ : polyMatrixDef_9 (D.g v) 0 ^ i ∣ polyMatrixDef_9 (D.g v) 0 ^ j * hasseDeriv j (aux_decl_33 (D.g v) e i) :=
      of_poly_lem_221 _ _ i j _
    set Q := ∏ u ∈ (Finset.univ.erase v₀).erase v, polyMatrixDef_9 (D.g u) 0
    have hP : polyLinearMapFinsetDef_3 D v₀ j (aux_decl_33 (D.g v) e i) = polyMatrixDef_9 (D.g v) 0 ^ i * (Q ^ j * w) := by
      rw [finset_prod_eq_of_poly_lem_2, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨aux_sym_6589, Finset.mem_univ v⟩)]
      linear_combination Q ^ j * hw
    refine ⟨Q ^ j * w, lt_of_poly_lem_2 fun aux_sym_8036 => ?_, hP⟩
    rw [hP] at hT
    have hl : polyMatrixDef_9 (D.g v) 0 ^ i ≠ 0 :=
        pow_ne_zero _ fun h => hα (by simpa [polyMatrixDef_9] using congrArg (coeff · 1) h)
    have := (natDegree_lt_iff_degree_lt (mul_ne_zero hl aux_sym_8036)).2 hT
    rw [natDegree_mul hl aux_sym_8036, natDegree_pow, polyMatrixDef_9, natDegree_linear hα] at this
    simp only [id]; omega

theorem aux_le_lem_5238 (hoff : D.aux_sym_10349 (0, 1)) (e : ℕ) :
    D.aux_decl_973 e ≤ aux_sym_3244 fun j : Fin e => (D.aux_decl_973 (e + j * (k - 2))).map (aux_sym_8762 (0, 1) _) := by
  intro x hx
  refine (aux_iff_lem_857 _ _).2 fun j => ?_
  set c := eval 0 (∏ v ∈ Finset.univ.erase v₀, polyMatrixDef_9 (D.g v) 0)
  have hc : c ≠ 0 := by
    simp only [c, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by simpa [polyMatrixDef_9, AuxStruct29.aux_sym_378] using hoff.2 v
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  set y := aux_sym_47 M.W (polyMatrixLinearMapDef (polyLinearMapFinsetDef_3 D v₀ j) e (e + j * (k - 2))) x
  have h0 : y ⟨0, hpos⟩ = c ^ (j : ℕ) • x j := by
    simp only [y, aux_sym_9294, polyMatrixLinearMapDef, finset_prod_eq_of_poly_lem_2, mul_coeff_zero, hasseDeriv_coeff, coeff_X_pow]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero, eval_pow]
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [ite_eq_right_iff.2 fun h => (hij (Fin.ext h.symm)).elim, mul_zero, zero_smul])
      (by simp)]
    simp [c]
  refine ⟨(c ^ (j : ℕ))⁻¹ • y, Submodule.smul_mem _ _ (aux_le_lem_9001 D hk h₀ j e ⟨x, hx, rfl⟩),
      ?_⟩
  funext u
  rw [aux_sym_9294, Finset.sum_eq_single ⟨0, hpos⟩ (fun i _ hi => by
    simp [aux_sym_8762, zero_pow fun h : (i : ℕ) = 0 => hi (Fin.ext h)]) (by simp)]
  simp [aux_sym_8762, h0, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc)]
end Normal

private theorem le_of_matrix_lem_173 {A : ℕ → M.Sub Unit} {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ r j, T r j ≠ 0 → A j ≤ A r) : (aux_sym_3244 fun j : Fin e => A j).map T ≤ aux_sym_3244 fun r :
        Fin e' => A r := by
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_857 _ _).2 fun r => ?_
  have : (fun _ : Unit => aux_sym_47 M.W T x r) = ∑ j, T r j • fun _ : Unit => x j := by
    funext u; simp [aux_sym_9294, Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases eq_or_ne (T r j) 0 with h | h
  · simp [h]
  · exact Submodule.smul_mem _ _ (hT r j h ((aux_iff_lem_857 _ _).1 hx j))

theorem le_of_matrix_det_lem_29 (D : AuxStruct29 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e')
        (h : D.aux_decl_973 e ≤ aux_sym_3244 fun j : Fin e => A j) :
    D.aux_decl_813 e e' ≤ aux_sym_140 g A e' := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hX (r : ℕ) : polyMatrixDef_9 g 0 ^ r * C ((g 0 0)⁻¹ ^ r) = X ^ r := by
    rw [polyMatrixDef_9, h₁, C_0, add_zero, mul_pow, mul_right_comm, ← C_pow, ← C_mul, ← mul_pow,
      mul_inv_cancel₀ hc]
    simp
  have hfl : (aux_sym_3244 fun r : Fin e' => A r) ≤ aux_sym_140 g A e' := by
    intro x hx
    have hx' : x = ∑ r : Fin e', aux_sym_317 e' (polyMatrixDef_9 g 0 ^ (r : ℕ) * C ((g 0 0)⁻¹ ^ (r : ℕ))) (x r) := by
      funext s
      simp only [hX, aux_sym_317, Finset.sum_apply, coeff_X_pow]
      simp [Fin.val_inj]
    rw [hx']
    exact Submodule.sum_mem _ fun r _ => mem_of_poly_matrix_lem hg A
        (fun s hs => hA hs ((aux_iff_lem_857 _ _).1 hx r))
      (degree_C_le.trans_lt (by norm_cast; omega))
  rw [AuxStruct29.aux_decl_813]
  refine iSup_le fun i => ((AuxStruct26.Sub.aux_lem_91 _ h).trans (le_of_matrix_lem_173 fun r j hrj => hA ?_)).trans hfl
  by_contra
  refine hrj ?_
  simp only [polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow]
  exact if_neg (by omega)

theorem le_of_matrix_det_lem_39 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {q e : ℕ} (h : q ≤ e) :
    (aux_sym_140 g A e).map (matrixDef_76 g q e) ≤ aux_sym_3244 fun j : Fin q => A j := by
  rw [aux_sym_140, AuxStruct26.Sub.aux_eq_lem_195, matrixDef_76, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (det_ne_zero_of_matrix_lem_22 hg e).isUnit,
    Matrix.mul_one]
  exact le_of_matrix_lem_173 fun r j hrj => (congrArg A (not_not.1 fun h => hrj (if_neg h))).ge

theorem aux_eq_lem_9060 (D : AuxStruct29 M k) {β : ℝ} (h : D.aux_sym_204 β ≠ 0) (n : ℕ) : D.aux_sym_204 (β - n) = D.aux_sym_204 β + n := by
  simp only [AuxStruct29.aux_sym_204, Int.ceil_sub_natCast] at *
  omega

variable [Infinite K]
theorem le_of_matrix_det_lem_21 (D : AuxStruct29 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
    (hoff : D.aux_sym_10349 (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) :
        (D.aux_sym_228.step β).aux_sym_3864 g q ≤
      aux_sym_3244 fun j : Fin q => (D.aux_sym_228.aux_sym_347 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hz : D.aux_sym_10349 (aux_sym_1536 g) :=
    ⟨by simp [aux_sym_1536, h₁, hc], fun v => by simpa [AuxStruct29.aux_sym_378, aux_sym_1536, h₁, hc] using hoff.2 v⟩
  have aux_sym_969 : (0 : ℝ) ≤ k - 2 := by rw [sub_nonneg]; exact_mod_cast hk
  have hA : Monotone fun j : ℕ => (D.aux_sym_228.aux_sym_347 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) :=
      fun i j hij =>
    (D.aux_sym_228.aux_sym_347 (0, 1)).anti (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) aux_sym_969) β)
  have hE : D.aux_decl_973 (D.aux_sym_204 β) ≤
      aux_sym_3244 fun j : Fin (D.aux_sym_204 β) => (D.aux_sym_228.aux_sym_347 (0, 1)).step (β - ((j : ℕ) : ℝ) * (k - 2 : ℝ)) := by
    refine (aux_le_lem_5238 D hk h₀ hoff _).trans (aux_le_lem_1151 fun j => le_of_eq ?_)
    have e1 : β - ((j : ℕ) : ℝ) * (k - 2 : ℝ) = β - ((j * (k - 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hk]; ring
    rw [e1, AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662]
    change _ = (D.aux_sym_7152 (D.aux_sym_204 _)).aux_sym_347 (0, 1)
    rw [D.aux_eq_lem_3714 _ hoff, aux_eq_lem_9060 D (by have := j.2; omega)]
  rw [show D.aux_sym_228.step β = D.aux_sym_7152 (D.aux_sym_204 β) from rfl, ← D.eq_of_matrix_det_lem_49 hg hz _ q q le_rfl]
  exact (AuxStruct26.Sub.aux_lem_91 _
      (le_of_matrix_det_lem_29 D hg h₁ hA (by omega) hE)).trans (le_of_matrix_det_lem_39 hg _ (by omega))

theorem le_of_matrix_det_lem_42 (D : AuxStruct29 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.aux_sym_10349 (aux_sym_1536 g)) (β : ℝ) (q : ℕ) : (D.aux_sym_228.step β).aux_sym_3864 g q ≤
      aux_sym_3244 fun j : Fin q => (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  obtain ⟨v₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨γ, aux_sym_6981, h_step_39727, aux_sym_10327, h_step_19138⟩ : ∃ γ : Matrix (Fin 2) (Fin 2) K, γ 0 0 = -D.g v₀ 0 1 ∧ γ 0 1 =
      -g 0 1 ∧
      γ 1 0 = D.g v₀ 0 0 ∧ γ 1 1 = g 0 0 := ⟨!![-D.g v₀ 0 1, -g 0 1; D.g v₀ 0 0, g 0 0], by simp⟩
  have aux_sym_6395 : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    rw [Matrix.det_fin_two, aux_sym_6981, h_step_39727, aux_sym_10327, h_step_19138] at h
    simp only [AuxStruct29.aux_sym_378, aux_sym_1536]; linear_combination -h)
  let γ' : GL (Fin 2) K :=
      ⟨γ, γ⁻¹, Matrix.mul_nonsing_inv _ aux_sym_6395.isUnit, Matrix.nonsing_inv_mul _ aux_sym_6395.isUnit⟩
  let D' : AuxStruct29 M k := { D with
    g := fun v => D.g v * γ
    det := fun v => by simp [D.det v, aux_sym_6395]
    aux_sym_6434 := fun v w hvw h => D.aux_sym_6434 hvw <| sub_eq_zero.1 <| by
      refine (mul_eq_zero.1 ?_).resolve_right aux_sym_6395
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h ⊢
      linear_combination h }
  have h_step_23817 : D'.aux_sym_228.aux_sym_347 (0, 1) = D.aux_sym_228.aux_sym_347 (aux_sym_1536 g) := by
    rw [eq_of_matrix_det_lem_36 D D' γ aux_sym_6395 (fun _ => rfl) rfl (0, 1)]
    simp [aux_sym_1536, h_step_39727, h_step_19138]
  rw [← AuxNs4727.eq_of_matrix_lem_812 _ γ' g q, ← aux_eq_lem_14601 D D' γ' (fun _ => rfl) rfl β, ← h_step_23817]
  refine le_of_matrix_det_lem_21 D' hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩ ?_ ?_ β q
  · simp only [D', Matrix.mul_apply, Fin.sum_univ_two, aux_sym_6981, aux_sym_10327]; ring
  · convert hoff.2 v using 1
    simp only [AuxStruct29.aux_sym_378, D', aux_sym_1536, Matrix.mul_apply, Fin.sum_univ_two, h_step_39727, h_step_19138]; ring
  · rw [Matrix.det_mul]; exact mul_ne_zero hg aux_sym_6395
  · show (g * γ) 0 1 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h_step_39727, h_step_19138]; ring

end AuxNs231
end aux_sym_10033
end aux_sym_4249

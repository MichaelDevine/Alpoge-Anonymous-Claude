import Proofs.Matrix.MatrixDetLog3
import Proofs.Matrix.MatrixDetLinIndepLe

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs77

open Module AuxNs6291 aux_sym_170 AuxNs96 AuxStruct29 Matrix

variable {k : Type} [Field k] {M r : ℕ} (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) (Fin M) k) {ω : Fin M → ℝ}

theorem sum_eq_of_matrix_lem_7 (A' : Matrix (Fin r) (Fin M) k) (x : AuxNs3202 r M) (j : Fin M) : aux_decl_24 A A' x j = ∑ l, aux_decl_76 A x l * A' l j := by
  rw [aux_decl_24, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem aux_eq_lem_1567 (x : AuxNs3202 r M) : aux_decl_215 v A ω x = (aux_sym_2804 v A ω (aux_decl_76 A x))⁻¹ := by simp only [aux_decl_215, aux_sym_2804, sum_eq_of_matrix_lem_7]

theorem aux_le_lem_10341 (a : Fin r → k) (j : Fin M) : v (∑ i, a i * A i j) * ω j ≤ aux_sym_2804 v A ω a :=
  le_ciSup (f := fun j => v (∑ i, a i * A i j) * ω j) (Set.finite_range _).bddAbove j

theorem aux_lem_15232 (hω : ∀ j, ∃ c, c ≠ 0 ∧ ω j = v c) (x : AuxNs3202 r M) :
    ∃ c, aux_decl_215 v A ω x = v c ∧ ∀ j, v (∑ i, (c • aux_decl_76 A x) i * A i j) * ω j ≤ 1 := by
  have : Nonempty (Fin M) := ⟨x.1 x.2⟩
  obtain ⟨j₀, h⟩ := exists_eq_ciSup_of_finite (f := fun j => v (∑ i, aux_decl_76 A x i * A i j) * ω j)
  obtain ⟨c, -, hc⟩ := hω j₀
  have e : aux_decl_215 v A ω x = v ((∑ i, aux_decl_76 A x i * A i j₀) * c)⁻¹ := by
    rw [aux_eq_lem_1567, aux_sym_2804, ← h, hc, map_inv₀, map_mul]
  refine ⟨_, e, fun j => ?_⟩
  have h0 : 0 ≤ (aux_sym_2804 v A ω (aux_decl_76 A x))⁻¹ := by rw [← aux_eq_lem_1567, e]; exact v.nonneg _
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, map_mul, ← e, aux_eq_lem_1567, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (aux_le_lem_10341 v A _ j) h0).trans inv_mul_le_one

theorem aux_lem_7490 (aux_sym_8154 : AuxNs5479) (hω : ∀ j, 0 < ω j) (hA : LinearIndependent k A) : ∃ σ : Fin r → Fin M,
    (∀ i, 0 < aux_decl_215 v A ω (σ, i)) ∧ ∀ a : Fin r → k, ∃ c : Fin r → k, a = ∑ i, c i • aux_decl_76 A (σ, i) ∧
      (aux_sym_2804 v A ω a ≤ 1 → ∀ i, v (c i) ≤ aux_decl_215 v A ω (σ, i)) := by
  obtain ⟨-, hle, -, hmax, hpos⟩ := (aux_sym_8154 k _ r A).2 v ω fun j => (hω j).le
  have hpos := hpos hA hω
  obtain ⟨σ, hσ⟩ := hmax.resolve_right hpos.ne'
  have hD : 0 < v (A.submatrix id σ).det := pos_of_mul_pos_left (hσ ▸ hpos) (Finset.prod_pos fun j _ => hω _).le
  have hd : (A.submatrix id σ).det ≠ 0 := v.pos_iff.mp hD
  have hn (i : Fin r) : aux_sym_2804 v A ω (aux_decl_76 A (σ, i)) = v (A.submatrix id σ).det * ω (σ i) := by
    refine le_antisymm (Real.iSup_le (fun j => ?_) (mul_pos hD (hω _)).le) ?_
    · have h1 := hle (Function.update σ i j)
      have h2 : ∏ p, ω (Function.update σ i j p) = ω j * ∏ p ∈ Finset.univ.erase i, ω (σ p) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)])
      rw [h2, hσ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← mul_assoc] at h1
      rw [← sum_eq_of_matrix_lem_7, aux_decl_24, MatrixDetNs48.eq_of_matrix_lem_421]
      exact le_of_mul_le_mul_right h1 (Finset.prod_pos fun j _ => hω _)
    · have := aux_le_lem_10341 v A (ω := ω) (aux_decl_76 A (σ, i)) (σ i)
      rwa [← sum_eq_of_matrix_lem_7, aux_decl_24, MatrixDetNs48.eq_of_matrix_lem_421, Function.update_eq_self] at this
  refine ⟨σ, fun i => ?_, fun a => ⟨fun i => (∑ l, a l * A l (σ i)) / (A.submatrix id σ).det, ?_, fun ha i => ?_⟩⟩
  · rw [aux_eq_lem_1567, hn]
    exact inv_pos.mpr (mul_pos hD (hω _))
  · have : (a ᵥ* A.submatrix id σ) ᵥ* (A.submatrix id σ).adjugate = (A.submatrix id σ).det • a := by
      rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
    funext l
    have := congrFun this l
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, submatrix_apply, id] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_decl_76, div_mul_eq_mul_div, ← Finset.sum_div, this]
    field_simp
  · rw [aux_eq_lem_1567, hn, map_div₀, div_le_iff₀ hD, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hD.ne', ← div_eq_mul_inv,
      le_div_iff₀ (hω _)]
    exact (aux_le_lem_10341 v A a (σ i)).trans ha

theorem det_sum_lem_4 {T : Type} [Fintype T] (c : Matrix (Fin r) T k) (x : Matrix T (Fin r) k) :
    (c * x).det = ∑ a : Fin r → T, (∏ i, c i (a i)) * (x.submatrix a id).det := by
  have h : c * x = fun i => ∑ t, c i t • x t := by
    ext i j
    simp [mul_apply]
  rw [h]
  refine (detRowAlternating.toMultilinearMap.map_sum (fun i t => c i t • x t)).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  exact detRowAlternating.toMultilinearMap.map_smul_univ (fun i => c i (a i)) fun i => x (a i)

theorem le_of_matrix_prod_lem (aux_sym_6589 : IsNonarchimedean v) (hω : ∀ j, 0 < ω j) {T : Type} [Fintype T] (c : Matrix (Fin r) T k)
    (x : Matrix T (Fin M) k) (u : T → ℝ) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hc : ∀ i a, v (c i a) ≤ t * u a)
    (h : ∀ a : Fin r → T, detISupProdDef v (x.submatrix a id) ω * ∏ i, u (a i) ≤ B) : detISupProdDef v (c * x) ω ≤ t ^ r * B := by
  refine Real.iSup_le (fun σ => ?_) (by positivity)
  have hW : 0 < ∏ j, ω (σ j) := Finset.prod_pos fun j _ => hω _
  rw [← le_div_iff₀ hW, show (c * x).submatrix id σ = c * x.submatrix id σ from rfl, det_sum_lem_4]
  refine MatrixDetNs48.aux_lem_504 aux_sym_6589 _ _ (by positivity) fun a _ => ?_
  have h1 : v (∏ i, c i (a i)) ≤ t ^ r * ∏ i, u (a i) := by
    rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hc i _
  have h2 : v ((x.submatrix a id).submatrix id σ).det * ∏ j, ω (σ j) ≤ detISupProdDef v (x.submatrix a id) ω :=
    le_ciSup (f := fun σ : Fin r → Fin M => v ((x.submatrix a id).submatrix id σ).det * ∏ j, ω (σ j))
      (Set.finite_range _).bddAbove σ
  rw [le_div_iff₀ hW, map_mul, mul_assoc]
  refine (mul_le_mul h1 h2 (mul_nonneg (v.nonneg _) hW.le) ((v.nonneg _).trans h1)).trans ?_
  rw [mul_assoc, mul_comm (∏ i, u (a i))]
  exact mul_le_mul_of_nonneg_left (h a) (by positivity)

end aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs77

import Proofs.MatrixLinear.CoreArithmeticProdNsInfPlaceFinPart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.CoreArithmeticProdNs
open Arithmetic2 Arithmetic2.Roth.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem fin_place_le_of_inf_place_lem (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

theorem inf_place_le_of_fin_place_lem_6 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
theorem fin_place_le_of_inf_place_lem_2 (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ infiniteNorm w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

theorem fin_place_ne_zero_lem_8 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

theorem fin_place_eq_lem_32 {x : Fin n → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : FinitePlace K => finiteNorm v x).Finite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v core_arithmetic_eq_lem_15176
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply core_arithmetic_eq_lem_15176
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (fin_place_ne_zero_lem_8 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

theorem fin_place_ideal_le_lem (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : v (a : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  exact ha

theorem artin_galois_le_of_inf_place_lem_2 (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  (InfinitePlace.norm_embedding_eq w x).symm.le.trans (norm_embedding_le_house x w.embedding)

theorem witt_subspace_le_of_fin_place_lem_38 (v : FinitePlace K) {x : Fin n → K} (hx : ∀ i, IsIntegral ℤ (x i)) :
    finiteNorm v x ≤ 1 :=
  Real.iSup_le (fun i => fin_place_ideal_le_lem v (hx i)) zero_le_one

theorem finrank_prod_le_of_inf_place_lem {c : ℝ} (hc : 1 ≤ c) (s : Finset (InfinitePlace K)) :
    ∏ w ∈ s, c ^ w.mult ≤ c ^ Module.finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, ← InfinitePlace.sum_mult_eq]
  exact pow_le_pow_right₀ hc (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

theorem fin_place_prod_mem_lem {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    (B : Finset (FinitePlace K)) :
    ∃ F : Finset (FinitePlace K), B ⊆ F ∧ (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ F, v y ∧
      (∏ᶠ v : FinitePlace K, finiteNorm v x) = ∏ v ∈ F, finiteNorm v x := by
  classical
  have h1 : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have h2 := fin_place_eq_lem_32 hx
  refine ⟨B ∪ h1.toFinset ∪ h2.toFinset, fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176], ?_, ?_⟩
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]

open Classical in
theorem prod_le_of_inf_place_fin_place_lem_2 {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w y ≤ c * infiniteNorm w x)
    (hfin : ∀ v : FinitePlace K, v y ≤ finiteNorm v x) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x ≤
      ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
        ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * relativeLogHeight x) := by
  classical
  obtain ⟨F, core_arithmetic_eq_lem_21894, h_lt_hyp_644, h_ne_zero_hyp_1302⟩ := fin_place_prod_mem_lem hx hy B
  have hP := prod_abs_eq_one hy
  rw [h_lt_hyp_644, ← Finset.prod_sdiff core_arithmetic_eq_lem_21894, ← Finset.prod_sdiff (Finset.subset_univ A)] at hP
  have hR : relativeLogHeight x = ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) * ∏ w ∈ A, infiniteNorm w x ^ w.mult) *
      ((∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, finiteNorm v x) := by
    rw [relativeLogHeight, h_ne_zero_hyp_1302, Finset.prod_sdiff core_arithmetic_eq_lem_21894, Finset.prod_sdiff (Finset.subset_univ A)]
  have matrix_linear_eq_lem_2406 : ∏ w ∈ Finset.univ \ A, w y ^ w.mult ≤
      (∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w y) _)
      fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (apply_nonneg w y) (hinf w) _
  have hb2 : ∏ v ∈ F \ B, v y ≤ ∏ v ∈ F \ B, finiteNorm v x :=
    Finset.prod_le_prod₀ (fun v _ => apply_nonneg v y) fun v _ => hfin v
  have hX1 : 0 ≤ (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (fin_place_le_of_inf_place_lem w x) _)
      (Finset.prod_nonneg fun v _ => inf_place_le_of_fin_place_lem_6 v x)
  have polynomial_rings_lt_lem_106 : 0 ≤ ∏ w ∈ A, w y ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w
      y) _
  have hb1 : 0 ≤ ∏ v ∈ B, v y := Finset.prod_nonneg fun v _ => apply_nonneg v y
  have norm_le_lem_26 : 0 ≤ ∏ w ∈ Finset.univ \ A, c ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg hc _
  have hX2 : 0 ≤ ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (fin_place_le_of_inf_place_lem w x) _
  have h1 : (1 : ℝ) ≤ ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
      ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
        ∏ v ∈ F \ B, finiteNorm v x)) := by
    calc (1 : ℝ) = ((∏ w ∈ Finset.univ \ A, w y ^ w.mult) * ∏ w ∈ A, w y ^ w.mult) *
          ((∏ v ∈ F \ B, v y) * ∏ v ∈ B, v y) := hP.symm
      _ ≤ (((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
            ∏ w ∈ A, w y ^ w.mult) * ((∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, v y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right matrix_linear_eq_lem_2406 polynomial_rings_lt_lem_106) (mul_le_mul_of_nonneg_right hb2 hb1)
            (mul_nonneg (Finset.prod_nonneg fun v _ => apply_nonneg v y) hb1)
            (mul_nonneg (mul_nonneg norm_le_lem_26 hX2) polynomial_rings_lt_lem_106)
      _ = _ := by ring
  calc (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x
      = ((∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x) * 1 := (mul_one _).symm
    _ ≤ ((∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x) *
        (((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
          ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
            ∏ v ∈ F \ B, finiteNorm v x))) := mul_le_mul_of_nonneg_left h1 hX1
    _ = _ := by rw [hR]; ring

omit [NumberField K] in
theorem fin_place_eq_of_inf_place_lem (w : InfinitePlace K) : infiniteNorm w (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [infiniteNorm]

theorem witt_subspace_eq_of_fin_place_lem_66 (v : FinitePlace K) : finiteNorm v (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [finiteNorm]

theorem inf_place_fin_place_prod_ne_zero_lem : relativeLogHeight (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [relativeLogHeight, fin_place_eq_of_inf_place_lem, witt_subspace_eq_of_fin_place_lem_66]

open Classical in
theorem prod_le_of_inf_place_fin_place_lem_4 {z : K} (hz : z ≠ 0) (hzi : IsIntegral ℤ z) {c : ℝ}
    (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w z ≤ c) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    1 ≤ ((∏ w ∈ A, w z ^ w.mult) * ∏ v ∈ B, v z) * ∏ w ∈ Finset.univ \ A, c ^ w.mult := by
  have h := prod_le_of_inf_place_fin_place_lem_2 (x := fun _ : Fin 1 => (1 : K)) (fun h => one_ne_zero
      (congrFun h 0)) hz hc
    (fun w => by rw [fin_place_eq_of_inf_place_lem, mul_one]; exact hinf w)
    (fun v => by rw [witt_subspace_eq_of_fin_place_lem_66]; exact fin_place_ideal_le_lem v hzi) A B
  simpa [fin_place_eq_of_inf_place_lem, witt_subspace_eq_of_fin_place_lem_66, inf_place_fin_place_prod_ne_zero_lem] using h

theorem prod_le_of_fin_place_lem {m : ℕ} {x : Fin m → K} (hx : x ≠ 0)
    (hxi : ∀ i, IsIntegral ℤ (x i)) (B : Finset (FinitePlace K)) :
    relativeLogHeight x ≤ (∏ w, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x := by
  classical
  obtain ⟨F, core_arithmetic_eq_lem_21894, -, h_ne_zero_hyp_1302⟩ := fin_place_prod_mem_lem hx one_ne_zero B
  rw [relativeLogHeight, h_ne_zero_hyp_1302, ← Finset.prod_sdiff core_arithmetic_eq_lem_21894]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun w _ => pow_nonneg (fin_place_le_of_inf_place_lem w x) _)
  calc (∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, finiteNorm v x ≤ 1 * ∏ v ∈ B, finiteNorm v x :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v _ => inf_place_le_of_fin_place_lem_6 v x)
          fun v _ => witt_subspace_le_of_fin_place_lem_38 v hxi) (Finset.prod_nonneg fun v _ => inf_place_le_of_fin_place_lem_6 v x)
    _ = _ := one_mul _


omit [NumberField K] in
theorem witt_subspace_prop_of_matrix_det_lem_2 {R : ℕ} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (core_arithmetic_eq_lem_15176 : InfPlaceFinPlaceMatrixStruct4 v κ)
    (hκ : ∀ m, 0 ≤ κ m) (L : Fin R → Fin n → K) (f : Fin n → Fin R)
    (hB : (Matrix.of fun i j => L (f i) j).det ≠ 0) (x : Fin n → Fin n → K) (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (((Matrix.of fun i j => L (f i) j) *ᵥ x j) i) ≤ α i * β j)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ r l, v (L r l) ≤ c) {k : ℕ} (hk : k ≤ n)
    (hω : finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk) ≠ 0) (y : Fin (n.choose k) → K)
    (hy : ∀ J : Fin k → Fin R, submoduleDef_114 L J ⬝ᵥ finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk) = 0 →
      submoduleDef_114 L J ⬝ᵥ y = 0) (I : Fin (n.choose k)) :
    ∃ J : Fin (n.choose k),
      submoduleDef_114 L (fun a => f (matrixDef_912 n k J a)) ⬝ᵥ finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk) ≠ 0 ∧
      v (Matrix.of fun i j => L (f i) j).det ^ k *
          v ((matrixMatrixDef_300 k (adjugate (Matrix.of fun i j => x j i)) *ᵥ y) I) *
          v (submoduleDef_114 L (fun a => f (matrixDef_912 n k J a)) ⬝ᵥ finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk)) ≤
        (κ (n.choose k) ^ 2 * κ k.factorial ^ 3 * κ n.factorial ^ k * c ^ k) *
          ((∏ i, α i) * ∏ j, β j) ^ k * (⨆ l, v (y l)) *
          ((∏ b : Fin k, β (Fin.castLE hk b)) * (∏ b, β (matrixDef_912 n k I b))⁻¹) := by
  classical
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (f i) j with h_step_hyp_21066
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with h_step_hyp_53260
  set ω := finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk) with h_step_hyp_9616
  set Y := ⨆ l, v (y l) with h_step_hyp_54166
  have hY : 0 ≤ Y := Real.iSup_nonneg fun l => v.nonneg _
  have h_eq_hyp_3080 : ∀ l, v (y l) ≤ Y := fun l => le_ciSup (Finite.bddAbove_range fun l => v (y l)) l
  have hBX : ∀ i j, v ((B * X) i j) ≤ α i * β j := by
    intro i j
    have : (B * X) i j = (B *ᵥ x j) i := by
      simp [h_step_hyp_21066, h_step_hyp_53260, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]
    exact hG i j
  have hθ : ∀ J, submoduleDef_114 L (fun a => f (matrixDef_912 n k J a)) ⬝ᵥ ω = (matrixMatrixDef_300 k B *ᵥ ω) J :=
    fun J => (matrix_eq_lem_1464 L f k ω J).symm
  have hPα : ∀ J : Fin (n.choose k), 0 < ∏ b, α (matrixDef_912 n k J b) :=
    fun J => Finset.prod_pos fun b _ => hα _
  have h_step_hyp_31076 : ∀ J : Fin (n.choose k), 0 < ∏ b, β (matrixDef_912 n k J b) :=
    fun J => Finset.prod_pos fun b _ => hβ _
  have coeff_ne_zero_of_val_lem : (Finset.univ.filter fun J : Fin (n.choose k) => (matrixMatrixDef_300 k B *ᵥ ω) J ≠
      0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hω (matrix_linear_eq_zero_of_matrix_det_lem_6 hB
      (funext fun J => by simpa using h (Finset.mem_univ J)))
  obtain ⟨J₀, hJ₀, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image _ (fun J => ∏ b, α (matrixDef_912 n k J b)) coeff_ne_zero_of_val_lem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ artin_galois_exists_of_submodule_matrix_lem
  refine ⟨J₀, by rw [hθ]; exact hJ₀, ?_⟩
  have hz : ∀ J, v ((matrixMatrixDef_300 k B *ᵥ y) J) ≤ κ (n.choose k) * (κ k.factorial * c ^ k) * Y := by
    intro J
    rw [matrix_eq_lem_1464, dotProduct]
    have h := core_arithmetic_eq_lem_15176 (Fin (n.choose k))
      (fun I' => submoduleDef_114 L (fun a => f (matrixDef_912 n k J a)) I' * y I') ((κ k.factorial * c ^ k) * Y)
      (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hc _)) hY) (fun I' => by
        rw [map_mul]
        refine mul_le_mul ?_ (h_eq_hyp_3080 I') (v.nonneg _) (mul_nonneg (hκ _) (pow_nonneg hc _))
        have := det_prod_le_of_matrix_sum_lem core_arithmetic_eq_lem_15176
          (Matrix.of fun a b => L (f (matrixDef_912 n k J b)) (matrixDef_912 n k I' a)) (fun _ => c) (fun _ => 1)
          (fun _ => hc) (fun _ => zero_le_one) (fun a b => by simpa using hL _ _)
        simpa [submoduleDef_114, finrankSubmoduleMatrixDef] using this)
    simpa [Fintype.card_fin, mul_assoc] using h
  set E := κ n.factorial * ((∏ r, α r) * ∏ c, β c) with hE
  have h_step_hyp_4904 : 0 ≤ E := mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
    (Finset.prod_nonneg fun c _ => (hβ c).le))
  set MatrixLinearNs2180 := (κ k.factorial * E ^ k * ((∏ a, β (matrixDef_912 n k I a))⁻¹ * (∏ b, α (matrixDef_912 n k J₀ b))⁻¹)) *
    (κ (n.choose k) * (κ k.factorial * c ^ k) * Y) with val_fld_2864
  have h_log_le_hyp_390 : 0 ≤ MatrixLinearNs2180 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg h_step_hyp_4904 _))
      (mul_nonneg (inv_nonneg.mpr (h_step_hyp_31076 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      (mul_nonneg (mul_nonneg (hκ _) (mul_nonneg (hκ _) (pow_nonneg hc _))) hY)
  have h_abs_hyp_36 : ∀ J, v (matrixMatrixDef_300 k (adjugate (B * X)) I J * (matrixMatrixDef_300 k B *ᵥ y) J) ≤ MatrixLinearNs2180 := by
    intro J
    by_cases matrix_eq_zero_lem_168 : (matrixMatrixDef_300 k B *ᵥ ω) J = 0
    · have h0 : (matrixMatrixDef_300 k B *ᵥ y) J = 0 := by
        rw [matrix_eq_lem_1464]
        exact hy _ (by rw [hθ]; exact matrix_eq_zero_lem_168)
      rw [h0, mul_zero, map_zero]
      exact h_log_le_hyp_390
    · rw [map_mul]
      refine mul_le_mul ?_ (hz J) (v.nonneg _)
        (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg h_step_hyp_4904 _))
          (mul_nonneg (inv_nonneg.mpr (h_step_hyp_31076 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      refine (prod_le_of_matrix_lem core_arithmetic_eq_lem_15176 hκ (B * X) α β hα hβ hBX k I J).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (h_step_hyp_31076 I).le)) (mul_nonneg (hκ _) (pow_nonneg h_step_hyp_4904 _))
      exact inv_anti₀ (hPα J₀) (artin_galois_exists_of_submodule_matrix_lem J matrix_eq_zero_lem_168)
  have hδ : B.det ^ k * (matrixMatrixDef_300 k (adjugate X) *ᵥ y) I =
      ∑ J, matrixMatrixDef_300 k (adjugate (B * X)) I J * (matrixMatrixDef_300 k B *ᵥ y) J := by
    have h := congrArg (fun M => (M *ᵥ y) I) (det_eq_of_matrix_lem_106 k B X)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have hsum : v (B.det ^ k * (matrixMatrixDef_300 k (adjugate X) *ᵥ y) I) ≤ κ (n.choose k) * MatrixLinearNs2180 := by
    rw [hδ]
    simpa [Fintype.card_fin] using core_arithmetic_eq_lem_15176 (Fin (n.choose k)) _ MatrixLinearNs2180 h_log_le_hyp_390 h_abs_hyp_36
  have h_step_hyp_32730 : v ((matrixMatrixDef_300 k B *ᵥ ω) J₀) ≤
      κ k.factorial * ((∏ a, α (matrixDef_912 n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b)) := by
    rw [h_step_hyp_9616, ← (combinatorics_graph_eq_lem_1382 K n k B B).2.2 (wittSubspaceDef_278 x k hk)]
    exact det_prod_le_of_matrix_sum_lem core_arithmetic_eq_lem_15176 _ (fun a => α (matrixDef_912 n k J₀ a)) (fun b => β (Fin.castLE hk b))
      (fun _ => (hα _).le) (fun _ => (hβ _).le) (fun a b => by simpa [wittSubspaceDef_278] using hG _ _)
  have h_eq_hyp_5658 := (hPα J₀).ne'
  have h_ideal_mem_hyp_56 := (h_step_hyp_31076 I).ne'
  calc v B.det ^ k * v ((matrixMatrixDef_300 k (adjugate X) *ᵥ y) I) *
        v (submoduleDef_114 L (fun a => f (matrixDef_912 n k J₀ a)) ⬝ᵥ ω)
      = v (B.det ^ k * (matrixMatrixDef_300 k (adjugate X) *ᵥ y) I) * v ((matrixMatrixDef_300 k B *ᵥ ω) J₀) := by
        rw [hθ, map_mul, map_pow]
    _ ≤ (κ (n.choose k) * MatrixLinearNs2180) *
        (κ k.factorial * ((∏ a, α (matrixDef_912 n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b))) :=
        mul_le_mul hsum h_step_hyp_32730 (v.nonneg _) (mul_nonneg (hκ _) h_log_le_hyp_390)
    _ = _ := by
        rw [val_fld_2864, hE]
        field_simp
        ring

end ExplicitBounds.WittSubspaceNs696.CoreArithmeticProdNs

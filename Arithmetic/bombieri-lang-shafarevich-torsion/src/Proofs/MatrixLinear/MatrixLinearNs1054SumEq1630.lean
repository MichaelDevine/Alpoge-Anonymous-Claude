import Mathlib
import Proofs.MatrixLinear.GLArtinGaloisNs2300

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.GL.MatrixLinearNs1054

noncomputable section

open Filter Topology TensorLiouvilleNs66.F TensorLiouvilleNs66.GL

theorem sum_eq_lem_1630 {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] ℚ) (y : Fin n → ℚ) :
    ∑ j, y j * L (Pi.single j 1) = L y := by
  have hy : y = ∑ j, y j • (Pi.single j (1 : ℚ) : Fin n → ℚ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp [map_sum, map_smul]

theorem sum_eq_lem_2006 {n s' ℓ : ℕ} (μ : Fin n → ℚ) (κ : Fin n → Fin s' → ℚ) (κ' : Fin n → Fin ℓ → ℚ)
    (a : Fin s') (h1 : ∀ i, ∑ j, μ j * κ j i = if a = i then 1 else 0)
    (h2 : ∀ i, ∑ j, μ j * κ' j i = 0) (v : Fin s' → ℂ) (w : Fin ℓ → ℂ) :
    ∑ j, ((μ j : ℚ) : ℂ) * (∑ i, ((κ j i : ℚ) : ℂ) * v i + ∑ i, ((κ' j i : ℚ) : ℂ) * w i) = v a := by
  have e1 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ j i : ℚ) : ℂ) * v i) = (if a = i then 1 else 0) * v i := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * v i) (h1 i)
    simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one,
      Rat.cast_zero] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i) = 0 := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * w i) (h2 i)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, zero_mul] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i))]
  simp_rw [e1, e2]
  simp

theorem matrix_linear_eq_lem_7906 : TensorLiouvilleNs66.GL.IsLinIndepSubmoduleSumIffPred := by
  intro n Λ
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Λ
  let h_eq_hyp_336 := Module.finBasis ℚ Λ
  let combinatoricsGraphDef_180 := Module.finBasis ℚ W
  let P := Λ.projectionOnto W hW
  let Q := W.projectionOnto Λ hW.symm
  let PolynomialRingsNs1332 : Fin (Module.finrank ℚ Λ) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ h_eq_hyp_336.repr.toLinearMap ∘ₗ P
  let h_step_hyp_3466 : Fin (Module.finrank ℚ W) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ combinatoricsGraphDef_180.repr.toLinearMap ∘ₗ Q
  have hLμ : ∀ a i, PolynomialRingsNs1332 i (h_eq_hyp_336 a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [PolynomialRingsNs1332, P, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have h_step_hyp_3112 : ∀ a i, PolynomialRingsNs1332 i (combinatoricsGraphDef_180 a : Fin n → ℚ) = 0 := by
    intro a i
    simp [PolynomialRingsNs1332, P, Submodule.projectionOnto_apply_right]
  have h_step_hyp_30574 : ∀ a i, h_step_hyp_3466 i (h_eq_hyp_336 a : Fin n → ℚ) = 0 := by
    intro a i
    simp [h_step_hyp_3466, Q, Submodule.projectionOnto_apply_right]
  have h_step_hyp_59990 : ∀ a i, h_step_hyp_3466 i (combinatoricsGraphDef_180 a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [h_step_hyp_3466, Q, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have h_mem_hyp_3166 : ∀ i, ∀ v ∈ Λ, h_step_hyp_3466 i v = 0 := by
    intro i v core_arithmetic_eq_lem_15176
    have : Q v = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hW.symm).mpr core_arithmetic_eq_lem_15176
    simp [h_step_hyp_3466, this]
  have h_exists_hyp_268 : ∀ x : Fin n → ℚ, x = ∑ i, PolynomialRingsNs1332 i x • (h_eq_hyp_336 i : Fin n → ℚ) + ∑ i, h_step_hyp_3466 i x • (combinatoricsGraphDef_180 i : Fin n → ℚ) := by
    intro x
    have h1 := Submodule.projection_add_projection_eq_self hW x
    have hp : (P x : Fin n → ℚ) = ∑ i, PolynomialRingsNs1332 i x • (h_eq_hyp_336 i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (h_eq_hyp_336.sum_repr (P x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    have hq : (Q x : Fin n → ℚ) = ∑ i, h_step_hyp_3466 i x • (combinatoricsGraphDef_180 i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (combinatoricsGraphDef_180.sum_repr (Q x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    rw [← hp, ← hq]
    rw [Submodule.projection_apply, Submodule.projection_apply] at h1
    exact h1.symm
  refine ⟨Module.finrank ℚ Λ, Module.finrank ℚ W, fun i => (h_eq_hyp_336 i : Fin n → ℚ),
    fun i => (combinatoricsGraphDef_180 i : Fin n → ℚ), fun j i => PolynomialRingsNs1332 i (Pi.single j 1), fun j i => h_step_hyp_3466 i (Pi.single j 1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Submodule.finrank_add_eq_of_isCompl hW
    simpa using this
  · exact h_eq_hyp_336.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (h_eq_hyp_336 i).2
    · intro v core_arithmetic_eq_lem_15176
      have := h_eq_hyp_336.sum_repr ⟨v, core_arithmetic_eq_lem_15176⟩
      have h2 : v = ∑ i, h_eq_hyp_336.repr ⟨v, core_arithmetic_eq_lem_15176⟩ i • (h_eq_hyp_336 i : Fin n → ℚ) := by
        have h3 := congrArg Subtype.val this
        rw [Submodule.coe_sum] at h3
        simp only [Submodule.coe_smul] at h3
        exact h3.symm
      rw [h2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro j
    exact h_exists_hyp_268 _
  · intro j
    constructor
    · intro h
      funext i
      exact h_mem_hyp_3166 i _ h
    · intro h
      rw [h_exists_hyp_268 (Pi.single j 1)]
      have h0 : ∀ i, h_step_hyp_3466 i (Pi.single j 1) = 0 := fun i => congrFun h i
      simp only [h0, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_eq_hyp_336 i).2
  · intro x hx
    funext a
    have := h_mem_hyp_3166 a _ hx
    rw [map_sum] at this
    simpa [map_smul, h_step_hyp_59990] using this
  · intro u h_step_hyp_11860 h_step_hyp_16076 heq
    have hz := fun j => congrFun heq j
    simp only at hz
    have artin_galois_eq_lem_6348 : ∀ a (h_step_hyp_11860 : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((h_eq_hyp_336 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((PolynomialRingsNs1332 i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_step_hyp_11860.1 i) +
          ∑ i, ((h_step_hyp_3466 i (Pi.single j 1) : ℚ) : ℂ) * h_step_hyp_11860.2 i) = u a + h_step_hyp_11860.1 a := by
      intro a h_step_hyp_11860
      refine sum_eq_lem_2006 _ _ _ a (fun i => ?_) (fun i => ?_) (fun i => u i + h_step_hyp_11860.1 i) h_step_hyp_11860.2
      · rw [sum_eq_lem_1630, hLμ]
      · rw [sum_eq_lem_1630, h_step_hyp_30574]
    have core_arithmetic_eq_of_matrix_lem_356 : ∀ a (h_step_hyp_11860 : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((combinatoricsGraphDef_180 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((PolynomialRingsNs1332 i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_step_hyp_11860.1 i) +
          ∑ i, ((h_step_hyp_3466 i (Pi.single j 1) : ℚ) : ℂ) * h_step_hyp_11860.2 i) = h_step_hyp_11860.2 a := by
      intro a h_step_hyp_11860
      simp_rw [add_comm (∑ i, ((PolynomialRingsNs1332 i (Pi.single _ 1) : ℚ) : ℂ) * (u i + h_step_hyp_11860.1 i))]
      refine sum_eq_lem_2006 _ _ _ a (fun i => ?_) (fun i => ?_) h_step_hyp_11860.2 (fun i => u i + h_step_hyp_11860.1 i)
      · rw [sum_eq_lem_1630, h_step_hyp_59990]
      · rw [sum_eq_lem_1630, h_step_hyp_3112]
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · have := artin_galois_eq_lem_6348 a h_step_hyp_11860
      rw [show (∑ j, (((h_eq_hyp_336 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((PolynomialRingsNs1332 i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_step_hyp_11860.1 i) +
          ∑ i, ((h_step_hyp_3466 i (Pi.single j 1) : ℚ) : ℂ) * h_step_hyp_11860.2 i)) =
          ∑ j, (((h_eq_hyp_336 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((PolynomialRingsNs1332 i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_step_hyp_16076.1 i) +
          ∑ i, ((h_step_hyp_3466 i (Pi.single j 1) : ℚ) : ℂ) * h_step_hyp_16076.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], artin_galois_eq_lem_6348 a h_step_hyp_16076] at this
      exact (add_left_cancel this).symm
    · have := core_arithmetic_eq_of_matrix_lem_356 a h_step_hyp_11860
      rw [show (∑ j, (((combinatoricsGraphDef_180 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((PolynomialRingsNs1332 i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_step_hyp_11860.1 i) +
          ∑ i, ((h_step_hyp_3466 i (Pi.single j 1) : ℚ) : ℂ) * h_step_hyp_11860.2 i)) =
          ∑ j, (((combinatoricsGraphDef_180 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((PolynomialRingsNs1332 i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_step_hyp_16076.1 i) +
          ∑ i, ((h_step_hyp_3466 i (Pi.single j 1) : ℚ) : ℂ) * h_step_hyp_16076.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], core_arithmetic_eq_of_matrix_lem_356 a h_step_hyp_16076] at this
      exact this.symm


theorem submodule_mem_lem_184 {n ℓ : ℕ} (v : Fin n → Fin ℓ → ℚ) :
    ∃ I : Finset (Fin n), LinearIndepOn ℚ v (I : Set (Fin n)) ∧
      ∀ i, v i ∈ Submodule.span ℚ (v '' (I : Set (Fin n))) := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Finset (Fin n) => LinearIndepOn ℚ v (I : Set (Fin n)))
    Finset.card ⟨∅, by simp [linearIndepOn_empty]⟩
  rw [Finset.mem_filter] at hI
  refine ⟨I, hI.2, fun i => ?_⟩
  by_cases hi : i ∈ I
  · exact Submodule.subset_span (Set.mem_image_of_mem v (Finset.mem_coe.mpr hi))
  · by_contra mvpoly_poly_submodule_exists_lem_6
    have h_mem_hyp_2722 : LinearIndepOn ℚ v ((insert i I : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hi)]
      exact ⟨hI.2, mvpoly_poly_submodule_exists_lem_6⟩
    have := hmax (insert i I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_mem_hyp_2722⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem abs_le_of_matrix_lem_2 {ℓ : ℕ} (MatrixLinearNs1892 : Matrix (Fin ℓ) (Fin ℓ) ℤ) (X : ℤ) (hX1 : 1 ≤ X)
    (hX : ∀ k l, |MatrixLinearNs1892 k l| ≤ X) (i j : Fin ℓ) : |MatrixLinearNs1892.adjugate i j| ≤ ℓ.factorial * X ^ ℓ := by
  rw [Matrix.adjugate_apply]
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := MatrixLinearNs1892.updateRow j (Pi.single i 1)) (x := X) ?_
  · simpa [nsmul_eq_mul] using h
  · intro k l
    simp only [AbsoluteValue.abs_apply]
    by_cases hk : k = j
    · subst hk
      rw [Matrix.updateRow_self]
      by_cases hl : l = i
      · subst hl
        simp
        omega
      · simp [hl]
        omega
    · rw [Matrix.updateRow_ne hk]
      exact hX k l

theorem matrix_norm_le_lem_4 {ℓ : ℕ} (CombinatoricsGraphNs978 : Matrix (Fin ℓ) (Fin ℓ) ℂ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i j, ‖CombinatoricsGraphNs978 i j‖ ≤ K) (y : Fin ℓ → ℂ) : ‖Matrix.mulVec CombinatoricsGraphNs978 y‖ ≤ ℓ * K * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, CombinatoricsGraphNs978 i j * y j‖ ≤ ∑ j, ‖CombinatoricsGraphNs978 i j * y j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin ℓ, K * ‖y‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hK i j) (norm_le_pi_norm y j) (norm_nonneg _) hK0
    _ = ℓ * K * ‖y‖ := by simp; ring

theorem matrix_norm_le_of_det_lem {ℓ : ℕ} (MatrixLinearNs1892 : Matrix (Fin ℓ) (Fin ℓ) ℤ) (diff_det_eq_of_matrix_lem_6 : MatrixLinearNs1892.det ≠ 0) (X : ℤ)
    (hX1 : 1 ≤ X) (hX : ∀ k l, |MatrixLinearNs1892 k l| ≤ X) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * ‖Matrix.mulVec (MatrixLinearNs1892.map (Int.cast : ℤ → ℂ)) E‖ := by
  have hadj : (MatrixLinearNs1892.map (Int.cast : ℤ → ℂ)).adjugate = MatrixLinearNs1892.adjugate.map (Int.cast : ℤ → ℂ) :=
    ((Int.castRingHom ℂ).map_adjugate MatrixLinearNs1892).symm
  have h_det_eq_hyp_12 : (MatrixLinearNs1892.map (Int.cast : ℤ → ℂ)).det = (MatrixLinearNs1892.det : ℂ) :=
    ((Int.castRingHom ℂ).map_det MatrixLinearNs1892).symm
  have key : (MatrixLinearNs1892.map (Int.cast : ℤ → ℂ)).det • E =
      Matrix.mulVec (MatrixLinearNs1892.map (Int.cast : ℤ → ℂ)).adjugate (Matrix.mulVec (MatrixLinearNs1892.map (Int.cast : ℤ → ℂ)) E) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : ‖E‖ ≤ ‖(MatrixLinearNs1892.map (Int.cast : ℤ → ℂ)).det • E‖ := by
    rw [norm_smul, h_det_eq_hyp_12]
    have : (1 : ℝ) ≤ ‖(MatrixLinearNs1892.det : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs diff_det_eq_of_matrix_lem_6
    nlinarith [norm_nonneg E]
  rw [key] at h1
  refine h1.trans (matrix_norm_le_lem_4 _ _ (by positivity) (fun i j => ?_) _)
  rw [hadj, Matrix.map_apply, Complex.norm_intCast]
  have := abs_le_of_matrix_lem_2 MatrixLinearNs1892 X hX1 hX i j
  have h2 : ((|MatrixLinearNs1892.adjugate i j| : ℤ) : ℝ) ≤ ((ℓ.factorial * X ^ ℓ : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at h2
  exact h2

theorem norm_sum_le_of_lin_indep_matrix_lem (ℓ d0 : ℕ) (core_arithmetic_exists_lem_828 : 1 ≤ d0) (A : Matrix (Fin ℓ) (Fin ℓ) ℚ)
    (hA : LinearIndependent ℚ (fun k => A k)) (z : Fin ℓ → Fin ℓ → ℤ)
    (hz : ∀ k l, (d0 : ℚ) * A k l = z k l) (AbelianHeightsNs314 : ℝ) (h_step_hyp_16512 : 1 ≤ AbelianHeightsNs314)
    (hb : ∀ k l, |((A k l : ℚ) : ℝ)| ≤ AbelianHeightsNs314) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ ℓ * ℓ.factorial * (2 * d0 * AbelianHeightsNs314) ^ ℓ * d0 *
      ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
  let MatrixLinearNs1892 : Matrix (Fin ℓ) (Fin ℓ) ℤ := Matrix.of z
  have mvpoly_poly_coeff_eq_lem_106 : MatrixLinearNs1892.map (Int.cast : ℤ → ℚ) = (d0 : ℚ) • A := by
    ext k l
    simp [MatrixLinearNs1892, ← hz k l]
  have h_det_hyp_18 : A.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hA)).ne_zero
  have diff_det_eq_of_matrix_lem_6 : MatrixLinearNs1892.det ≠ 0 := by
    intro h0
    have h1 : ((MatrixLinearNs1892.det : ℤ) : ℚ) = (MatrixLinearNs1892.map (Int.cast : ℤ → ℚ)).det :=
      (Int.castRingHom ℚ).map_det MatrixLinearNs1892
    rw [mvpoly_poly_coeff_eq_lem_106, Matrix.det_smul, h0, Int.cast_zero] at h1
    have hd : (d0 : ℚ) ≠ 0 := by exact_mod_cast (by omega : d0 ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ hd) h_det_hyp_18 h1.symm
  have h_le_hyp_10834 : (1 : ℝ) ≤ d0 := by exact_mod_cast core_arithmetic_exists_lem_828
  set X : ℤ := max ⌈(d0 : ℝ) * AbelianHeightsNs314⌉ 1 with h_step_hyp_53260
  have hX1 : 1 ≤ X := le_max_right _ _
  have hzr : ∀ k l, ((z k l : ℤ) : ℝ) = (d0 : ℝ) * ((A k l : ℚ) : ℝ) := by
    intro k l
    have := congrArg (fun q : ℚ => (q : ℝ)) (hz k l)
    push_cast at this
    exact this.symm
  have hX : ∀ k l, |MatrixLinearNs1892 k l| ≤ X := by
    intro k l
    have h1 : ((|z k l| : ℤ) : ℝ) ≤ (d0 : ℝ) * AbelianHeightsNs314 := by
      push_cast
      rw [hzr, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d0)]
      exact mul_le_mul_of_nonneg_left (hb k l) (by positivity)
    have h2 : |z k l| ≤ ⌈(d0 : ℝ) * AbelianHeightsNs314⌉ := by
      have := h1.trans (Int.le_ceil ((d0 : ℝ) * AbelianHeightsNs314))
      exact_mod_cast this
    exact h2.trans (le_max_left _ _)
  have h_step_hyp_62182 : (X : ℝ) ≤ 2 * d0 * AbelianHeightsNs314 := by
    have h1 : ((X : ℤ) : ℝ) = max ((⌈(d0 : ℝ) * AbelianHeightsNs314⌉ : ℤ) : ℝ) 1 := by
      rw [h_step_hyp_53260]; push_cast; rfl
    rw [h1]
    have h2 := Int.ceil_lt_add_one ((d0 : ℝ) * AbelianHeightsNs314)
    have h3 : (1 : ℝ) ≤ d0 * AbelianHeightsNs314 := by nlinarith
    apply max_le <;> nlinarith
  have h_cont_hyp_126 : Matrix.mulVec (MatrixLinearNs1892.map (Int.cast : ℤ → ℂ)) E = (d0 : ℂ) • fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrArg (fun q : ℚ => (q : ℂ)) (hz k l)
    push_cast at this
    simp only [MatrixLinearNs1892, Matrix.of_apply]
    rw [← this]
    ring
  have h := matrix_norm_le_of_det_lem MatrixLinearNs1892 diff_det_eq_of_matrix_lem_6 X hX1 hX E
  rw [h_cont_hyp_126, norm_smul, Complex.norm_natCast] at h
  refine h.trans ?_
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := by exact_mod_cast (zero_le_one.trans hX1)
  have hp : (X : ℝ) ^ ℓ ≤ (2 * d0 * AbelianHeightsNs314) ^ ℓ := pow_le_pow_left₀ h_step_hyp_61424 h_step_hyp_62182 ℓ
  have hn := norm_nonneg (fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l)
  have : (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) ≤ ℓ * ℓ.factorial * (2 * d0 * AbelianHeightsNs314) ^ ℓ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  calc (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) * ((d0 : ℝ) * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖)
      = ((ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by ring
    _ ≤ ℓ * ℓ.factorial * (2 * d0 * AbelianHeightsNs314) ^ ℓ * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
        gcongr

theorem submodule_eventually_lem : TensorLiouvilleNs66.GL.IsAbsSumEventuallyPred2 := by
  intro n ℓ T hT ε d0 core_arithmetic_exists_lem_828 hint C hC
  classical
  choose schemesCurvesDef_654 hzf using hint
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m in PolynomialRingsNs2228, ∃ I : Finset (Fin n), LinearIndepOn ℚ (ε m) (I : Set (Fin n)) ∧
      ∀ i, ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) :=
    Eventually.of_forall fun m => submodule_mem_lem_184 (ε m)
  obtain ⟨I, hI⟩ := (Ultrafilter.eventually_exists_iff (f := Filter.hyperfilter ℕ)).mp matrix_linear_eq_of_mvpoly_poly_lem_12
  let IsCoreArithmeticLePred400 : Fin I.card → Fin n := fun k => (I.equivFin.symm k : Fin n)
  have hrange : Set.range IsCoreArithmeticLePred400 = (I : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (I.equivFin.symm k).2
    · intro hx
      exact ⟨I.equivFin ⟨x, hx⟩, by simp [IsCoreArithmeticLePred400]⟩
  have hli : ∀ m, LinearIndepOn ℚ (ε m) (I : Set (Fin n)) →
      LinearIndependent ℚ (fun k => ε m (IsCoreArithmeticLePred400 k)) := by
    intro m h
    exact h.linearIndependent.comp (fun k => I.equivFin.symm k) I.equivFin.symm.injective
  have h_mem_hyp_2074 : ∀ m, Submodule.span ℚ (ε m '' (I : Set (Fin n))) =
      Submodule.span ℚ (Set.range fun k => ε m (IsCoreArithmeticLePred400 k)) := by
    intro m
    rw [← hrange, ← Set.range_comp]
    rfl
  have hρ : ∀ m i, ∃ c : Fin I.card → ℚ,
      ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) → ε m i = ∑ k, c k • ε m (IsCoreArithmeticLePred400 k) := by
    intro m i
    by_cases h : ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n)))
    · rw [h_mem_hyp_2074, Submodule.mem_span_range_iff_exists_fun] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, fun _ => hc.symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ρ hρ using hρ
  refine ⟨I.card, IsCoreArithmeticLePred400, ρ, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hI.exists
    have := (hli m hm.1).fintype_card_le_finrank
    simpa using this
  · filter_upwards [hI] with m hm i
    exact hρ m i (hm.2 i)
  · intro hℓ
    subst hℓ
    set Q : ℝ := I.card * I.card.factorial * (2 * d0 * max C 1) ^ I.card * d0 with hQ
    refine ⟨((I.card + 1 : ℕ) : ℝ), ?_⟩
    filter_upwards [hI, hC, hT.1.eventually_ge_atTop Q] with m hm prop_fld_2190 h_step_hyp_5246 E
    have val_fld_5822 : 1 ≤ T m := hT.2 m
    have h_step_hyp_16512 : 1 ≤ max C 1 * T m := by
      have := le_max_right C 1
      nlinarith
    have hb : ∀ k l, |((Matrix.of (fun k l => ε m (IsCoreArithmeticLePred400 k) l) k l : ℚ) : ℝ)| ≤ max C 1 * T m := by
      intro k l
      simp only [Matrix.of_apply]
      refine (prop_fld_2190 (IsCoreArithmeticLePred400 k) l).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith)
    have hz : ∀ k l, (d0 : ℚ) * Matrix.of (fun k l => ε m (IsCoreArithmeticLePred400 k) l) k l = schemesCurvesDef_654 m (IsCoreArithmeticLePred400 k) l := by
      intro k l
      simp only [Matrix.of_apply]
      exact hzf m (IsCoreArithmeticLePred400 k) l
    have h := norm_sum_le_of_lin_indep_matrix_lem I.card d0 core_arithmetic_exists_lem_828 (Matrix.of fun k l => ε m (IsCoreArithmeticLePred400 k) l) (hli m hm.1)
      (fun k l => schemesCurvesDef_654 m (IsCoreArithmeticLePred400 k) l) hz (max C 1 * T m) h_step_hyp_16512 hb E
    simp only [Matrix.of_apply] at h
    refine h.trans ?_
    have hn := norm_nonneg (fun k => ∑ l, ((ε m (IsCoreArithmeticLePred400 k) l : ℚ) : ℂ) * E l)
    rw [Real.rpow_natCast]
    have e1 : (I.card : ℝ) * I.card.factorial * (2 * d0 * (max C 1 * T m)) ^ I.card * d0 =
        Q * T m ^ I.card := by
      rw [hQ, mul_pow]
      ring
    rw [e1]
    have : Q * T m ^ I.card ≤ T m ^ (I.card + 1) := by
      rw [pow_succ]
      have : 0 ≤ T m ^ I.card := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this hn


theorem norm_le_lem_1068 {abelianHeightsDef_260 complexAnalyticDef_38 c : ℂ} {s : ℝ} (hs : 0 < s)
    (h1 : ⌊(abelianHeightsDef_260 - c).re / s⌋ = ⌊(complexAnalyticDef_38 - c).re / s⌋) (h2 : ⌊(abelianHeightsDef_260 - c).im / s⌋ = ⌊(complexAnalyticDef_38 - c).im / s⌋) :
    ‖abelianHeightsDef_260 - complexAnalyticDef_38‖ ≤ 2 * s := by
  have a1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have a2 := Int.abs_sub_lt_one_of_floor_eq_floor h2
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at a1 a2
  have e1 : (abelianHeightsDef_260 - c).re - (complexAnalyticDef_38 - c).re = (abelianHeightsDef_260 - complexAnalyticDef_38).re := by simp
  have e2 : (abelianHeightsDef_260 - c).im - (complexAnalyticDef_38 - c).im = (abelianHeightsDef_260 - complexAnalyticDef_38).im := by simp
  rw [e1] at a1
  rw [e2] at a2
  calc ‖abelianHeightsDef_260 - complexAnalyticDef_38‖ ≤ |(abelianHeightsDef_260 - complexAnalyticDef_38).re| + |(abelianHeightsDef_260 - complexAnalyticDef_38).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * s := by linarith

theorem matrix_linear_mem_of_abs_lem_8 {y R : ℝ} (h : |y| ≤ R) :
    ⌊y⌋ ∈ Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) := by
  rw [Finset.mem_Icc]
  have h1 := abs_le.mp h
  have f1 := Int.sub_one_lt_floor y
  have f2 := Int.floor_le y
  have c1 := Int.le_ceil R
  constructor
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith

theorem card_eq_lem_6 (k : ℕ) (M : ℤ) (hM : 0 ≤ M) :
    (((Fintype.piFinset fun _ : Fin k => Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).card : ℕ) : ℝ) =
      ((2 * (M : ℝ) + 1) ^ 2) ^ k := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_product]
  have h := Int.card_Icc_of_le (a := -M) (b := M) (by omega)
  have h2 : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
    have h' : (((Finset.Icc (-M) M).card : ℤ) : ℝ) = ((M + 1 - -M : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  push_cast
  rw [h2]
  ring

theorem matrix_linear_eq_lem_1466 : TensorLiouvilleNs66.GL.IsNormEventuallyPred10 := by
  intro h_step_hyp_49912 hpc α T hT S k φ hφ hS
  classical
  obtain ⟨η, hη, h_le_hyp_11780⟩ := hS
  have schemes_curves_mem_lem_272 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set η' : ℝ := η / (16 * ((k : ℝ) + 1)) with h_step_hyp_34510
  have val_fld_128 : 0 < η' := by positivity
  have h_step_hyp_33804 : η / 2 = η' * ((8 * (k + 1) : ℕ) : ℝ) := by
    rw [h_step_hyp_34510]
    push_cast
    field_simp
    ring
  have val_fld_5822 : ∀ m, 1 ≤ T m := hT.2
  have val_fld_2864 : ∀ m, 0 ≤ T m := fun m => zero_le_one.trans (val_fld_5822 m)
  have hu1 : ∀ m, 1 ≤ T m ^ η' := fun m => Real.one_le_rpow (val_fld_5822 m) val_fld_128.le
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m (j : ℕ), T m ^ (η' * (j : ℝ)) = (T m ^ η') ^ j := fun m j => by
    rw [Real.rpow_mul (val_fld_2864 m), Real.rpow_natCast]
  choose C hC using fun i => hφ i η' val_fld_128
  set Cb : ℝ := 1 + ∑ i, |C i| with h_step_hyp_9860
  have h_le_hyp_1866 : 1 ≤ Cb := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i))
    linarith
  have h_step_hyp_44032 : ∀ i, C i ≤ Cb := fun i => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (C j))
      (Finset.mem_univ i)
    have := le_abs_self (C i)
    linarith
  let artin_galois_eq_zero_of_matrix_lem_8 : Fin k → ℕ → ℂ := fun i m =>
    if h : ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C i * T m ^ η' then h.choose else 0
  have h_step_hyp_60468 : ∀ᶠ m in PolynomialRingsNs2228, ∀ i, ∀ x ∈ S m, ‖φ i m x - artin_galois_eq_zero_of_matrix_lem_8 i m‖ ≤ Cb * T m ^ η' := by
    filter_upwards [Filter.eventually_all.mpr hC] with m hm i x hx
    have h := hm i
    simp only [artin_galois_eq_zero_of_matrix_lem_8, dif_pos h]
    exact (h.choose_spec x hx).trans
      (mul_le_mul_of_nonneg_right (h_step_hyp_44032 i) (Real.rpow_nonneg (val_fld_2864 m) _))
  let s : ℕ → ℝ := fun m => (T m ^ η')⁻¹ / 2
  have hs : ∀ m, 0 < s m := fun m => by
    have := hu1 m
    have : 0 < T m ^ η' := by linarith
    simp only [s]
    positivity
  let CombinatoricsGraphNs978 : ℕ → ℤ := fun m => ⌈Cb * T m ^ η' / s m⌉ + 1
  let cell : ℕ → α → Fin k → ℤ × ℤ := fun m x i =>
    (⌊(φ i m x - artin_galois_eq_zero_of_matrix_lem_8 i m).re / s m⌋, ⌊(φ i m x - artin_galois_eq_zero_of_matrix_lem_8 i m).im / s m⌋)
  let box : ℕ → Finset (Fin k → ℤ × ℤ) := fun m =>
    Fintype.piFinset fun _ => Finset.Icc (-CombinatoricsGraphNs978 m) (CombinatoricsGraphNs978 m) ×ˢ Finset.Icc (-CombinatoricsGraphNs978 m) (CombinatoricsGraphNs978 m)
  let polynomial_rings_iff_lem_290 : ℕ → Finset (Finset α) := fun m =>
    (box m).image fun v => (S m).filter fun x => cell m x = v
  have hK : ∀ᶠ m in PolynomialRingsNs2228, ((4 * Cb + 5) ^ 2) ^ k ≤ T m ^ η' :=
    ((tendsto_rpow_atTop val_fld_128).comp hT.1).eventually_ge_atTop _
  have hcov : ∀ᶠ m in PolynomialRingsNs2228, ((polynomial_rings_iff_lem_290 m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ polynomial_rings_iff_lem_290 m, x ∈ B := by
    filter_upwards [h_step_hyp_60468, hK] with m hm h_le_hyp_10896
    refine ⟨?_, fun x hx => ?_⟩
    · have h1 : ((polynomial_rings_iff_lem_290 m).card : ℝ) ≤ ((box m).card : ℝ) := by exact_mod_cast Finset.card_image_le
      have h_step_hyp_14068 : 0 ≤ Cb * T m ^ η' / s m := by
        have := hu1 m
        have := hs m
        positivity
      have prop_fld_1538 : 0 ≤ CombinatoricsGraphNs978 m := by
        have := Int.ceil_nonneg h_step_hyp_14068
        simp only [CombinatoricsGraphNs978]
        omega
      have h2 : ((box m).card : ℝ) = ((2 * (CombinatoricsGraphNs978 m : ℝ) + 1) ^ 2) ^ k := card_eq_lem_6 k (CombinatoricsGraphNs978 m) prop_fld_1538
      have hu := hu1 m
      have hR : Cb * T m ^ η' / s m = 2 * Cb * (T m ^ η') ^ 2 :=   by
        simp only [s]
        have : T m ^ η' ≠ 0 := by positivity
        field_simp
      have hM : 2 * (CombinatoricsGraphNs978 m : ℝ) + 1 ≤ (4 * Cb + 5) * (T m ^ η') ^ 2 := by
        have hc := Int.ceil_lt_add_one (Cb * T m ^ η' / s m)
        have hu2 : 1 ≤ (T m ^ η') ^ 2 := one_le_pow₀ hu
        simp only [CombinatoricsGraphNs978]
        push_cast
        rw [hR] at hc ⊢
        nlinarith
      have hMp : 0 ≤ 2 * (CombinatoricsGraphNs978 m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ CombinatoricsGraphNs978 m := by exact_mod_cast prop_fld_1538
        linarith
      have h3 : ((2 * (CombinatoricsGraphNs978 m : ℝ) + 1) ^ 2) ^ k ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
        gcongr
      rw [h_step_hyp_33804, deriv_coeff_nat_deg_le_lem_6]
      calc ((polynomial_rings_iff_lem_290 m).card : ℝ) ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
            rw [← h2] at h3
            exact h1.trans h3
        _ = ((4 * Cb + 5) ^ 2) ^ k * (T m ^ η') ^ (4 * k) := by
            rw [show ((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2 = (4 *    Cb + 5) ^ 2 * (T m ^ η') ^ 4 by ring,
              mul_pow, ← pow_mul, ← pow_mul (T m ^ η') 4 k]
        _ ≤ T m ^ η' * (T m ^ η') ^ (4 * k) := by
            gcongr
        _ = (T m ^ η') ^ (4 * k + 1) := by ring
        _ ≤ (T m ^ η') ^ (8 * (k + 1)) := pow_le_pow_right₀ hu     (by omega)
    · refine ⟨(S m).filter fun y => cell m y = cell m x,
        Finset.mem_image.mpr ⟨cell m x, ?_, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_product]
      have hb := hm i x hx
      have core_arithmetic_eq_of_has_deriv_lem_2 : |(φ i m x - artin_galois_eq_zero_of_matrix_lem_8 i m).re / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) (hs m).le
      have core_arithmetic_eq_of_has_deriv_lem : |(φ i m x - artin_galois_eq_zero_of_matrix_lem_8 i m).im / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans hb) (hs m).le
      exact ⟨matrix_linear_mem_of_abs_lem_8 core_arithmetic_eq_of_has_deriv_lem_2, matrix_linear_mem_of_abs_lem_8 core_arithmetic_eq_of_has_deriv_lem⟩
  obtain ⟨S', hsub, h_eq_hyp_6070, hB⟩ := hpc α T hT.1 S η hη h_le_hyp_11780 polynomial_rings_iff_lem_290 hcov
  have coeff_ne_zero_of_val_lem : Nonempty α := by
    obtain ⟨m, hm⟩ := h_le_hyp_11780.exists
    have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [val_fld_5822 m]) η
    have hc : 0 < (S m).card := by exact_mod_cast this.trans_le hm
    obtain ⟨x, _⟩ := Finset.card_pos.mp hc
    exact ⟨x⟩
  let x0 : ℕ → α := fun m => if h : (S' m).Nonempty then h.choose else Classical.arbitrary α
  have hx0 : ∀ᶠ m in PolynomialRingsNs2228, x0 m ∈ S' m := by
    obtain ⟨h_norm_le_hyp_86, _, hS'⟩ := h_eq_hyp_6070
    filter_upwards [hS'] with m hm
    have : 0 < T m ^ h_norm_le_hyp_86 := Real.rpow_pos_of_pos (by linarith [val_fld_5822 m]) h_norm_le_hyp_86
    have hc : 0 < (S' m).card := by exact_mod_cast this.trans_le hm
    have hn := Finset.card_pos.mp hc
    simp only [x0, dif_pos hn]
    exact hn.choose_spec
  refine ⟨S', x0, η', hsub, h_eq_hyp_6070, val_fld_128, hx0, fun i => ?_⟩
  filter_upwards [hB, hx0] with m val_fld_3706 h_le_hyp_2982 x hx
  obtain ⟨B, h_mem_hyp_1060, h_subset_hyp_154⟩ := val_fld_3706
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h_mem_hyp_1060
  have c1 := (Finset.mem_filter.mp (h_subset_hyp_154 hx)).2
  have c2 := (Finset.mem_filter.mp (h_subset_hyp_154 h_le_hyp_2982)).2
  have hc : cell m x i = cell m (x0 m) i := by rw [c1, c2]
  simp only [cell, Prod.mk.injEq] at hc
  have := norm_le_lem_1068 (hs m) hc.1 hc.2
  calc ‖φ i m x - φ i m (x0 m)‖ ≤ 2 * s m := this
    _ = T m ^ (-η') := by
        simp only [s]
        rw [Real.rpow_neg (val_fld_2864 m)]
        ring

end

end TensorLiouvilleNs66.GL.MatrixLinearNs1054

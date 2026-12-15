import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428AnalyticExpNorm
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428

namespace MatrixLinearNs926
variable {g : ℕ}

lemma matrix_det_eq_lem_220 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (-A).det := by
      rw [det_neg]; intro hu; apply h
      rw [isUnit_iff_ne_zero] at hu ⊢; exact right_ne_zero_of_mul hu
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

def matrixDef_358 (γ : IsMultiplicativeSpectrumPoint g) : IsMultiplicativeSpectrumPoint g :=
  ⟨-γ.1, by
    have h := γ.2
    rw [SymplecticGroup.mem_iff] at h ⊢
    simp only [transpose_neg, neg_mul, mul_neg, neg_neg]; exact h⟩

lemma matrix_linear_eq_lem_2832 (A : AbelianHeightsNs14 g ℤ) : (-A).map (Int.cast : ℤ → ℂ) = -(A.map (Int.cast : ℤ → ℂ)) := by
  ext i j; simp

lemma matrix_det_ne_zero_lem (A : AbelianHeightsNs14 g ℤ) (τ : ArtinGaloisNs1088 g) : den (-A) τ = -den A τ := by
  unfold den; rw [matrix_linear_eq_lem_2832]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, neg_add]

lemma polynomial_rings_eq_lem_5172 (A : AbelianHeightsNs14 g ℤ) (τ : ArtinGaloisNs1088 g) : arithmeticAction (-A) τ = arithmeticAction A τ := by
  unfold arithmeticAction; rw [matrix_det_ne_zero_lem, matrix_det_eq_lem_220, matrix_linear_eq_lem_2832]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, ← neg_add, neg_mul_neg]

lemma matrix_linear_eq_lem_9064 {N d : ℕ} {A B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N A B) (hd : d ∣ N) : TensorLiouvilleNs68 d A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)

lemma shift (M : ℕ) (hM : 0 < M) (A : AbelianHeightsNs14 g ℤ) (hA : TensorLiouvilleNs68 (2 * M ^ 2) A 1) (c : MatrixLinearNs1568 g M) :
    ∃ k : PolynomialRingsNs1822 g → ℤ, A.map (Int.cast : ℤ → ℂ) *ᵥ (fun i => (((c i : ℕ) : ℤ) : ℂ) / M) =
      fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
  choose q hq using hA
  have prop_fld_1538 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA' : ∀ i j, (A i j : ℂ) = (((1 : AbelianHeightsNs14 g ℤ) i j : ℤ) : ℂ) + 2 * (M : ℂ) ^ 2 * (q i j : ℂ) := by
    intro i j
    have h := hq i j
    rw [Matrix.sub_apply] at h
    have h' : A i j = (1 : AbelianHeightsNs14 g ℤ) i j + 2 * (M : ℤ) ^ 2 * q i j := by push_cast at h; linarith
    rw [h']; push_cast; ring
  refine ⟨fun i => ∑ j, q i j * ((c j : ℕ) : ℤ), ?_⟩
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, hA', add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j, (((1 : AbelianHeightsNs14 g ℤ) i j : ℤ) : ℂ) * ((((c j : ℕ) : ℤ) : ℂ) / M) = (((c i : ℕ) : ℤ) : ℂ) / M := by
    simp [Matrix.one_apply]
  rw [h1]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

end MatrixLinearNs926

open MatrixLinearNs926 in
theorem matrix_linear_eq_lem_5036 (val_fld_2852 : IsMatrixDerivMemPred2) (val_fld_170 : IsComplexAnalyticLtPred) (val_fld_4216 : IsComplexAnalyticExistsPred36) {g M : ℕ} (hM : 0 < M) (h_ne_hyp_404 : 2 ∣ M)
    (γ : IsMultiplicativeSpectrumPoint g) (hγ : TensorLiouvilleNs68 (2 * M ^ 2) γ.1 1) (v : complexAnalyticDef_90 g) (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c : MatrixLinearNs1568 g M,
      artinGaloisDef_1422 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) = κ * artinGaloisDef_1422 (sym (complexAnalyticDef_36 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) ∧
      den γ.1 (sym v) *ᵥ sumDef_598 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        κ • sumDef_598 (sym (complexAnalyticDef_36 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) := by
  have h4 : (4 : ℕ) ∣ 2 * M ^ 2 := by
    obtain ⟨k, rfl⟩ := h_ne_hyp_404; exact ⟨2 * k ^ 2, by ring⟩
  obtain ⟨κ, hκ, h⟩ := val_fld_4216 g γ (matrix_linear_eq_lem_9064 hγ h4) v core_arithmetic_eq_lem_15176
  refine ⟨κ, hκ, fun c => ?_⟩
  have hx : (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M := by
    funext i; simp
  obtain ⟨k, hk⟩ := shift M hM γ.1 hγ c
  obtain ⟨h1, h2⟩ := h (fun i => ((c i : ℕ) : ℂ) / M)
  obtain ⟨e1, e2⟩ := val_fld_170 g M (sym (complexAnalyticDef_36 γ v)) (fun i => ((c i : ℕ) : ℤ)) k hM
  have hs : complexAnalyticDef_30 ℂ γ *ᵥ (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
    rw [hx]; exact hk
  rw [hs] at h1 h2
  rw [e1, ← hx] at h1
  rw [e2, ← hx] at h2
  exact ⟨h1, h2⟩

namespace MatrixLinearNs926
variable {g : ℕ}

lemma det_ne_zero_of_submodule_lem {ι : Type} (w : ι → Fin g → ℂ)
    (hw : Submodule.span ℂ (Set.range w) = ⊤) : ∃ y : Fin g → ι, (of fun j a => w (y a) j).det ≠ 0 := by
  obtain ⟨κ, a, -, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' ℂ w
  rw [hw] at mvpoly_poly_submodule_exists_lem_6
  let b := Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6.ge
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨a ∘ e.symm, ?_⟩
  have h_lin_indep_hyp_58 : LinearIndependent ℂ (fun i => w (a (e.symm i))) := hli.comp e.symm e.symm.injective
  have hu : IsUnit (of fun i => w (a (e.symm i))) := linearIndependent_rows_iff_isUnit.1 h_lin_indep_hyp_58
  have h : (of fun j a' => w ((a ∘ e.symm) a') j) = (of fun i => w (a (e.symm i)))ᵀ := by ext; rfl
  rw [h, det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

lemma matrix_linear_ne_zero_of_submodule_lem_2 {ι : Type} (w : ι → Fin g → ℂ) :
    Submodule.span ℂ (Set.range w) = ⊤ ∨ ∃ ξ : Fin g → ℂ, ξ ≠ 0 ∧ ∀ i, w i ⬝ᵥ ξ = 0 := by
  rcases eq_or_ne (Submodule.span ℂ (Set.range w)) ⊤ with h | h
  · exact Or.inl h
  · right
    obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hfx : ∀ x, f x = x ⬝ᵥ fun j => f fun k => if j = k then 1 else 0 := by
      intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp [dotProduct, smul_eq_mul]
    refine ⟨fun j => f fun k => if j = k then 1 else 0, ?_, fun i => ?_⟩
    · intro h0; apply core_arithmetic_eq_zero_lem_46
      refine LinearMap.ext fun x => ?_
      rw [hfx, h0, dotProduct_zero]; rfl
    · rw [← hfx]; exact hf (Submodule.subset_span ⟨i, rfl⟩)

lemma matrix_linear_eq_lem_12596 (τ : ArtinGaloisNs1088 g) (hτ : τ ∈ absDef_314 g) (ξ : Fin g → ℂ) :
    ∃ η₁ η₂ : Fin g → ℝ, ∀ j, ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j = ξ j := by
  set Y := τ.map im
  set X := τ.map re
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.2 hτ.2.det_pos.ne'
  set η₂ : Fin g → ℝ := -(Y⁻¹ *ᵥ fun j => (ξ j).im)
  have h_step_hyp_18690 : Y *ᵥ η₂ = -(fun j => (ξ j).im) := by
    simp only [η₂, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨fun j => (ξ j).re + (X *ᵥ η₂) j, η₂, fun j => ?_⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).re = (X *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.re_sum, X]
  have core_arithmetic_eq_of_has_deriv_lem : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).im = (Y *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.im_sum, Y]
  apply Complex.ext
  · rw [sub_re, core_arithmetic_eq_of_has_deriv_lem_2, ofReal_re]; ring
  · rw [sub_im, core_arithmetic_eq_of_has_deriv_lem, h_step_hyp_18690, ofReal_im]; simp

lemma matrix_eq_lem_746 {R : Type} [CommRing R] (u : Fin g ⊕ Fin g → R) :
    Matrix.J (Fin g) R *ᵥ u = Sum.elim (fun j => -u (.inr j)) (fun j => u (.inl j)) := by
  funext i
  cases i <;> simp [Matrix.J, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]

lemma combinatorics_graph_eq_lem_2566 (τ : ArtinGaloisNs1088 g) (z : artinGaloisDef_1040 g → ℝ) : IsArtinGaloisLePred46 τ z = artinGaloisDef_1422 τ (fun i => ((z i : ℝ) : ℂ)) := by
  unfold IsArtinGaloisLePred46 artinGaloisDef_1422 matrixLinearDef_320
  dsimp only
  congr 1; funext n
  congr 1
  have hu : (fun j => ((n j : ℤ) : ℂ) + -((z (.inr j) : ℝ) : ℂ)) = fun j => ((n j : ℤ) : ℂ) - ((z (.inr j) : ℝ) : ℂ) := by
    funext j; ring
  rw [hu]
  have h2 : (fun j => -((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ)) =
      -((fun j => ((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ))) := by
    simp [dotProduct]
  rw [h2]; ring

end MatrixLinearNs926

namespace MatrixLinearNs926
variable {g : ℕ}

lemma has_deriv_eq_lem_84 (val_fld_2852 : IsMatrixDerivMemPred2) (M : ℕ) (v : complexAnalyticDef_90 g) (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) (c : MatrixLinearNs1568 g M) (η : artinGaloisDef_1040 g → ℝ) :
    HasDerivAt (fun t : ℝ => convex_measure_eq_lem_120 M (sym v) (0 + t • η) c)
      (-(2 * Real.pi * I) * ((fun i => ((η i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ
        (fromRows (sym v) (1 : ArtinGaloisNs1088 g) *ᵥ sumDef_598 (sym v) (fun i => ((c i : ℕ) : ℂ) / M)))) 0 := by
  set τ := sym v
  set matrixLinearDef_1328 : artinGaloisDef_1040 g → ℝ := fun i => ((c i : ℕ) : ℝ) / M with hxr
  set wittSubspaceDef_1026 : PolynomialRingsNs1822 g → ℂ := fun i => ((c i : ℕ) : ℂ) / M with hxc
  set mvpolyPolyAbsDef_18 : PolynomialRingsNs1822 g → ℂ := fun i => ((η i : ℝ) : ℂ) with h_step_hyp_33820
  set a : ℝ := matrixLinearDef_1328 ⬝ᵥ J (Fin g) ℝ *ᵥ η with ha
  set K : ℂ := 2 * Real.pi * I * (-(a : ℂ) / 2) with hK
  obtain ⟨-, hv'⟩ := val_fld_2852 g
  obtain ⟨hA, -, hD, -⟩ := hv' v core_arithmetic_eq_lem_15176 wittSubspaceDef_1026
  have hd : DifferentiableAt ℂ (artinGaloisDef_1422 τ) wittSubspaceDef_1026 :=
    (hA.comp (analyticAt_const.prod analyticAt_id) : AnalyticAt ℂ (fun y => artinGaloisDef_1422 τ y) wittSubspaceDef_1026).differentiableAt
  have h_mem_hyp_2336 : HasDerivAt (fun t : ℝ => wittSubspaceDef_1026 + t • mvpolyPolyAbsDef_18) mvpolyPolyAbsDef_18 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const mvpolyPolyAbsDef_18).const_add wittSubspaceDef_1026
  have h_step_hyp_7972 : HasDerivAt (fun t : ℝ => artinGaloisDef_1422 τ (wittSubspaceDef_1026 + t • mvpolyPolyAbsDef_18)) (fderiv ℂ (artinGaloisDef_1422 τ) wittSubspaceDef_1026 mvpolyPolyAbsDef_18) 0 :=
    (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 h_mem_hyp_2336 (by simp)
  have hph : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * K)) K 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const K).cexp
  have H := hph.mul h_step_hyp_7972
  have h_eq_hyp_9734 : (fun t : ℝ => convex_measure_eq_lem_120 M τ (0 + t • η) c) =
      fun t : ℝ => exp ((t : ℂ) * K) * artinGaloisDef_1422 τ (wittSubspaceDef_1026 + t • mvpolyPolyAbsDef_18) := by
    funext t
    simp only [convex_measure_eq_lem_120, core_arithmetic_le_lem_36, combinatorics_graph_eq_lem_2566]
    congr 1
    · unfold ex; congr 1
      rw [zero_add, mulVec_smul, dotProduct_smul, smul_eq_mul, ← hxr, ← ha, hK]
      push_cast; ring
    · congr 1; funext i
      simp [hxc, h_step_hyp_33820]
  rw [h_eq_hyp_9734]
  convert H using 1
  rw [hD]
  have hB : mvpolyPolyAbsDef_18 ⬝ᵥ J (Fin g) ℂ *ᵥ wittSubspaceDef_1026 = -(a : ℂ) := by
    rw [ha, matrix_eq_lem_746, matrix_eq_lem_746]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h_step_hyp_33820, hxc, hxr]
    push_cast
    rw [← sub_eq_zero]
    simp only [mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro j _; ring
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hB]
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, zero_smul, add_zero, smul_eq_mul, hK]
  ring

lemma sum_eq_lem_20 (τ : ArtinGaloisNs1088 g) (hτ : τ.IsSymm) (η₁ η₂ : Fin g → ℝ) (w : Fin g → ℂ) :
    (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ (fromRows τ (1 : ArtinGaloisNs1088 g) *ᵥ w) =
      -(w ⬝ᵥ fun j => ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) := by
  have e : (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) =
      Sum.elim (fun j => ((η₁ j : ℝ) : ℂ)) (fun j => ((η₂ j : ℝ) : ℂ)) := by
    funext i; cases i <;> rfl
  have hf : fromRows τ (1 : ArtinGaloisNs1088 g) *ᵥ w = Sum.elim (τ *ᵥ w) w := by
    funext i; cases i <;> simp [mulVec, dotProduct, Matrix.one_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  rw [e, hf, matrix_eq_lem_746]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hd : ∀ p q r s : Fin g → ℂ, Sum.elim p q ⬝ᵥ Sum.elim r s = p ⬝ᵥ r + q ⬝ᵥ s := by
    intro p q r s; simp [dotProduct, Fintype.sum_sum_type]
  rw [hd, dotProduct_mulVec, ← mulVec_transpose, hτ.eq]
  simp only [dotProduct]
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro j _; ring

lemma det_ne_zero_lem_124 (val_fld_3134 : MvpolyPolyIdealStruct148) (val_fld_2852 : IsMatrixDerivMemPred2) {M : ℕ} (hM : 0 < M) (h_ne_hyp_404 : 2 ∣ M) (v : complexAnalyticDef_90 g) (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) :
    ∃ y : Fin g → MatrixLinearNs1568 g M, (of fun j a => sumDef_598 (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 := by
  rcases matrix_linear_ne_zero_of_submodule_lem_2 (fun c : MatrixLinearNs1568 g M => sumDef_598 (sym v) (fun i => ((c i : ℕ) : ℂ) / M)) with h | ⟨ξ, hξ, hw⟩
  · exact det_ne_zero_of_submodule_lem _ h
  · exfalso
    have hτ : sym v ∈ absDef_314 g := core_arithmetic_eq_lem_15176
    obtain ⟨η₁, η₂, hη⟩ := matrix_linear_eq_lem_12596 (sym v) hτ ξ
    have h_step_hyp_30254 : (fun j => ((η₁ j : ℝ) : ℂ) - (sym v *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) = ξ := funext hη
    have hF := (val_fld_3134 g M hM h_ne_hyp_404 (sym v) hτ).2.2.1 0 (Sum.elim η₁ η₂) 0 (fun c => by
      have := has_deriv_eq_lem_84 val_fld_2852 M v core_arithmetic_eq_lem_15176 c (Sum.elim η₁ η₂)
      rw [sum_eq_lem_20 (sym v) hτ.1, h_step_hyp_30254, hw c] at this
      simpa using this)
    apply hξ
    funext j
    rw [← hη j]
    have h1 : η₁ = 0 := funext fun k => by simpa using congrFun hF (.inl k)
    have h2 : η₂ = 0 := funext fun k => by simpa using congrFun hF (.inr k)
    subst h1 h2
    simp [mulVec, dotProduct]

end MatrixLinearNs926

theorem matrix_linear_eq_lem_6638 : IsComplexAnalyticEqPred210 := by
  intro val_fld_3134 val_fld_2852 val_fld_170 val_fld_4216 g M hM h_ne_hyp_404
  refine ⟨fun v core_arithmetic_eq_lem_15176 => MatrixLinearNs926.det_ne_zero_lem_124 val_fld_3134 val_fld_2852 hM h_ne_hyp_404 v core_arithmetic_eq_lem_15176, ?_⟩
  intro γ ε hε hγ v core_arithmetic_eq_lem_15176 c₀ c
  have h_step_hyp_55310 : ∀ τ : ArtinGaloisNs1088 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ = artinGaloisDef_1422 τ (fun i => ((c₀ i : ℕ) : ℂ) / M) := by
    intro τ; unfold matrix_linear_eq_zero_of_mvpoly_poly_lem_124; rw [(val_fld_2852 g).1]; congr 1; funext i; push_cast; rfl
  rcases hε with rfl | rfl
  · have hγ' : TensorLiouvilleNs68 (2 * M ^ 2) γ.1 1 := by simpa using hγ
    obtain ⟨κ, -, h⟩ := matrix_linear_eq_lem_5036 val_fld_2852 val_fld_170 val_fld_4216 hM h_ne_hyp_404 γ hγ' v core_arithmetic_eq_lem_15176
    rw [h_step_hyp_55310, h_step_hyp_55310, (h c₀).1, (h c).2, smul_smul]
    congr 1; push_cast; ring
  · have hγ' : TensorLiouvilleNs68 (2 * M ^ 2) (MatrixLinearNs926.matrixDef_358 γ).1 1 := by
      intro i j
      have h0 := hγ i j
      have e : ((MatrixLinearNs926.matrixDef_358 γ).1 - 1) i j = -((γ.1 - (-1 : ℤ) • 1) i j) := by
        simp [MatrixLinearNs926.matrixDef_358, Matrix.sub_apply]; ring
      rw [e]; exact (dvd_neg).2 h0
    obtain ⟨κ, -, h⟩ := matrix_linear_eq_lem_5036 val_fld_2852 val_fld_170 val_fld_4216 hM h_ne_hyp_404 (MatrixLinearNs926.matrixDef_358 γ) hγ' v core_arithmetic_eq_lem_15176
    have hact : complexAnalyticDef_36 (MatrixLinearNs926.matrixDef_358 γ) v = complexAnalyticDef_36 γ v := by
      unfold complexAnalyticDef_36; show mvpolyPolySuppDef_10 (arithmeticAction (-γ.1) (sym v)) = mvpolyPolySuppDef_10 (arithmeticAction γ.1 (sym v)); rw [MatrixLinearNs926.polynomial_rings_eq_lem_5172]
    have hden : den (MatrixLinearNs926.matrixDef_358 γ).1 (sym v) = -den γ.1 (sym v) := MatrixLinearNs926.matrix_det_ne_zero_lem γ.1 (sym v)
    rw [hact, hden] at h
    have h2 := (h c).2
    rw [neg_mulVec] at h2
    have h3 : den γ.1 (sym v) *ᵥ sumDef_598 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        -(κ • sumDef_598 (sym (complexAnalyticDef_36 γ v)) (fun i => ((c i : ℕ) : ℂ) / M)) := by rw [← h2, neg_neg]
    rw [h_step_hyp_55310, h_step_hyp_55310, (h c₀).1, h3, smul_neg, smul_smul, ← neg_smul]
    congr 1; push_cast; ring

end OptimalSubvarieties.MatrixLinearNs1428

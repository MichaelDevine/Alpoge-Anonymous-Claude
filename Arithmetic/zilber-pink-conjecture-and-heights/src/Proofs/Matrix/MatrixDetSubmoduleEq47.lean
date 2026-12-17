import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix7
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475

namespace MatrixDetNs18
variable {g : ℕ}

lemma eq_of_matrix_complex_lem_194 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (-A).det := by
      rw [det_neg]; intro hu; apply h
      rw [isUnit_iff_ne_zero] at hu ⊢; exact right_ne_zero_of_mul hu
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

def auxDef_4535 (γ : aux_sym_5458 g) : aux_sym_5458 g :=
  ⟨-γ.1, by
    have h := γ.2
    rw [SymplecticGroup.mem_iff] at h ⊢
    simp only [transpose_neg, neg_mul, mul_neg, neg_neg]; exact h⟩

lemma complex_eq_lem_165 (A : AuxNs196 g ℤ) : (-A).map (Int.cast : ℤ → ℂ) = -(A.map (Int.cast : ℤ → ℂ)) := by
  ext i j; simp

lemma aux_eq_lem_227 (A : AuxNs196 g ℤ) (τ : aux_sym_3628 g) : den (-A) τ = -den A τ := by
  unfold den; rw [complex_eq_lem_165]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, neg_add]

lemma aux_sym_7709 (A : AuxNs196 g ℤ) (τ : aux_sym_3628 g) : aux_sym_47 (-A) τ = aux_sym_47 A τ := by
  unfold aux_sym_47; rw [aux_eq_lem_227, eq_of_matrix_complex_lem_194, complex_eq_lem_165]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, ← neg_add, neg_mul_neg]

lemma aux_sym_7137 {N d : ℕ} {A B : AuxNs196 g ℤ} (h : AuxNs1940 N A B) (hd : d ∣ N) : AuxNs1940 d A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)

lemma shift (M : ℕ) (hM : 0 < M) (A : AuxNs196 g ℤ) (hA : AuxNs1940 (2 * M ^ 2) A 1) (c : aux_sym_6119 g M) :
    ∃ k : aux_sym_8611 g → ℤ, A.map (Int.cast : ℤ → ℂ) *ᵥ (fun i => (((c i : ℕ) : ℤ) : ℂ) / M) =
      fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
  choose q hq using hA
  have aux_sym_7333 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA' : ∀ i j, (A i j : ℂ) = (((1 : AuxNs196 g ℤ) i j : ℤ) : ℂ) + 2 * (M : ℂ) ^ 2 * (q i j : ℂ) := by
    intro i j
    have h := hq i j
    rw [Matrix.sub_apply] at h
    have h' : A i j = (1 : AuxNs196 g ℤ) i j + 2 * (M : ℤ) ^ 2 * q i j := by push_cast at h; linarith
    rw [h']; push_cast; ring
  refine ⟨fun i => ∑ j, q i j * ((c j : ℕ) : ℤ), ?_⟩
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, hA', add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j, (((1 : AuxNs196 g ℤ) i j : ℤ) : ℂ) * ((((c j : ℕ) : ℤ) : ℂ) / M) = (((c i : ℕ) : ℤ) : ℂ) / M := by
    simp [Matrix.one_apply]
  rw [h1]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

end MatrixDetNs18

open MatrixDetNs18 in
theorem complex_ne_zero_lem_30 (aux_sym_4777 : matrixComplexAnalyticDef_3) (aux_sym_682 : auxDef_8528) (aux_sym_7013 : auxDef_6462) {g M : ℕ} (hM : 0 < M) (h_step_50112 : 2 ∣ M)
    (γ : aux_sym_5458 g) (hγ : AuxNs1940 (2 * M ^ 2) γ.1 1) (v : complexDef_360 g) (aux_sym_6589 : v ∈ aux_sym_7103 g) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c : aux_sym_6119 g M,
      auxDef_12410 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) = κ * auxDef_12410 (sym (auxDef_2809 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) ∧
      den γ.1 (sym v) *ᵥ aux_sym_10000 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        κ • aux_sym_10000 (sym (auxDef_2809 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) := by
  have h4 : (4 : ℕ) ∣ 2 * M ^ 2 := by
    obtain ⟨k, rfl⟩ := h_step_50112; exact ⟨2 * k ^ 2, by ring⟩
  obtain ⟨κ, hκ, h⟩ := aux_sym_7013 g γ (aux_sym_7137 hγ h4) v aux_sym_6589
  refine ⟨κ, hκ, fun c => ?_⟩
  have hx : (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M := by
    funext i; simp
  obtain ⟨k, hk⟩ := shift M hM γ.1 hγ c
  obtain ⟨h1, h2⟩ := h (fun i => ((c i : ℕ) : ℂ) / M)
  obtain ⟨e1, e2⟩ := aux_sym_682 g M (sym (auxDef_2809 γ v)) (fun i => ((c i : ℕ) : ℤ)) k hM
  have hs : aux_sym_2041 ℂ γ *ᵥ (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
    rw [hx]; exact hk
  rw [hs] at h1 h2
  rw [e1, ← hx] at h1
  rw [e2, ← hx] at h2
  exact ⟨h1, h2⟩

namespace MatrixDetNs18
variable {g : ℕ}

lemma det_ne_zero_of_submodule_complex_lem {ι : Type} (w : ι → Fin g → ℂ)
    (hw : Submodule.span ℂ (Set.range w) = ⊤) : ∃ y : Fin g → ι, (of fun j a => w (y a) j).det ≠ 0 := by
  obtain ⟨κ, a, -, aux_sym_2720, hli⟩ := exists_linearIndependent' ℂ w
  rw [hw] at aux_sym_2720
  let b := Module.Basis.mk hli aux_sym_2720.ge
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨a ∘ e.symm, ?_⟩
  have h_step_21558 : LinearIndependent ℂ (fun i => w (a (e.symm i))) := hli.comp e.symm e.symm.injective
  have hu : IsUnit (of fun i => w (a (e.symm i))) := linearIndependent_rows_iff_isUnit.1 h_step_21558
  have h : (of fun j a' => w ((a ∘ e.symm) a') j) = (of fun i => w (a (e.symm i)))ᵀ := by ext; rfl
  rw [h, det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

lemma aux_sym_6027 {ι : Type} (w : ι → Fin g → ℂ) :
    Submodule.span ℂ (Set.range w) = ⊤ ∨ ∃ ξ : Fin g → ℂ, ξ ≠ 0 ∧ ∀ i, w i ⬝ᵥ ξ = 0 := by
  rcases eq_or_ne (Submodule.span ℂ (Set.range w)) ⊤ with h | h
  · exact Or.inl h
  · right
    obtain ⟨f, aux_sym_706, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hfx : ∀ x, f x = x ⬝ᵥ fun j => f fun k => if j = k then 1 else 0 := by
      intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp [dotProduct, smul_eq_mul]
    refine ⟨fun j => f fun k => if j = k then 1 else 0, ?_, fun i => ?_⟩
    · intro h0; apply aux_sym_706
      refine LinearMap.ext fun x => ?_
      rw [hfx, h0, dotProduct_zero]; rfl
    · rw [← hfx]; exact hf (Submodule.subset_span ⟨i, rfl⟩)

lemma complex_eq_lem_687 (τ : aux_sym_3628 g) (hτ : τ ∈ aux_sym_5808 g) (ξ : Fin g → ℂ) :
    ∃ η₁ η₂ : Fin g → ℝ, ∀ j, ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j = ξ j := by
  set Y := τ.map im
  set X := τ.map re
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.2 hτ.2.det_pos.ne'
  set η₂ : Fin g → ℝ := -(Y⁻¹ *ᵥ fun j => (ξ j).im)
  have h_step_16517 : Y *ᵥ η₂ = -(fun j => (ξ j).im) := by
    simp only [η₂, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨fun j => (ξ j).re + (X *ᵥ η₂) j, η₂, fun j => ?_⟩
  have aux_sym_8919 : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).re = (X *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.re_sum, X]
  have aux_sym_6739 : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).im = (Y *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.im_sum, Y]
  apply Complex.ext
  · rw [sub_re, aux_sym_8919, ofReal_re]; ring
  · rw [sub_im, aux_sym_6739, h_step_16517, ofReal_im]; simp

lemma matrix_eq_lem_85 {R : Type} [CommRing R] (u : Fin g ⊕ Fin g → R) :
    Matrix.J (Fin g) R *ᵥ u = Sum.elim (fun j => -u (.inr j)) (fun j => u (.inl j)) := by
  funext i
  cases i <;> simp [Matrix.J, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]

lemma aux_eq_lem_7025 (τ : aux_sym_3628 g) (z : aux_sym_6975 g → ℝ) : auxDef_4665 τ z = auxDef_12410 τ (fun i => ((z i : ℝ) : ℂ)) := by
  unfold auxDef_4665 auxDef_12410 auxDef_2845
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

end MatrixDetNs18

namespace MatrixDetNs18
variable {g : ℕ}

lemma complex_deriv_lem_166 (aux_sym_4777 : matrixComplexAnalyticDef_3) (M : ℕ) (v : complexDef_360 g) (aux_sym_6589 : v ∈ aux_sym_7103 g) (c : aux_sym_6119 g M) (η : aux_sym_6975 g → ℝ) :
    HasDerivAt (fun t : ℝ => aux_sym_347 M (sym v) (0 + t • η) c)
      (-(2 * Real.pi * I) * ((fun i => ((η i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ
        (fromRows (sym v) (1 : aux_sym_3628 g) *ᵥ aux_sym_10000 (sym v) (fun i => ((c i : ℕ) : ℂ) / M)))) 0 := by
  set τ := sym v
  set aux_sym_9032 : aux_sym_6975 g → ℝ := fun i => ((c i : ℕ) : ℝ) / M with hxr
  set aux_sym_10735 : aux_sym_8611 g → ℂ := fun i => ((c i : ℕ) : ℂ) / M with hxc
  set aux_sym_3138 : aux_sym_8611 g → ℂ := fun i => ((η i : ℝ) : ℂ) with h_step_29796
  set a : ℝ := aux_sym_9032 ⬝ᵥ J (Fin g) ℝ *ᵥ η with ha
  set K : ℂ := 2 * Real.pi * I * (-(a : ℂ) / 2) with hK
  obtain ⟨-, hv'⟩ := aux_sym_4777 g
  obtain ⟨hA, -, hD, -⟩ := hv' v aux_sym_6589 aux_sym_10735
  have hd : DifferentiableAt ℂ (auxDef_12410 τ) aux_sym_10735 :=
    (hA.comp (analyticAt_const.prod analyticAt_id) : AnalyticAt ℂ (fun y => auxDef_12410 τ y) aux_sym_10735).differentiableAt
  have h_step_30410 : HasDerivAt (fun t : ℝ => aux_sym_10735 + t • aux_sym_3138) aux_sym_3138 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const aux_sym_3138).const_add aux_sym_10735
  have h_step_7003 : HasDerivAt (fun t : ℝ => auxDef_12410 τ (aux_sym_10735 + t • aux_sym_3138)) (fderiv ℂ (auxDef_12410 τ) aux_sym_10735 aux_sym_3138) 0 :=
    (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 h_step_30410 (by simp)
  have hph : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * K)) K 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const K).cexp
  have H := hph.mul h_step_7003
  have h_step_55675 : (fun t : ℝ => aux_sym_347 M τ (0 + t • η) c) =
      fun t : ℝ => exp ((t : ℂ) * K) * auxDef_12410 τ (aux_sym_10735 + t • aux_sym_3138) := by
    funext t
    simp only [aux_sym_347, aux_sym_117, aux_eq_lem_7025]
    congr 1
    · unfold ex; congr 1
      rw [zero_add, mulVec_smul, dotProduct_smul, smul_eq_mul, ← hxr, ← ha, hK]
      push_cast; ring
    · congr 1; funext i
      simp [hxc, h_step_29796]
  rw [h_step_55675]
  convert H using 1
  rw [hD]
  have hB : aux_sym_3138 ⬝ᵥ J (Fin g) ℂ *ᵥ aux_sym_10735 = -(a : ℂ) := by
    rw [ha, matrix_eq_lem_85, matrix_eq_lem_85]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h_step_29796, hxc, hxr]
    push_cast
    rw [← sub_eq_zero]
    simp only [mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro j _; ring
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hB]
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, zero_smul, add_zero, smul_eq_mul, hK]
  ring

lemma aux_sym_110 (τ : aux_sym_3628 g) (hτ : τ.IsSymm) (η₁ η₂ : Fin g → ℝ) (w : Fin g → ℂ) :
    (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ (fromRows τ (1 : aux_sym_3628 g) *ᵥ w) =
      -(w ⬝ᵥ fun j => ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) := by
  have e : (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) =
      Sum.elim (fun j => ((η₁ j : ℝ) : ℂ)) (fun j => ((η₂ j : ℝ) : ℂ)) := by
    funext i; cases i <;> rfl
  have hf : fromRows τ (1 : aux_sym_3628 g) *ᵥ w = Sum.elim (τ *ᵥ w) w := by
    funext i; cases i <;> simp [mulVec, dotProduct, Matrix.one_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  rw [e, hf, matrix_eq_lem_85]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hd : ∀ p q r s : Fin g → ℂ, Sum.elim p q ⬝ᵥ Sum.elim r s = p ⬝ᵥ r + q ⬝ᵥ s := by
    intro p q r s; simp [dotProduct, Fintype.sum_sum_type]
  rw [hd, dotProduct_mulVec, ← mulVec_transpose, hτ.eq]
  simp only [dotProduct]
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro j _; ring

lemma aux_sym_7741 (aux_sym_5275 : auxDef_11671) (aux_sym_4777 : matrixComplexAnalyticDef_3) {M : ℕ} (hM : 0 < M) (h_step_50112 : 2 ∣ M) (v : complexDef_360 g) (aux_sym_6589 : v ∈ aux_sym_7103 g) :
    ∃ y : Fin g → aux_sym_6119 g M, (of fun j a => aux_sym_10000 (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 := by
  rcases aux_sym_6027 (fun c : aux_sym_6119 g M => aux_sym_10000 (sym v) (fun i => ((c i : ℕ) : ℂ) / M)) with h | ⟨ξ, hξ, hw⟩
  · exact det_ne_zero_of_submodule_complex_lem _ h
  · exfalso
    have hτ : sym v ∈ aux_sym_5808 g := aux_sym_6589
    obtain ⟨η₁, η₂, hη⟩ := complex_eq_lem_687 (sym v) hτ ξ
    have h_step_26704 : (fun j => ((η₁ j : ℝ) : ℂ) - (sym v *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) = ξ := funext hη
    have hF := (aux_sym_5275 g M hM h_step_50112 (sym v) hτ).2.2.1 0 (Sum.elim η₁ η₂) 0 (fun c => by
      have := complex_deriv_lem_166 aux_sym_4777 M v aux_sym_6589 c (Sum.elim η₁ η₂)
      rw [aux_sym_110 (sym v) hτ.1, h_step_26704, hw c] at this
      simpa using this)
    apply hξ
    funext j
    rw [← hη j]
    have h1 : η₁ = 0 := funext fun k => by simpa using congrFun hF (.inl k)
    have h2 : η₂ = 0 := funext fun k => by simpa using congrFun hF (.inr k)
    subst h1 h2
    simp [mulVec, dotProduct]

end MatrixDetNs18

theorem aux_lem_15617 : auxDef_8761 := by
  intro aux_sym_5275 aux_sym_4777 aux_sym_682 aux_sym_7013 g M hM h_step_50112
  refine ⟨fun v aux_sym_6589 => MatrixDetNs18.aux_sym_7741 aux_sym_5275 aux_sym_4777 hM h_step_50112 v aux_sym_6589, ?_⟩
  intro γ ε hε hγ v aux_sym_6589 c₀ c
  have h_step_48973 : ∀ τ : aux_sym_3628 g, aux_sym_9136 M τ c₀ = auxDef_12410 τ (fun i => ((c₀ i : ℕ) : ℂ) / M) := by
    intro τ; unfold aux_sym_9136; rw [(aux_sym_4777 g).1]; congr 1; funext i; push_cast; rfl
  rcases hε with rfl | rfl
  · have hγ' : AuxNs1940 (2 * M ^ 2) γ.1 1 := by simpa using hγ
    obtain ⟨κ, -, h⟩ := complex_ne_zero_lem_30 aux_sym_4777 aux_sym_682 aux_sym_7013 hM h_step_50112 γ hγ' v aux_sym_6589
    rw [h_step_48973, h_step_48973, (h c₀).1, (h c).2, smul_smul]
    congr 1; push_cast; ring
  · have hγ' : AuxNs1940 (2 * M ^ 2) (MatrixDetNs18.auxDef_4535 γ).1 1 := by
      intro i j
      have h0 := hγ i j
      have e : ((MatrixDetNs18.auxDef_4535 γ).1 - 1) i j = -((γ.1 - (-1 : ℤ) • 1) i j) := by
        simp [MatrixDetNs18.auxDef_4535, Matrix.sub_apply]; ring
      rw [e]; exact (dvd_neg).2 h0
    obtain ⟨κ, -, h⟩ := complex_ne_zero_lem_30 aux_sym_4777 aux_sym_682 aux_sym_7013 hM h_step_50112 (MatrixDetNs18.auxDef_4535 γ) hγ' v aux_sym_6589
    have hact : auxDef_2809 (MatrixDetNs18.auxDef_4535 γ) v = auxDef_2809 γ v := by
      unfold auxDef_2809; show aux_sym_1184 (aux_sym_47 (-γ.1) (sym v)) = aux_sym_1184 (aux_sym_47 γ.1 (sym v)); rw [MatrixDetNs18.aux_sym_7709]
    have hden : den (MatrixDetNs18.auxDef_4535 γ).1 (sym v) = -den γ.1 (sym v) := MatrixDetNs18.aux_eq_lem_227 γ.1 (sym v)
    rw [hact, hden] at h
    have h2 := (h c).2
    rw [neg_mulVec] at h2
    have h3 : den γ.1 (sym v) *ᵥ aux_sym_10000 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        -(κ • aux_sym_10000 (sym (auxDef_2809 γ v)) (fun i => ((c i : ℕ) : ℂ) / M)) := by rw [← h2, neg_neg]
    rw [h_step_48973, h_step_48973, (h c₀).1, h3, smul_neg, smul_smul, ← neg_smul]
    congr 1; push_cast; ring

end aux_sym_2832.aux_sym_5475

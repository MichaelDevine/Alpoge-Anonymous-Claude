import Proofs.NumberField.NumberFieldMvpolyMatrixEq8
import Proofs.NumberField.NumberFieldMvpolyMatrixEq11
set_option autoImplicit false

attribute [local irreducible] AuxNs3482.aux_sym_8248

namespace AuxNs6005.AuxNs5381
open MvPolynomial Height Matrix
open AuxNs (aux_sym_7787)
noncomputable section

theorem aux_lem_5346 {M : ℕ} (I : Ideal (MvPolynomial (Fin (M + 1)) aux_sym_7787)) (hI : aux_sym_10583.Hom I)
    (x : Fin (M + 1) → aux_sym_7787) (t : aux_sym_7787) (h : I ≤ aux_sym_10583.aux_sym_407 aux_sym_7787 x) : I ≤ aux_sym_10583.aux_sym_407 aux_sym_7787 (t • x) := by
  intro P hP
  have key : ∀ m, aeval (t • x) (homogeneousComponent m P) = 0 := fun m => by
    rw [AuxNs.aeval_eq_lem_68 (homogeneousComponent_isHomogeneous m P)]
    have := h (hI P hP m)
    simp only [aux_sym_10583.aux_sym_407, RingHom.mem_ker] at this
    rw [this, mul_zero]
  simp only [aux_sym_10583.aux_sym_407, RingHom.mem_ker]
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun m _ => key m

theorem aux_lem_30 {M : ℕ} (r : Fin (M + 1) → ℚ) (j : Fin (M + 1)) :
    AuxNs6005.M.aux_sym_9554 (aux_sym_10004.aux_sym_2211 r) (fun i => r i / r j) := by
  intro i
  show aux_sym_10004.aux_sym_2211 ![1, r i / r j] ≤ aux_sym_10004.aux_sym_2211 r
  rw [aux_sym_9289, logHeight₁_div_eq_logHeight, aux_eq_lem_714]
  calc logHeight ![r i, r j] = logHeight (r ∘ ![i, j]) := by
        congr 1; funext l; fin_cases l <;> rfl
    _ ≤ logHeight r := logHeight_comp_le _ _

theorem aux_lem_99 {ι : Type} {U V : ℝ} {q : ι → ℚ} (h : AuxNs6005.M.aux_sym_9554 U q) (hUV : U ≤ V) : AuxNs6005.M.aux_sym_9554 V q := by
  intro i
  exact (h i).trans hUV

theorem aux_sym_283 : AuxNs6005.M.AuxNs189 := by
  intro M κ δ D k G h_step_6258 h_step_7263 U aux_sym_8976 H hH
  have := h_step_6258.le
  have := D.two
  obtain ⟨x, hxP, hxH⟩ := h_step_6258.dense H hH
  obtain ⟨-, e, -, he⟩ := hH
  obtain ⟨c, h_step_48520⟩ := h_step_6258.next (l := 1) (D.aux_sym_19 (by omega) hxP)
  have hxU := aux_sym_8976 x (D.aux_sym_19 (by omega) hxP)
  have hyU := aux_sym_8976 _ h_step_48520
  rw [Matrix.one_mulVec] at hxU hyU
  obtain ⟨hx0, hxI, hxq, -⟩ := hxP
  obtain ⟨hy0, -, aux_sym_4921, -⟩ := h_step_48520
  choose q hq using hxq
  choose q' hq' using aux_sym_4921
  have ex : x = algebraMap ℚ aux_sym_7787 ∘ q := funext fun i => by rw [hq i]; simp
  have aux_sym_5223 : c • AuxNs5267.aux_sym_387 D.F x = algebraMap ℚ aux_sym_7787 ∘ q' := funext fun i => by rw [hq' i]; simp
  rw [ex, AuxNs3482.C.AuxNs5729.aux_eq_lem_7967] at hxU
  rw [aux_sym_5223, AuxNs3482.C.AuxNs5729.aux_eq_lem_7967] at hyU
  obtain ⟨m, hm⟩ : ∃ m, q m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext fun i => (hq i).trans (by simp [h i]))
  obtain ⟨m', hm'⟩ : ∃ m, q' m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext fun i => (hq' i).trans (by simp [h i]))
  have hc0 : c ≠ 0 := by rintro rfl; exact hy0 (zero_smul _ _)
  have hm0 : ((q m : ℚ) : aux_sym_7787) ≠ 0 := Rat.cast_ne_zero.2 hm
  have h_step_54061 : ((q' m' : ℚ) : aux_sym_7787) ≠ 0 := Rat.cast_ne_zero.2 hm'
  have aux_sym_9449 : ((q m : ℚ) : aux_sym_7787)⁻¹ ≠ 0 := inv_ne_zero hm0
  have aux_sym_3994 : (fun i => ((q i / q m : ℚ) : aux_sym_7787)) = ((q m : ℚ) : aux_sym_7787)⁻¹ • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hq i, Rat.cast_div, div_eq_inv_mul]
  refine ⟨fun i => ((q i / q m : ℚ) : aux_sym_7787), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    refine ⟨by rw [aux_sym_3994]; exact aux_lem_5346 D.I D.hom x _ hxI, fun i => q i / q m, fun i => q' i / q' m',
      c * (((q m : ℚ) : aux_sym_7787)⁻¹ ^ δ)⁻¹ * ((q' m' : ℚ) : aux_sym_7787)⁻¹,
      aux_lem_99 (aux_lem_30 q m) hxU, aux_lem_99 (aux_lem_30 q' m') hyU,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ aux_sym_9449))) (inv_ne_zero h_step_54061), rfl, ?_⟩
    funext j
    dsimp only
    have happ : AuxNs5267.aux_sym_387 D.F (((q m : ℚ) : aux_sym_7787)⁻¹ • x) j =
        ((q m : ℚ) : aux_sym_7787)⁻¹ ^ δ * AuxNs5267.aux_sym_387 D.F x j := AuxNs.aeval_eq_lem_68 (D.aux_sym_2222 j) _ x
    have h_step_52459 : c * AuxNs5267.aux_sym_387 D.F x j = ((q' j : ℚ) : aux_sym_7787) := hq' j
    have htd : ((q m : ℚ) : aux_sym_7787)⁻¹ ^ δ ≠ 0 := pow_ne_zero _ aux_sym_9449
    rw [aux_sym_3994, Pi.smul_apply, smul_eq_mul, happ, Rat.cast_div, div_eq_mul_inv, ← h_step_52459]
    rw [show c * (((q m : ℚ) : aux_sym_7787)⁻¹ ^ δ)⁻¹ * ((q' m' : ℚ) : aux_sym_7787)⁻¹ *
        (((q m : ℚ) : aux_sym_7787)⁻¹ ^ δ * AuxNs5267.aux_sym_387 D.F x j) = c * AuxNs5267.aux_sym_387 D.F x j * ((q' m' : ℚ) : aux_sym_7787)⁻¹ *
        ((((q m : ℚ) : aux_sym_7787)⁻¹ ^ δ) * (((q m : ℚ) : aux_sym_7787)⁻¹ ^ δ)⁻¹) by ring,
      mul_inv_cancel₀ htd, mul_one]
  · rw [aux_sym_3994, aux_sym_10004.eval_lem he]
    exact mul_ne_zero (pow_ne_zero _ aux_sym_9449) hxH

end
end AuxNs6005.AuxNs5381

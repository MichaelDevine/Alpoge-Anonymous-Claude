import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

variable {g : ℕ}

private def auxDef_2980 (R : Type) [CommRing R] (γ : aux_sym_5458 g) : AuxNs196 g R → AuxNs196 g R :=
  fun b => auxDef_13176 R γ b - b

private def submoduleSubgroupDef (R : Type) [Field R] [CharZero R] (Γ : Subgroup (aux_sym_5458 g)) :
    Submodule ℚ (AuxNs196 g R → AuxNs196 g R) :=
  Submodule.span ℚ (auxDef_2980 R '' (Γ : Set (aux_sym_5458 g)))

private def auxDef_5728 (R : Type) [Field R] [CharZero R] (a : AuxNs196 g ℚ) : AuxNs196 g R → AuxNs196 g R :=
  fun b => a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R)

private lemma aux_eq_lem_9337 (R : Type) [Field R] [CharZero R] (a : AuxNs196 g ℚ) :
    a.map (Rat.cast : ℚ → R) = (Rat.castHom R).mapMatrix a := rfl

private lemma aux_eq_lem_3513 (R : Type) [CommRing R] (γ δ : aux_sym_5458 g) :
    aux_sym_2041 R (γ * δ) = aux_sym_2041 R γ * aux_sym_2041 R δ := by
  show (γ.1 * δ.1).map (Int.castRingHom R) = γ.1.map (Int.castRingHom R) * δ.1.map (Int.castRingHom R)
  exact Matrix.map_mul

private lemma aux_eq_lem_285 (R : Type) [CommRing R] (γ δ : aux_sym_5458 g) (b : AuxNs196 g R) :
    auxDef_13176 R (γ * δ) b = auxDef_13176 R γ (auxDef_13176 R δ b) := by
  simp only [auxDef_13176, _root_.mul_inv_rev, aux_eq_lem_3513, Matrix.mul_assoc]

private lemma aux_eq_lem_10064 (R : Type) [CommRing R] (γ : aux_sym_5458 g) (x y : AuxNs196 g R) :
    auxDef_13176 R γ (x + y) = auxDef_13176 R γ x + auxDef_13176 R γ y := by
  simp only [auxDef_13176, Matrix.mul_add, Matrix.add_mul]

private lemma aux_eq_lem_14835 (R : Type) [Field R] [CharZero R] (γ : aux_sym_5458 g) (q : ℚ) (x : AuxNs196 g R) :
    auxDef_13176 R γ (q • x) = q • auxDef_13176 R γ x := by
  simp only [auxDef_13176, ← Rat.cast_smul_eq_qsmul R, Matrix.mul_smul, Matrix.smul_mul]

private lemma aux_eq_lem_10925 (R : Type) [CommRing R] (γ δ : aux_sym_5458 g) :
    auxDef_2980 R γ ∘ auxDef_2980 R δ = auxDef_2980 R (γ * δ) - auxDef_2980 R γ - auxDef_2980 R δ := by
  funext b
  simp only [Function.comp_apply, Pi.sub_apply, auxDef_2980, aux_eq_lem_285]
  rw [show auxDef_13176 R γ (auxDef_13176 R δ b - b) = auxDef_13176 R γ (auxDef_13176 R δ b) - auxDef_13176 R γ b by
    simp only [auxDef_13176, Matrix.mul_sub, Matrix.sub_mul]]
  abel

private lemma mem_of_subgroup_lem_19 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (aux_sym_5458 g))
    {f h : AuxNs196 g R → AuxNs196 g R} (hf : f ∈ submoduleSubgroupDef R Γ) (hh : h ∈ submoduleSubgroupDef R Γ) :
    f ∘ h ∈ submoduleSubgroupDef R Γ := by
  have generator : ∀ γ ∈ Γ, auxDef_2980 R γ ∘ h ∈ submoduleSubgroupDef R Γ := by
    intro γ hγ
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨δ, hδ, rfl⟩ := hx
      rw [aux_eq_lem_10925]
      exact sub_mem (sub_mem (Submodule.subset_span ⟨_, Γ.mul_mem hγ hδ, rfl⟩)
        (Submodule.subset_span ⟨_, hγ, rfl⟩)) (Submodule.subset_span ⟨_, hδ, rfl⟩)
    | zero =>
      have aux_sym_6647 : auxDef_2980 R γ ∘ (0 : AuxNs196 g R → AuxNs196 g R) = 0 := by
        funext b
        simp [auxDef_2980, auxDef_13176]
      rw [aux_sym_6647]
      exact zero_mem _
    | add x y _ _ hx hy =>
      have aux_sym_1264 : auxDef_2980 R γ ∘ (x + y) = auxDef_2980 R γ ∘ x + auxDef_2980 R γ ∘ y := by
        funext b
        simp only [Function.comp_apply, Pi.add_apply, auxDef_2980, aux_eq_lem_10064]
        abel
      rw [aux_sym_1264]
      exact add_mem hx hy
    | smul q x _ hx =>
      have aux_sym_2955 : auxDef_2980 R γ ∘ (q • x) = q • (auxDef_2980 R γ ∘ x) := by
        funext b
        simp only [Function.comp_apply, Pi.smul_apply, auxDef_2980, aux_eq_lem_14835, smul_sub]
      rw [aux_sym_2955]
      exact Submodule.smul_mem _ q hx
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, rfl⟩ := hx
    exact generator γ hγ
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul q x _ hx => exact Submodule.smul_mem _ q hx

private lemma iff_of_subgroup_lem_5 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (aux_sym_5458 g)) (a : AuxNs196 g ℚ) :
    subgroupFinsetSumDef_2 R Γ a ↔ auxDef_5728 R a ∈ submoduleSubgroupDef R Γ := by
  constructor
  · rintro ⟨s, c, hs, h⟩
    have hsum : auxDef_5728 R a = ∑ γ ∈ s, c γ • auxDef_2980 R γ := by
      funext b
      rw [Finset.sum_apply]
      refine (h b).trans (Finset.sum_congr rfl fun γ _ => ?_)
      rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
      rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun γ hγ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hs γ hγ, rfl⟩)
  · intro h
    obtain ⟨l, hl, h_step_13788⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 h
    refine ⟨l.support, l, fun γ hγ => (Finsupp.mem_supported ℚ l).1 hl (Finset.mem_coe.2 hγ),
      fun b => ?_⟩
    have hb := congrFun h_step_13788 b
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at hb
    refine hb.symm.trans (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
    rfl

private lemma aux_eq_lem_9595 (R : Type) [Field R] [CharZero R] (a a' : AuxNs196 g ℚ) :
    auxDef_5728 R (a + a') = auxDef_5728 R a + auxDef_5728 R a' := by
  funext b
  simp only [auxDef_5728, aux_eq_lem_9337, map_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
  abel

private lemma aux_eq_lem_13597 (R : Type) [Field R] [CharZero R] (q : ℚ) (a : AuxNs196 g ℚ) :
    auxDef_5728 R (q • a) = q • auxDef_5728 R a := by
  have hcast : (q • a).map (Rat.cast : ℚ → R) = (q : R) • a.map (Rat.cast : ℚ → R) := by
    ext i j
    simp
  funext b
  simp only [auxDef_5728, hcast, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    Rat.cast_smul_eq_qsmul R]

private lemma aux_lem_24342 (R : Type) [Field R] [CharZero R] (a a' : AuxNs196 g ℚ) :
    auxDef_5728 R (a * a' - a' * a) =
      auxDef_5728 R a ∘ auxDef_5728 R a' - auxDef_5728 R a' ∘ auxDef_5728 R a := by
  funext b
  simp only [auxDef_5728, aux_eq_lem_9337, map_sub, map_mul, Function.comp_apply, Pi.sub_apply]
  noncomm_ring

private lemma aux_lem_1732 {a a' : AuxNs196 g ℚ} (ha : auxDef_7669 a) (ha' : auxDef_7669 a') :
    auxDef_7669 (a * a' - a' * a) := by
  unfold auxDef_7669 at *
  have left : aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a) := eq_neg_of_add_eq_zero_left ha
  have right : a'ᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a') := eq_neg_of_add_eq_zero_left ha'
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, left, right, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, right, left]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private def matrixSubmoduleSubgroupDef_3 (Γ : Subgroup (aux_sym_5458 g)) : LieSubalgebra ℚ (AuxNs196 g ℚ) where
  carrier := {a | auxDef_7669 a ∧ subgroupFinsetSumDef_2 ℚ Γ a}
  add_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    refine ⟨?_, ?_⟩
    · unfold auxDef_7669 at *
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add,
        show aᵀ * J (Fin g) ℚ + a'ᵀ * J (Fin g) ℚ + (J (Fin g) ℚ * a + J (Fin g) ℚ * a') =
          (aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a) + (a'ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a') by abel,
        ha, ha', add_zero]
    · rw [iff_of_subgroup_lem_5] at *
      rw [aux_eq_lem_9595]
      exact add_mem hs hs'
  zero_mem' := by
    refine ⟨by simp [auxDef_7669], ?_⟩
    rw [iff_of_subgroup_lem_5]
    have aux_sym_6647 : auxDef_5728 ℚ (0 : AuxNs196 g ℚ) = 0 := by
      funext b
      simp [auxDef_5728]
    rw [aux_sym_6647]
    exact zero_mem _
  smul_mem' := by
    rintro q a ⟨ha, hs⟩
    refine ⟨?_, ?_⟩
    · unfold auxDef_7669 at *
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ha, smul_zero]
    · rw [iff_of_subgroup_lem_5] at *
      rw [aux_eq_lem_13597]
      exact Submodule.smul_mem _ q hs
  lie_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    rw [Ring.lie_def]
    refine ⟨aux_lem_1732 ha ha', ?_⟩
    rw [iff_of_subgroup_lem_5] at *
    rw [aux_lem_24342]
    exact sub_mem (mem_of_subgroup_lem_19 ℚ Γ hs hs') (mem_of_subgroup_lem_19 ℚ Γ hs' hs)

private lemma aux_eq_lem_6179 (R : Type) [Field R] [CharZero R] (γ : aux_sym_5458 g) (b : AuxNs196 g ℚ) :
    (auxDef_13176 ℚ γ b).map (Rat.cast : ℚ → R) = auxDef_13176 R γ (b.map (Rat.cast : ℚ → R)) := by
  have aux_sym_2720 : ∀ δ : aux_sym_5458 g, (aux_sym_2041 ℚ δ).map (Rat.cast : ℚ → R) = aux_sym_2041 R δ := by
    intro δ
    ext i j
    simp [aux_sym_2041]
  simp only [auxDef_13176, aux_eq_lem_9337, map_mul] at aux_sym_2720 ⊢
  rw [aux_sym_2720, aux_sym_2720]

private lemma of_subgroup_lem_8 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (aux_sym_5458 g)) (a : AuxNs196 g ℚ)
    (h : subgroupFinsetSumDef_2 ℚ Γ a) : subgroupFinsetSumDef_2 R Γ a := by
  obtain ⟨s, c, hs, hq⟩ := h
  refine ⟨s, c, hs, fun b => ?_⟩
  set A := a.map (Rat.cast : ℚ → R)
  let F : AuxNs196 g R →ₗ[R] AuxNs196 g R := LinearMap.mulLeft R A - LinearMap.mulRight R A -
    ∑ γ ∈ s, (c γ : R) • (LinearMap.mulLeft R (aux_sym_2041 R γ) ∘ₗ LinearMap.mulRight R (aux_sym_2041 R γ⁻¹) -
      LinearMap.id)
  have hF : ∀ x, F x = A * x - x * A - ∑ γ ∈ s, (c γ : R) • (auxDef_13176 R γ x - x) := by
    intro x
    simp [F, auxDef_13176, LinearMap.sum_apply, Matrix.mul_assoc]
  have hunit : ∀ i j, F (single i j 1) = 0 := by
    intro i j
    have hq' := congrArg (Rat.castHom R).mapMatrix (hq (single i j 1))
    have aux_sym_6294 : (Rat.castHom ℚ).mapMatrix a = a := by
      ext k l
      simp
    have h_step_13455 : (Rat.castHom R).mapMatrix (single i j (1 : ℚ)) = single i j 1 := by
      ext k l
      simp only [RingHom.mapMatrix_apply, single_apply, Matrix.map_apply]
      split_ifs <;> simp
    have aux_sym_2955 : ∀ (q : ℚ) (M : AuxNs196 g ℚ),
        (Rat.castHom R).mapMatrix (q • M) = (q : R) • (Rat.castHom R).mapMatrix M := by
      intro q M
      ext k l
      simp
    have hconj : ∀ (γ : aux_sym_5458 g) (M : AuxNs196 g ℚ),
        (Rat.castHom R).mapMatrix (auxDef_13176 ℚ γ M) = auxDef_13176 R γ ((Rat.castHom R).mapMatrix M) :=
      fun γ M => aux_eq_lem_6179 R γ M
    simp only [aux_eq_lem_9337, map_sub, map_mul, map_sum, aux_sym_6294, Rat.cast_id, aux_sym_2955, hconj,
      h_step_13455] at hq'
    rw [hF, sub_eq_zero]
    exact hq'
  have aux_sym_6647 : F b = 0 := by
    rw [Matrix.matrix_eq_sum_single b, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show single i j (b i j) = b i j • single i j (1 : R) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, hunit, smul_zero]
  rw [hF] at aux_sym_6647
  exact sub_eq_zero.1 aux_sym_6647

theorem aux_lem_9568 : subgroupComplexDef_7 := by
  intro g Γ
  exact ⟨⟨matrixSubmoduleSubgroupDef_3 Γ, fun a => Iff.rfl⟩,
    fun a ha => ⟨of_subgroup_lem_8 ℝ Γ a ha, of_subgroup_lem_8 ℂ Γ a ha⟩⟩

end aux_sym_9078.aux_sym_5475

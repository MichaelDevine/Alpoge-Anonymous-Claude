module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdeal
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial
open scoped TensorProduct

namespace WittSubspaceNs72

variable {ι : Type} [DecidableEq ι] (V : WittSubspaceNs72 ι) (K : Type) [Field K]

private abbrev core_arithmetic_eq_lem_22764 : Type := MvPolynomial {l : ι // l ∉ V.dependent} K

private abbrev MvpolyPolyStruct376 : Type := MvPolynomial (V.dependent ⊕ Unit) (V.core_arithmetic_eq_lem_22764 K)

private def artinGaloisDef_50 (l : ι) : V.MvpolyPolyStruct376 K :=
  if h : l ∈ V.dependent then X (Sum.inl ⟨l, h⟩) else C (X ⟨l, h⟩)

private def lift : MvPolynomial ι K →ₐ[K] V.MvpolyPolyStruct376 K := aeval (V.artinGaloisDef_50 K)

private def matrixLinearDef_1220 : V.dependent ⊕ Unit → V.MvpolyPolyStruct376 K :=
  Sum.elim (fun i => V.lift K (map (Int.castRingHom K) (V.eqn i)))
    (fun _ => X (Sum.inr ()) * V.lift K (map (Int.castRingHom K) V.Δ) - 1)

private abbrev coreArithmeticDef_68 : Type := V.MvpolyPolyStruct376 K ⧸ Ideal.span (Set.range (V.matrixLinearDef_1220 K))

private theorem deriv_eq_lem_660 (a : V.dependent) (l : ι) :
    pderiv (Sum.inl a) (V.artinGaloisDef_50 K l) = V.lift K (pderiv (a : ι) (X l)) := by
  unfold artinGaloisDef_50
  split_ifs with h
  · rw [pderiv_X, pderiv_X]
    by_cases matrix_linear_ne_zero_lem_686 : (a : ι) = l
    · have : a = ⟨l, h⟩ := Subtype.ext matrix_linear_ne_zero_lem_686
      subst this
      simp
    · have : a ≠ ⟨l, h⟩ := fun e => matrix_linear_ne_zero_lem_686 (by rw [e])
      simp [Ne.symm matrix_linear_ne_zero_lem_686, Ne.symm this]
  · have matrix_linear_ne_zero_lem_686 : (a : ι) ≠ l := fun e => h (e ▸ a.2)
    rw [pderiv_C, pderiv_X]
    simp [Ne.symm matrix_linear_ne_zero_lem_686]

private theorem deriv_eq_of_mvpoly_poly_lem_64 (a : V.dependent) (g : MvPolynomial ι K) :
    pderiv (Sum.inl a) (V.lift K g) = V.lift K (pderiv (a : ι) g) := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show V.lift K (X l) = V.artinGaloisDef_50 K l from aeval_X _ _, V.deriv_eq_lem_660 K a l]

private theorem deriv_eq_zero_of_mvpoly_poly_lem_18 (g : MvPolynomial ι K) :
    pderiv (Sum.inr ()) (V.lift K g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show V.lift K (X l) = V.artinGaloisDef_50 K l from aeval_X _ _]
    unfold artinGaloisDef_50
    split_ifs with h
    · simp [pderiv_X]
    · simp

private def matrixLinearDef_198 : Algebra.PreSubmersivePresentation (V.core_arithmetic_eq_lem_22764 K) (V.coreArithmeticDef_68 K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := V.matrixLinearDef_1220 K) id Function.injective_id

private theorem matrix_deriv_eq_lem_2 (i j : V.dependent ⊕ Unit) :
    (V.matrixLinearDef_198 K).jacobiMatrix i j = pderiv i (V.matrixLinearDef_1220 K j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem matrix_det_deriv_eq_lem_24 : (V.matrixLinearDef_198 K).jacobiMatrix.det =
    V.lift K (map (Int.castRingHom K)
      (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det) *
      V.lift K (map (Int.castRingHom K) V.Δ) := by
  set M := (V.matrixLinearDef_198 K).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, matrix_deriv_eq_lem_2, matrixLinearDef_1220, deriv_eq_zero_of_mvpoly_poly_lem_18]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ =
        ((V.lift K).toRingHom.comp (MvPolynomial.map (Int.castRingHom K))).mapMatrix
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, matrix_deriv_eq_lem_2, matrixLinearDef_1220, deriv_eq_of_mvpoly_poly_lem_64, pderiv_map]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, matrix_deriv_eq_lem_2, matrixLinearDef_1220, deriv_eq_zero_of_mvpoly_poly_lem_18, pderiv_X]

private theorem matrix_linear_prop_lem_4 : IsUnit (algebraMap (V.MvpolyPolyStruct376 K) (V.coreArithmeticDef_68 K)
    (V.lift K (map (Int.castRingHom K) V.Δ))) := by
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap (V.MvpolyPolyStruct376 K) (V.coreArithmeticDef_68 K) (X (Sum.inr ())), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (V.MvpolyPolyStruct376 K) (V.coreArithmeticDef_68 K)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

private def matrixLinearDef_1224 : Algebra.SubmersivePresentation (V.core_arithmetic_eq_lem_22764 K) (V.coreArithmeticDef_68 K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) where
  __ := V.matrixLinearDef_198 K
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, V.matrix_det_deriv_eq_lem_24 K,
      map_mul]
    refine IsUnit.mul_iff.mpr ⟨isUnit_of_dvd_unit ?_ (V.matrix_linear_prop_lem_4 K), V.matrix_linear_prop_lem_4 K⟩
    exact map_dvd _ (map_dvd _ (map_dvd _ V.matrix_det_dvd_fld))

private theorem matrix_linear_eq_lem_4218 : IsReduced (V.coreArithmeticDef_68 K) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (V.core_arithmetic_eq_lem_22764 K) (V.coreArithmeticDef_68 K) :=
    (V.matrixLinearDef_1224 K).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  let L := FractionRing (V.core_arithmetic_eq_lem_22764 K)
  have : IsReduced (L ⊗[V.core_arithmetic_eq_lem_22764 K] V.coreArithmeticDef_68 K) :=
    Algebra.FormallyUnramified.isReduced_of_field L _
  let f := Algebra.TensorProduct.includeRight (R := V.core_arithmetic_eq_lem_22764 K) (A := L) (B := V.coreArithmeticDef_68 K)
  have hf : Function.Injective f := by
    have : ⇑f = (LinearMap.rTensor (V.coreArithmeticDef_68 K) (Algebra.ofId (V.core_arithmetic_eq_lem_22764 K) L).toLinearMap).comp
        (Algebra.TensorProduct.lid (V.core_arithmetic_eq_lem_22764 K) (V.coreArithmeticDef_68 K)).symm.toLinearMap := by
      ext x; simp [f]
    rw [this]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective (V.core_arithmetic_eq_lem_22764 K) L)).comp
      (Algebra.TensorProduct.lid _ _).symm.injective
  exact isReduced_of_injective f hf

private theorem polynomial_rings_exists_lem_564 (f : MvPolynomial ι K)
    (hmem : V.lift K f ∈ Ideal.span (Set.range (V.matrixLinearDef_1220 K))) :
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i)) := by
  set δ := map (Int.castRingHom K) V.Δ
  set J := Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))
  let h_step_hyp_57198 : V.core_arithmetic_eq_lem_22764 K →+* Localization.Away δ :=
    eval₂Hom (algebraMap K (Localization.Away δ))
      (fun l => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (l : ι)))
  let χ : V.MvpolyPolyStruct376 K →+* Localization.Away δ := eval₂Hom h_step_hyp_57198
    (Sum.elim (fun a => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (a : ι)))
      (fun _ => IsLocalization.Away.invSelf δ))
  have hχ : ∀ g, χ (V.lift K g) = algebraMap (MvPolynomial ι K) (Localization.Away δ) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C k =>
      simp [χ, h_step_hyp_57198, lift,
        IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (Localization.Away δ)]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p l hp =>
      simp only [map_mul, hp]
      congr 1
      rw [show V.lift K (X l) = V.artinGaloisDef_50 K l from aeval_X _ _]
      unfold artinGaloisDef_50
      split_ifs with h <;> simp [χ, h_step_hyp_57198]
  have hIJ : Ideal.span (Set.range (V.matrixLinearDef_1220 K)) ≤
      Ideal.comap χ (Ideal.map (algebraMap (MvPolynomial ι K) (Localization.Away δ)) J) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with i | u
    · simp only [matrixLinearDef_1220, Sum.elim_inl, SetLike.mem_coe, Ideal.mem_comap, hχ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    · simp only [matrixLinearDef_1220, Sum.elim_inr, SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul,
        map_one, hχ]
      have : χ (X (Sum.inr ())) = IsLocalization.Away.invSelf δ := by simp [χ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
  have hf' := hIJ hmem
  rw [Ideal.mem_comap, hχ,
    IsLocalization.mem_map_algebraMap_iff (Submonoid.powers δ) (Localization.Away δ)] at hf'
  obtain ⟨⟨⟨a, ha⟩, ⟨m, k, rfl⟩⟩, h⟩ := hf'
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers δ) (Localization.Away δ)] at h
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := h
  refine ⟨j + k, ?_⟩
  have : δ ^ (j + k) * f = δ ^ j * a := by
    simp only at hc
    rw [← hc]; ring
  rw [this]
  exact J.mul_mem_left _ ha

end WittSubspaceNs72

private theorem IdealPrimeStruct68 {A : Type} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (S : Type) (_ : Field S) (φ : A →+* S), ∀ a, φ a = 0 → a ∈ 𝔭 :=
  ⟨FractionRing (A ⧸ 𝔭), inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭),
    fun a h => Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)) (by simpa using h))⟩

open WittSubspaceNs72 in
theorem ideal_eq_zero_lem_38 : MvpolyPolyIdealStruct44 := by
  intro ι _ _ V K _ f hf
  have hrel : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range (V.matrixLinearDef_1220 K)))
      (V.matrixLinearDef_1220 K j) = 0 :=
    fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (V.matrixLinearDef_1220 K))) (V.lift K f) = 0 := by
    have := V.matrix_linear_eq_lem_4218 K
    refine IsNilpotent.eq_zero ?_
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro 𝔭 h_step_hyp_14842
    have : 𝔭.IsPrime := h_step_hyp_14842
    obtain ⟨S, _, φ, hφ⟩ := IdealPrimeStruct68 𝔭
    let ψ : V.MvpolyPolyStruct376 K →+* S := φ.comp (Ideal.Quotient.mk _)
    let : Algebra K S := (ψ.comp (algebraMap K (V.MvpolyPolyStruct376 K))).toAlgebra
    have hψ : ∀ g : MvPolynomial ι K, aeval (fun l => ψ (V.artinGaloisDef_50 K l)) g = ψ (V.lift K g) := by
      intro g
      rw [lift, aeval_def, aeval_def, eval₂_comp_left]
      rfl
    have hz : ∀ g : MvPolynomial ι ℤ, aeval (fun l => ψ (V.artinGaloisDef_50 K l)) g =
        ψ (V.lift K (map (Int.castRingHom K) g)) := by
      intro g
      rw [← hψ, ← algebraMap_int_eq, aeval_map_algebraMap]
    have h_sum_hyp_360 : ∀ j, ψ (V.matrixLinearDef_1220 K j) = 0 := fun j => by
      simp only [ψ, RingHom.comp_apply, hrel, map_zero]
    have heq : ∀ i, aeval (fun l => ψ (V.artinGaloisDef_50 K l)) (V.eqn i) = 0 := fun i => by
      rw [hz]; exact h_sum_hyp_360 (Sum.inl i)
    have hΔ : aeval (fun l => ψ (V.artinGaloisDef_50 K l)) V.Δ ≠ 0 := by
      rw [hz]
      intro h
      have := h_sum_hyp_360 (Sum.inr ())
      simp [matrixLinearDef_1220, h] at this
    have hfx := hf S _ heq hΔ
    rw [hψ] at hfx
    exact hφ _ hfx
  have hmem : V.lift K f ∈ Ideal.span (Set.range (V.matrixLinearDef_1220 K)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  exact V.polynomial_rings_exists_lem_564 K f hmem

end Arithmetic2.AbelianHeights

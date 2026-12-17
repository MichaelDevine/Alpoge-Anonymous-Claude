module
public import Proofs.MvPolynomial.MvpolyIdealPrime3
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial
open scoped TensorProduct

namespace AuxNs426

variable {ι : Type} [DecidableEq ι] (V : AuxNs426 ι) (K : Type) [Field K]

private abbrev aux_decl_948 : Type := MvPolynomial {l : ι // l ∉ V.dependent} K

private abbrev mvpolyDef_306 : Type := MvPolynomial (V.dependent ⊕ Unit) (V.aux_decl_948 K)

private def aux_sym_271 (l : ι) : V.mvpolyDef_306 K :=
  if h : l ∈ V.dependent then X (Sum.inl ⟨l, h⟩) else C (X ⟨l, h⟩)

private def lift : MvPolynomial ι K →ₐ[K] V.mvpolyDef_306 K := aeval (V.aux_sym_271 K)

private def auxDef_10610 : V.dependent ⊕ Unit → V.mvpolyDef_306 K :=
  Sum.elim (fun i => V.lift K (map (Int.castRingHom K) (V.eqn i)))
    (fun _ => X (Sum.inr ()) * V.lift K (map (Int.castRingHom K) V.Δ) - 1)

private abbrev aux_decl_310 : Type := V.mvpolyDef_306 K ⧸ Ideal.span (Set.range (V.auxDef_10610 K))

private theorem mvpoly_eq_lem_176 (a : V.dependent) (l : ι) :
    pderiv (Sum.inl a) (V.aux_sym_271 K l) = V.lift K (pderiv (a : ι) (X l)) := by
  unfold aux_sym_271
  split_ifs with h
  · rw [pderiv_X, pderiv_X]
    by_cases aux_sym_8854 : (a : ι) = l
    · have : a = ⟨l, h⟩ := Subtype.ext aux_sym_8854
      subst this
      simp
    · have : a ≠ ⟨l, h⟩ := fun e => aux_sym_8854 (by rw [e])
      simp [Ne.symm aux_sym_8854, Ne.symm this]
  · have aux_sym_8854 : (a : ι) ≠ l := fun e => h (e ▸ a.2)
    rw [pderiv_C, pderiv_X]
    simp [Ne.symm aux_sym_8854]

private theorem mvpoly_eq_lem_76 (a : V.dependent) (g : MvPolynomial ι K) :
    pderiv (Sum.inl a) (V.lift K g) = V.lift K (pderiv (a : ι) g) := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show V.lift K (X l) = V.aux_sym_271 K l from aeval_X _ _, V.mvpoly_eq_lem_176 K a l]

private theorem mvpoly_eq_zero_lem_21 (g : MvPolynomial ι K) :
    pderiv (Sum.inr ()) (V.lift K g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show V.lift K (X l) = V.aux_sym_271 K l from aeval_X _ _]
    unfold aux_sym_271
    split_ifs with h
    · simp [pderiv_X]
    · simp

private def auxDef_1731 : Algebra.PreSubmersivePresentation (V.aux_decl_948 K) (V.aux_decl_310 K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := V.auxDef_10610 K) id Function.injective_id

private theorem mvpoly_eq_lem_34 (i j : V.dependent ⊕ Unit) :
    (V.auxDef_1731 K).jacobiMatrix i j = pderiv i (V.auxDef_10610 K j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem det_lem_51 : (V.auxDef_1731 K).jacobiMatrix.det =
    V.lift K (map (Int.castRingHom K)
      (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det) *
      V.lift K (map (Int.castRingHom K) V.Δ) := by
  set M := (V.auxDef_1731 K).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, mvpoly_eq_lem_34, auxDef_10610, mvpoly_eq_zero_lem_21]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ =
        ((V.lift K).toRingHom.comp (MvPolynomial.map (Int.castRingHom K))).mapMatrix
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, mvpoly_eq_lem_34, auxDef_10610, mvpoly_eq_lem_76, pderiv_map]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, mvpoly_eq_lem_34, auxDef_10610, mvpoly_eq_zero_lem_21, pderiv_X]

private theorem alg_hom_lem_3 : IsUnit (algebraMap (V.mvpolyDef_306 K) (V.aux_decl_310 K)
    (V.lift K (map (Int.castRingHom K) V.Δ))) := by
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap (V.mvpolyDef_306 K) (V.aux_decl_310 K) (X (Sum.inr ())), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (V.mvpolyDef_306 K) (V.aux_decl_310 K)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

private def auxDef_10625 : Algebra.SubmersivePresentation (V.aux_decl_948 K) (V.aux_decl_310 K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) where
  __ := V.auxDef_1731 K
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, V.det_lem_51 K,
      map_mul]
    refine IsUnit.mul_iff.mpr ⟨isUnit_of_dvd_unit ?_ (V.alg_hom_lem_3 K), V.alg_hom_lem_3 K⟩
    exact map_dvd _ (map_dvd _ (map_dvd _ V.matrix_fld_6))

private theorem aux_lem_9987 : IsReduced (V.aux_decl_310 K) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (V.aux_decl_948 K) (V.aux_decl_310 K) :=
    (V.auxDef_10625 K).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  let L := FractionRing (V.aux_decl_948 K)
  have : IsReduced (L ⊗[V.aux_decl_948 K] V.aux_decl_310 K) :=
    Algebra.FormallyUnramified.isReduced_of_field L _
  let f := Algebra.TensorProduct.includeRight (R := V.aux_decl_948 K) (A := L) (B := V.aux_decl_310 K)
  have hf : Function.Injective f := by
    have : ⇑f = (LinearMap.rTensor (V.aux_decl_310 K) (Algebra.ofId (V.aux_decl_948 K) L).toLinearMap).comp
        (Algebra.TensorProduct.lid (V.aux_decl_948 K) (V.aux_decl_310 K)).symm.toLinearMap := by
      ext x; simp [f]
    rw [this]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective (V.aux_decl_948 K) L)).comp
      (Algebra.TensorProduct.lid _ _).symm.injective
  exact isReduced_of_injective f hf

private theorem aux_sym_7359 (f : MvPolynomial ι K)
    (hmem : V.lift K f ∈ Ideal.span (Set.range (V.auxDef_10610 K))) :
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i)) := by
  set δ := map (Int.castRingHom K) V.Δ
  set J := Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))
  let h_step_50633 : V.aux_decl_948 K →+* Localization.Away δ :=
    eval₂Hom (algebraMap K (Localization.Away δ))
      (fun l => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (l : ι)))
  let χ : V.mvpolyDef_306 K →+* Localization.Away δ := eval₂Hom h_step_50633
    (Sum.elim (fun a => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (a : ι)))
      (fun _ => IsLocalization.Away.invSelf δ))
  have hχ : ∀ g, χ (V.lift K g) = algebraMap (MvPolynomial ι K) (Localization.Away δ) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C k =>
      simp [χ, h_step_50633, lift,
        IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (Localization.Away δ)]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p l hp =>
      simp only [map_mul, hp]
      congr 1
      rw [show V.lift K (X l) = V.aux_sym_271 K l from aeval_X _ _]
      unfold aux_sym_271
      split_ifs with h <;> simp [χ, h_step_50633]
  have hIJ : Ideal.span (Set.range (V.auxDef_10610 K)) ≤
      Ideal.comap χ (Ideal.map (algebraMap (MvPolynomial ι K) (Localization.Away δ)) J) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with i | u
    · simp only [auxDef_10610, Sum.elim_inl, SetLike.mem_coe, Ideal.mem_comap, hχ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    · simp only [auxDef_10610, Sum.elim_inr, SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul,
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

end AuxNs426

private theorem ring_hom_eq_zero_of_ideal_lem_2 {A : Type} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (S : Type) (_ : Field S) (φ : A →+* S), ∀ a, φ a = 0 → a ∈ 𝔭 :=
  ⟨FractionRing (A ⧸ 𝔭), inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭),
    fun a h => Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)) (by simpa using h))⟩

open AuxNs426 in
theorem aux_lem_25058 : mvpolyIdealAevalDef_5 := by
  intro ι _ _ V K _ f hf
  have hrel : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range (V.auxDef_10610 K)))
      (V.auxDef_10610 K j) = 0 :=
    fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (V.auxDef_10610 K))) (V.lift K f) = 0 := by
    have := V.aux_lem_9987 K
    refine IsNilpotent.eq_zero ?_
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro 𝔭 h_step_13091
    have : 𝔭.IsPrime := h_step_13091
    obtain ⟨S, _, φ, hφ⟩ := ring_hom_eq_zero_of_ideal_lem_2 𝔭
    let ψ : V.mvpolyDef_306 K →+* S := φ.comp (Ideal.Quotient.mk _)
    let : Algebra K S := (ψ.comp (algebraMap K (V.mvpolyDef_306 K))).toAlgebra
    have hψ : ∀ g : MvPolynomial ι K, aeval (fun l => ψ (V.aux_sym_271 K l)) g = ψ (V.lift K g) := by
      intro g
      rw [lift, aeval_def, aeval_def, eval₂_comp_left]
      rfl
    have hz : ∀ g : MvPolynomial ι ℤ, aeval (fun l => ψ (V.aux_sym_271 K l)) g =
        ψ (V.lift K (map (Int.castRingHom K) g)) := by
      intro g
      rw [← hψ, ← algebraMap_int_eq, aeval_map_algebraMap]
    have h_step_54689 : ∀ j, ψ (V.auxDef_10610 K j) = 0 := fun j => by
      simp only [ψ, RingHom.comp_apply, hrel, map_zero]
    have heq : ∀ i, aeval (fun l => ψ (V.aux_sym_271 K l)) (V.eqn i) = 0 := fun i => by
      rw [hz]; exact h_step_54689 (Sum.inl i)
    have hΔ : aeval (fun l => ψ (V.aux_sym_271 K l)) V.Δ ≠ 0 := by
      rw [hz]
      intro h
      have := h_step_54689 (Sum.inr ())
      simp [auxDef_10610, h] at this
    have hfx := hf S _ heq hΔ
    rw [hψ] at hfx
    exact hφ _ hfx
  have hmem : V.lift K f ∈ Ideal.span (Set.range (V.auxDef_10610 K)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  exact V.aux_sym_7359 K f hmem

end aux_sym_5167.aux_sym_6953

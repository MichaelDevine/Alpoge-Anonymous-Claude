module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part3
public import Proofs.AbelianHeights.CorollariesAbelianHeights418

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section SchemesCurvesNs798

variable {K F : Type} [Field K] [Field F] [Algebra K F] {W : WeierstrassCurve F}

private noncomputable def mvpolyPolyDef_630 : W.toAffine.Point → Polynomial K
  | .zero => 1
  | .some x y _ => minpoly K x * minpoly K y

private lemma artin_galois_prop_lem_622 (hint : ∀ z : F, IsIntegral K z) (P : W.toAffine.Point) :
    mvpolyPolyDef_630 (K := K) P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y _ => exact mul_ne_zero (minpoly.ne_zero (hint x)) (minpoly.ne_zero (hint y))

end SchemesCurvesNs798

theorem artin_galois_prop_of_discr_finrank_lem_2 (hU : IsAbelianHeightsExistsPred252) (h_subset_hyp_140 : IsSurjIffPred2) (h_step_hyp_44922 : PrimeProdZmodStruct)
    (K : Type) [Field K] [NumberField K] (W : Fin 2 → WeierstrassCurve K)
    (hW : ∀ i, (W i).Δ ≠ 0) (σ₀ : K →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (ι : L →+* ℂ), ι.comp (algebraMap K L) = σ₀ ∧
      (∃ ζ : L, ι ζ = zmodDef_408 p) ∧
      ∀ i (x y : ℂ) (h : ((W i).map σ₀).toAffine.Nonsingular x y),
        p • WeierstrassCurve.Affine.Point.some x y h = 0 → x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange := by
  classical
  choose e he _ using fun i => h_step_hyp_44922 K (W i) p (hW i) hp
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp0⟩
  obtain ⟨h_step_hyp_11688, h_norm_hyp_150⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) p
  have hint : ∀ z : AlgebraicClosure K, IsIntegral K z := fun z => Algebra.IsIntegral.isIntegral z
  let f : Polynomial K := minpoly K h_step_hyp_11688 * ∏ i, ∏ v, mvpolyPolyDef_630 (K := K) (e i v)
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := mul_ne_zero (minpoly.ne_zero (hint _)) (Finset.prod_ne_zero_iff.mpr
    fun i _ => Finset.prod_ne_zero_iff.mpr fun v _ => artin_galois_prop_lem_622 hint _)
  have h_step_hyp_46074 : ∀ i v, mvpolyPolyDef_630 (K := K) (e i v) ∣ f := fun i v =>
    dvd_mul_of_dvd_right ((Finset.dvd_prod_of_mem _ (Finset.mem_univ v)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ v, mvpolyPolyDef_630 (K := K) (e i v)) (Finset.mem_univ i))) _
  let L := IntermediateField.adjoin K (f.rootSet (AlgebraicClosure K))
  have hL : ∀ z, minpoly K z ∣ f → z ∈ L := fun z hz => IntermediateField.subset_adjoin K _
    (Polynomial.mem_rootSet.mpr ⟨core_arithmetic_eq_zero_lem_46, Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hz
      (minpoly.aeval K z)⟩)
  have hsplit : Polynomial.IsSplittingField K L f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L f
  have : Normal K L := Normal.of_isSplittingField f
  have : IsGalois K L := IsGalois.mk
  have : NumberField L := NumberField.of_module_finite K L
  let : Algebra K ℂ := σ₀.toAlgebra
  let ι₁ : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let ι : L →+* ℂ := (ι₁.comp L.val).toRingHom
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι,
    ?_, ?_, ?_⟩
  · ext a
    exact ι₁.commutes a
  · have hξ : IsPrimitiveRoot (ι₁ h_step_hyp_11688) p := h_norm_hyp_150.map_of_injective ι₁.toRingHom.injective
    have hr : zmodDef_408 p ^ p = 1 := by
      rw [zmodDef_408, ← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨k, -, hk⟩ := hξ.eq_pow_of_pow_eq_one hr
    exact ⟨⟨h_step_hyp_11688, hL h_step_hyp_11688 (dvd_mul_right _ _)⟩ ^ k, by rw [map_pow]; exact hk⟩
  · intro i x y h hP
    have hΔ : ((W i).map σ₀).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero σ₀).mpr (hW i)
    obtain ⟨Λ, e', -, -, -, h_step_hyp_12056, -⟩ := inj_zmod_exists_of_prime_lem_2 hU h_subset_hyp_140 _ hΔ p
    let g : (Fin 2 → ZMod p) → ((W i).map σ₀).toAffine.Point :=
      fun v => WeierstrassCurve.Affine.Point.map (W' := W i) ι₁ (e i v)
    have hg : ∀ v, p • g v = 0 := fun v => by
      have core_arithmetic_eq_lem_15176 : p • v = 0 := by
        ext j
        simp
      have key : p • e i v = 0 := by rw [← map_nsmul, core_arithmetic_eq_lem_15176, map_zero]
      have mvpoly_poly_coeff_eq_lem_106 := congrArg (WeierstrassCurve.Affine.Point.map (W' := W i) ι₁) key
      rw [map_nsmul, map_zero] at mvpoly_poly_coeff_eq_lem_106
      exact mvpoly_poly_coeff_eq_lem_106
    choose φ hφ using fun v => AddMonoidHom.mem_range.mp (h_step_hyp_12056 (g v) (hg v))
    have h_inj_hyp_330 : Function.Injective φ := fun v v' core_arithmetic_eq_lem_15176 =>
      (he i).1 (WeierstrassCurve.Affine.Point.map_injective (W' := W i) ι₁
        (show g v = g v' by rw [← hφ v, ← hφ v', core_arithmetic_eq_lem_15176]))
    obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.mp (h_step_hyp_12056 _ hP)
    obtain ⟨v, rfl⟩ := Finite.injective_iff_surjective.mp h_inj_hyp_330 w
    rw [hφ v] at hw
    simp only [g] at hw
    have hc := h_step_hyp_46074 i v
    cases matrix_linear_eq_of_mvpoly_poly_lem_12 : e i v with
    | zero =>
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at hw
      cases hw
    | some x' y' h' =>
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12, WeierstrassCurve.Affine.Point.map_some] at hw
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at hc
      obtain ⟨rfl, rfl⟩ := WeierstrassCurve.Affine.Point.some.inj hw
      exact ⟨RingHom.mem_fieldRange.mpr ⟨⟨x', hL x' ((dvd_mul_right _ _).trans hc)⟩, rfl⟩,
        RingHom.mem_fieldRange.mpr ⟨⟨y', hL y' ((dvd_mul_left _ _).trans hc)⟩, rfl⟩⟩

end Corollaries

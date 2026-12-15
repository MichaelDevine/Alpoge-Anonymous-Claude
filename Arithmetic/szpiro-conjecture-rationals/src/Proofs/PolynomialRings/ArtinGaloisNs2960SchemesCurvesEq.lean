module
public import Proofs.PolynomialRings.PolynomialRingsNs800MvpolyPolyMem

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core MvPolynomial PolynomialRingsNs800

theorem schemes_curves_eq_lem_866 : IsCoreArithmeticEqPred502 := by
  intro hS X b₀ b n s d F _ _ x₀ σ t 𝔽 S f R 𝓜 hF hn hP hH hδ hx hζ
  have mon : ∀ y : artinGaloisDef_1112 s, (minpoly (mvpolyPolyDef_380 s) y).Monic := fun y => minpoly.monic (integralClosure.isIntegral y)
  obtain ⟨L, fin, galois_mem_lem_4, card, root, emb⟩ := hS F ((minpoly (mvpolyPolyDef_380 s) 𝔽.Θ).map (aeval t).toRingHom)
    ((mon _).map _).ne_zero
  have sum_exists_of_lin_indep_lem : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fin }
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : mvpolyPolyDef_380 s →+* ℂ, χ₀ = 𝔽.χ.comp artinGaloisDef_46 := ⟨_, rfl⟩
  have coreArithmeticDef_482 : (algebraMap ℚ ℂ).comp (aeval t).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have eL : (algebraMap L ℂ).comp (aeval fun i => (t i : L)).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have inj := (algebraMap L ℂ).injective
  have polyDef_58 : ∀ (q : Polynomial (mvpolyPolyDef_380 s)) (y : L),
      algebraMap L ℂ (q.eval₂ (aeval fun i => (t i : L)).toRingHom y) = q.eval₂ χ₀ (algebraMap L ℂ y) := fun q y => by
    rw [Polynomial.hom_eval₂, eL]
  have h_step_hyp_55324 : ∀ q : Polynomial (mvpolyPolyDef_380 s), 𝔽.χ (Polynomial.aeval 𝔽.Θ q) = q.eval₂ χ₀ (𝔽.χ 𝔽.Θ) := fun q => by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hχ₀]
  have artin_galois_eq_zero_lem_728 : ∀ z : ℂ, (minpoly (mvpolyPolyDef_380 s) 𝔽.Θ).eval₂ χ₀ z = 0 → ∃ y : L, algebraMap L ℂ y = z := fun z hz =>
    ⟨⟨z, root z (by rwa [Polynomial.aeval_def, Polynomial.eval₂_map, coreArithmeticDef_482])⟩, rfl⟩
  have polynomial_rings_lt_lem_158 : (minpoly (mvpolyPolyDef_380 s) 𝔽.Θ).eval₂ χ₀ (𝔽.χ 𝔽.Θ) = 0 := by rw [← h_step_hyp_55324, minpoly.aeval, map_zero]
  obtain ⟨ϑ, val_fld_2606⟩ := artin_galois_eq_zero_lem_728 _ polynomial_rings_lt_lem_158
  have logSumDef_26 : aeval t R.dl ≠ 0 := ne_zero_of_dvd_ne_zero hδ (map_dvd _ R.ne.2)
  have ne : ∀ {P : mvpolyPolyDef_380 s}, aeval t P ≠ 0 → χ₀ P ≠ 0 := fun h => coreArithmeticDef_482 ▸ (map_ne_zero (algebraMap ℚ ℂ)).2 h
  have h_step_hyp_41772 : algebraMap L ℂ (aeval (fun i => (t i : L)) R.dl) = χ₀ R.dl := DFunLike.congr_fun eL _
  have matrixLinearDef_724 : aeval (fun i => (t i : L)) R.dl ≠ 0 := fun h => ne logSumDef_26 (by rw [← h_step_hyp_41772, h, map_zero])
  have sep := R.sep 𝔽.χ (by have := ne hδ; rwa [hχ₀] at this)
  rw [← hχ₀] at sep
  have h_eq_zero_hyp_44 : (minpoly (mvpolyPolyDef_380 s) 𝔽.Θ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ = 0 :=
    inj (by rw [polyDef_58, val_fld_2606, polynomial_rings_lt_lem_158, map_zero])
  have val : ∀ φ, aeval (fun i => (t i : L)) R.dl * 𝓜.val Empty.elim t ϑ φ =
      (R.el φ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ := fun φ => by
    rw [ArtinGaloisNs80.val, hP.el, hP.dl, polynomial_rings_eq_of_mvpoly_poly_lem_1222, mvpoly_poly_eq_lem_834, mul_div_cancel₀ _ matrixLinearDef_724]
  have h_step_hyp_51516 : ∀ φ (y : artinGaloisDef_1112 s) (g : ℤ), (g : artinGaloisDef_666 s) * f φ = y →
      g * algebraMap L ℂ (𝓜.val Empty.elim t ϑ φ) = 𝔽.χ y := fun φ y g h => by
    have h1 : (g : artinGaloisDef_1112 s) * Polynomial.aeval 𝔽.Θ (R.el φ) = artinGaloisDef_46 R.dl * y := Subtype.ext (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubringClass.coe_intCast, ← R.rel, ← h, mul_left_comm])
    have h2 := congrArg 𝔽.χ h1
    have h3 : 𝔽.χ (artinGaloisDef_46 R.dl) = χ₀ R.dl := by rw [hχ₀, RingHom.comp_apply]
    rw [map_mul, map_mul, map_intCast, h_step_hyp_55324, ← val_fld_2606, ← polyDef_58, ← val, map_mul, h_step_hyp_41772, h3, mul_left_comm] at h2
    exact mul_left_cancel₀ (ne logSumDef_26) h2
  have split : ∀ q : Polynomial (mvpolyPolyDef_380 s), (∀ z, (q.map χ₀).IsRoot z → ∃ y : L, algebraMap L ℂ y = z) →
      ((q.map (rename .inr).toRingHom).map (mvpolyPolyDef_454 Empty.elim fun i => (t i : L))).Splits := fun q h => by
    rw [Polynomial.map_map, mvpoly_poly_abs_eq_lem_66]
    refine Polynomial.Splits.of_splits_map (algebraMap L ℂ) (IsAlgClosed.splits _) fun z hz => h z ?_
    rw [Polynomial.map_map, eL] at hz
    exact Polynomial.isRoot_of_mem_roots hz
  obtain ⟨Γ, hΓ, -, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_mem_lem_552 R matrixLinearDef_724.isUnit h_eq_zero_hyp_44 val
  let e : (F →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] L) :=
    { toFun := fun τ => τ.codRestrict L.toSubalgebra (emb τ)
      invFun := fun τ => L.val.comp τ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨L, inferInstance, sum_exists_of_lin_indep_lem, galois_mem_lem_4, σ.trans e, ϑ, Γ, ⟨hH, ?_, fun φ => ?_, ?_, ⟨?_, fun φ => ?_⟩, ?_⟩, hΓ, core_arithmetic_eq_lem_15176,
    fun i => inj ?_, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) ?_ inj⟩
  · rwa [hP.dl, mvpoly_poly_eq_lem_834]
  · rw [hP.mp, Polynomial.map_map, mvpoly_poly_abs_eq_lem_66, ← Polynomial.separable_map (algebraMap ℚ ℂ), Polynomial.map_map, coreArithmeticDef_482]
    exact (sep φ).1
  · refine card.trans ((Nat.factorial_le ?_).trans hn)
    exact Nat.add_le_add (Polynomial.natDegree_map_le.trans 𝔽.hΘ.2) hF.le
  · rw [hP.W]
    exact split _ fun z hz => artin_galois_eq_zero_lem_728 z (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz)
  · rw [hP.mp]
    refine split _ fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := (sep φ).2 z hz
    obtain ⟨y, rfl⟩ := artin_galois_eq_zero_lem_728 u (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hu)
    exact ⟨_, polyDef_58 _ y⟩
  · rwa [hP.W, polynomial_rings_eq_of_mvpoly_poly_lem_1222]
  · have matrixLinearDef_936 : (𝔽.g₀ : artinGaloisDef_666 s) ≠ 0 := Int.cast_ne_zero.2 𝔽.hg.1
    have h1 := h_step_hyp_51516 (artinGaloisDef_294 i) (𝔽.y i) 𝔽.g₀ (by
      rw [hx, ArtinGaloisNs2150.conj]
      push_cast
      exact mul_div_cancel₀ _ matrixLinearDef_936)
    rw [(𝔽.hy i).2.2] at h1
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 𝔽.hg.1) h1
  · have h1 := h_step_hyp_51516 artinGaloisDef_622 𝔽.ζ 1 (by rw [hζ, Int.cast_one, one_mul]; rfl)
    rw [Int.cast_one, one_mul] at h1
    exact h1 ▸ 𝔽.hζ.2.2

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

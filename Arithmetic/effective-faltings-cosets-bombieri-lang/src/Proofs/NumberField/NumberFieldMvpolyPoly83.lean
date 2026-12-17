module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq34

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core MvPolynomial MvpolyPolyNs34

theorem aux_lem_7183 : auxDef_2441 := by
  intro hS X b₀ b n s d F _ _ x₀ σ t 𝔽 S f R 𝓜 hF hn hP hH hδ hx hζ
  have mon : ∀ y : auxDef_9537 s, (minpoly (mvpolyDef_89 s) y).Monic := fun y => minpoly.monic (integralClosure.isIntegral y)
  obtain ⟨L, fin, aux_sym_7594, card, root, emb⟩ := hS F ((minpoly (mvpolyDef_89 s) 𝔽.Θ).map (aeval t).toRingHom)
    ((mon _).map _).ne_zero
  have aux_sym_1319 : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fin }
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : mvpolyDef_89 s →+* ℂ, χ₀ = 𝔽.χ.comp ringHomDef := ⟨_, rfl⟩
  have aux_sym_1855 : (algebraMap ℚ ℂ).comp (aeval t).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have eL : (algebraMap L ℂ).comp (aeval fun i => (t i : L)).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have inj := (algebraMap L ℂ).injective
  have aux_sym_4258 : ∀ (q : Polynomial (mvpolyDef_89 s)) (y : L),
      algebraMap L ℂ (q.eval₂ (aeval fun i => (t i : L)).toRingHom y) = q.eval₂ χ₀ (algebraMap L ℂ y) := fun q y => by
    rw [Polynomial.hom_eval₂, eL]
  have h_step_48982 : ∀ q : Polynomial (mvpolyDef_89 s), 𝔽.χ (Polynomial.aeval 𝔽.Θ q) = q.eval₂ χ₀ (𝔽.χ 𝔽.Θ) := fun q => by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hχ₀]
  have aux_sym_8209 : ∀ z : ℂ, (minpoly (mvpolyDef_89 s) 𝔽.Θ).eval₂ χ₀ z = 0 → ∃ y : L, algebraMap L ℂ y = z := fun z hz =>
    ⟨⟨z, root z (by rwa [Polynomial.aeval_def, Polynomial.eval₂_map, aux_sym_1855])⟩, rfl⟩
  have aux_sym_6643 : (minpoly (mvpolyDef_89 s) 𝔽.Θ).eval₂ χ₀ (𝔽.χ 𝔽.Θ) = 0 := by rw [← h_step_48982, minpoly.aeval, map_zero]
  obtain ⟨ϑ, aux_sym_4395⟩ := aux_sym_8209 _ aux_sym_6643
  have aux_sym_10281 : aeval t R.dl ≠ 0 := ne_zero_of_dvd_ne_zero hδ (map_dvd _ R.ne.2)
  have ne : ∀ {P : mvpolyDef_89 s}, aeval t P ≠ 0 → χ₀ P ≠ 0 := fun h => aux_sym_1855 ▸ (map_ne_zero (algebraMap ℚ ℂ)).2 h
  have h_step_36855 : algebraMap L ℂ (aeval (fun i => (t i : L)) R.dl) = χ₀ R.dl := DFunLike.congr_fun eL _
  have aux_sym_5214 : aeval (fun i => (t i : L)) R.dl ≠ 0 := fun h => ne aux_sym_10281 (by rw [← h_step_36855, h, map_zero])
  have sep := R.sep 𝔽.χ (by have := ne hδ; rwa [hχ₀] at this)
  rw [← hχ₀] at sep
  have h_step_17928 : (minpoly (mvpolyDef_89 s) 𝔽.Θ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ = 0 :=
    inj (by rw [aux_sym_4258, aux_sym_4395, aux_sym_6643, map_zero])
  have val : ∀ φ, aeval (fun i => (t i : L)) R.dl * 𝓜.val Empty.elim t ϑ φ =
      (R.el φ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ := fun φ => by
    rw [AuxNs400.val, hP.el, hP.dl, aeval_eval_eq_of_mvpoly_lem_71, aeval_eq_of_mvpoly_lem_69, mul_div_cancel₀ _ aux_sym_5214]
  have h_step_45623 : ∀ φ (y : auxDef_9537 s) (g : ℤ), (g : auxDef_5737 s) * f φ = y →
      g * algebraMap L ℂ (𝓜.val Empty.elim t ϑ φ) = 𝔽.χ y := fun φ y g h => by
    have h1 : (g : auxDef_9537 s) * Polynomial.aeval 𝔽.Θ (R.el φ) = ringHomDef R.dl * y := Subtype.ext (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubringClass.coe_intCast, ← R.rel, ← h, mul_left_comm])
    have h2 := congrArg 𝔽.χ h1
    have h3 : 𝔽.χ (ringHomDef R.dl) = χ₀ R.dl := by rw [hχ₀, RingHom.comp_apply]
    rw [map_mul, map_mul, map_intCast, h_step_48982, ← aux_sym_4395, ← aux_sym_4258, ← val, map_mul, h_step_36855, h3, mul_left_comm] at h2
    exact mul_left_cancel₀ (ne aux_sym_10281) h2
  have split : ∀ q : Polynomial (mvpolyDef_89 s), (∀ z, (q.map χ₀).IsRoot z → ∃ y : L, algebraMap L ℂ y = z) →
      ((q.map (rename .inr).toRingHom).map (aux_sym_3563 Empty.elim fun i => (t i : L))).Splits := fun q h => by
    rw [Polynomial.map_map, aux_eq_lem_14593]
    refine Polynomial.Splits.of_splits_map (algebraMap L ℂ) (IsAlgClosed.splits _) fun z hz => h z ?_
    rw [Polynomial.map_map, eL] at hz
    exact Polynomial.isRoot_of_mem_roots hz
  obtain ⟨Γ, hΓ, -, aux_sym_6589⟩ := subring_mem_of_aeval_eval_lem R aux_sym_5214.isUnit h_step_17928 val
  let e : (F →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] L) :=
    { toFun := fun τ => τ.codRestrict L.toSubalgebra (emb τ)
      invFun := fun τ => L.val.comp τ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨L, inferInstance, aux_sym_1319, aux_sym_7594, σ.trans e, ϑ, Γ, ⟨hH, ?_, fun φ => ?_, ?_, ⟨?_, fun φ => ?_⟩, ?_⟩, hΓ, aux_sym_6589,
    fun i => inj ?_, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) ?_ inj⟩
  · rwa [hP.dl, aeval_eq_of_mvpoly_lem_69]
  · rw [hP.mp, Polynomial.map_map, aux_eq_lem_14593, ← Polynomial.separable_map (algebraMap ℚ ℂ), Polynomial.map_map, aux_sym_1855]
    exact (sep φ).1
  · refine card.trans ((Nat.factorial_le ?_).trans hn)
    exact Nat.add_le_add (Polynomial.natDegree_map_le.trans 𝔽.hΘ.2) hF.le
  · rw [hP.W]
    exact split _ fun z hz => aux_sym_8209 z (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz)
  · rw [hP.mp]
    refine split _ fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := (sep φ).2 z hz
    obtain ⟨y, rfl⟩ := aux_sym_8209 u (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hu)
    exact ⟨_, aux_sym_4258 _ y⟩
  · rwa [hP.W, aeval_eval_eq_of_mvpoly_lem_71]
  · have aux_sym_6713 : (𝔽.g₀ : auxDef_5737 s) ≠ 0 := Int.cast_ne_zero.2 𝔽.hg.1
    have h1 := h_step_45623 (auxDef_2158 i) (𝔽.y i) 𝔽.g₀ (by
      rw [hx, AuxNs4659.conj]
      push_cast
      exact mul_div_cancel₀ _ aux_sym_6713)
    rw [(𝔽.hy i).2.2] at h1
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 𝔽.hg.1) h1
  · have h1 := h_step_45623 auxDef_5339 𝔽.ζ 1 (by rw [hζ, Int.cast_one, one_mul]; rfl)
    rw [Int.cast_one, one_mul] at h1
    exact h1 ▸ 𝔽.hζ.2.2

end aux_sym_5167.aux_sym_10678.AuxNs6472

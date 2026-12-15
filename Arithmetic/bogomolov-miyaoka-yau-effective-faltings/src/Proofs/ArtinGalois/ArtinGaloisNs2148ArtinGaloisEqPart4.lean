import Proofs.PolynomialRings.ArtinGaloisNs2148Flat

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open Module IntermediateField

theorem artin_galois_eq_zero_lem_786 {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (D : Derivation ℤ Ω Ω)
    (h : ∀ c, D (algebraMap K Ω c) = 0) {x : Ω} (hx : IsAlgebraic K x) : D x = 0 := by
  let D' : Derivation K Ω Ω :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c y => by simp [Algebra.smul_def, h]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have e := D'.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_mul, mul_eq_zero] at e
  exact e.resolve_left ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x))

theorem artin_galois_eq_lem_996 : IsPolynomialRingsEqPred1532 := by
  intro cl pa core ex el norm_sum_le_lem_4 mm mv ac sq sum_le_lem_288 de act g Ω F _ _ _ _ hG L Ω' _ _ _ _ _ _ t hb N φ hφ ⟨x, hx⟩
  have := N.2
  rcases lt_or_ge g (10 ^ 20) with hg | hg
  · have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
    nlinarith
  have := hG.polynomial_rings_mem_of_has_deriv_deriv_lem
  have := hG.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_182
  have := hG.alg
  have := hb.closed
  let _ : Algebra (absDef_170 Ω F) Ω' := φ.toRingHom.toAlgebra
  let ι₀ : Ω →ₐ[absDef_170 Ω F] Ω' := IsAlgClosed.lift
  have h_inj_hyp_350 : ∀ μ : absDef_170 Ω F, ι₀ μ.1 = φ μ := ι₀.commutes
  let ι : Ω →ₐ[ℂ] Ω' := { ι₀.toRingHom with
    commutes' := fun c => (h_inj_hyp_350 (algebraMap ℂ _ c)).trans (φ.commutes c) }
  obtain ⟨F', _, _, j, hj⟩ := ex Ω F Ω' ι.toRingHom
  obtain ⟨_, hg', -⟩ := el.1 Ω F Ω' F' _ j hj
  rw [hG.finrank_mem_lem_8] at hg'
  have hle : adjoin L⟮t⟯ (Set.range φ) ≤ N.1 := adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact hφ y)
  let N₀ : CoreArithmeticNs172 L t := ⟨adjoin L⟮t⟯ (Set.range φ), .of_injective (inclusion hle).toLinearMap (inclusion hle).injective⟩
  obtain ⟨d₀, d, h₀, hd, hind⟩ := ac L Ω' t hb ι.fieldRange (3 * g - 4)
    ((AlgEquiv.ofInjectiveField ι).trdeg_eq.symm.trans (by rw [hG.dim]; congr 1; omega)) ⟨φ x, ⟨x.1, h_inj_hyp_350 x⟩, hx⟩
  have h_step_hyp_9218 : ∀ X : Frame Ω' F', ∃ (a₀ : Derivation ℤ F' F') (a : Fin (3 * g - 4) → Derivation ℤ F' F'),
      (ConvexMeasureNs256 d₀ a₀ ∧ ∀ i, ConvexMeasureNs256 (d i) (a i)) ∧
        ∀ q ∈ X.R 2 0, sumDef_80 X a₀ q = 0 → (∀ i, sumDef_80 X (a i) q = 0) → q = 0 := by
    intro X
    choose l hl using fun δ => ((pa Ω' F' X).1 δ 0).exists
    refine ⟨l d₀, fun i => l (d i), ⟨(hl _).1, fun i => (hl _).1⟩, fun q hq e₀ e => ?_⟩
    refine (sq Ω' F' X (Option (Fin (3 * g - 4))) (fun o => o.elim d₀ d) (fun o => l (o.elim d₀ d)) (by omega)
      (by simp; omega) fun o => (hl _).1).1 (fun c hc => ?_) q hq (by rintro (_ | i); exacts [e₀, e i])
    have hL : PolynomialRingsChainNs4 (∑ o, c o • o.elim d₀ d) := fun z => by
      have : d₀ (algebraMap ℂ Ω' z) = 0 := by rw [IsScalarTower.algebraMap_apply ℂ L Ω', h₀.2]
      simp [Fintype.sum_option, this, fun i => (hd i).1 z]
    have : CharZero (absDef_170 Ω F) := charZero_of_injective_ringHom (algebraMap ℂ _).injective
    obtain ⟨c₀, c₁⟩ := hind (c none) (fun i => c (some i)) (by
      rintro _ ⟨y, rfl⟩
      have := artin_galois_eq_zero_lem_786 (K := absDef_170 Ω F) _
        (fun μ => mv Ω' F' (by omega) _ hL hc _ (h_inj_hyp_350 μ ▸ (mm Ω F Ω' F' ι j hj μ.1 μ.2 1).1))
        ((Algebra.IsAlgebraic.isAlgebraic y).algHom ι₀)
      simp [Fintype.sum_option] at this
      exact this)
    funext o
    rcases o with _ | i
    exacts [c₀, congrFun c₁ i]
  have hna : ∀ ψ : F' ≃ₐ[Ω'] F', ψ = 1 := by
    obtain ⟨y, hy, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := Ω') (F := F')
    obtain ⟨D, hD⟩ := cl.val_fld_2444 Ω' F' y fun c hc => hy (hc ▸ isAlgebraic_algebraMap c)
    obtain ⟨a₀, a, hl, hi⟩ := h_step_hyp_9218 ⟨y, D, hD⟩
    exact sum_le_lem_288 Ω' F' ⟨y, D, hD⟩ (by omega) fun q hq h => hi q hq (h _ _ hl.1) fun i => h _ _ (hl.2 i)
  obtain ⟨C, hC⟩ := act L Ω' F' t hb N₀ hna fun γ => by
    let _ : Algebra Ω Ω' := ι₀.toRingHom.toAlgebra
    have := IsScalarTower.of_algebraMap_eq (R := absDef_170 Ω F) (S := Ω) (A := Ω') fun μ => (h_inj_hyp_350 μ).symm
    have : IsAlgClosure (absDef_170 Ω F) Ω := ⟨inferInstance, inferInstance⟩
    let γ' : Ω' ≃ₐ[absDef_170 Ω F] Ω' := { γ.toRingEquiv with
      commutes' := fun μ => γ.commutes ⟨φ μ, subset_adjoin _ _ ⟨μ, rfl⟩⟩ }
    exact norm_sum_le_lem_4 Ω F Ω' F' _ j hj (γ'.restrictNormal Ω).toRingEquiv γ.toRingEquiv
      (fun c => (γ'.restrictNormal_commutes Ω c).symm)
      (de g Ω F hG (by omega) _ fun μ hμ => (γ'.restrictNormal Ω).commutes ⟨μ, hμ⟩)
  obtain ⟨a₀, a, hl, hi⟩ := h_step_hyp_9218 C.X
  have key := core L Ω' F' t hb (by omega) C (by omega) _ d₀ d a₀ a ⟨by omega, h₀, fun i => (hd i).2, hl, hi⟩
    fun σ j' hj' c hc => by
      rw [hC] at hc
      let σ' : Ω' ≃ₐ[ℂ] Ω' := { σ.toRingEquiv with
        commutes' := fun z => by
          rw [IsScalarTower.algebraMap_apply ℂ L Ω']
          exact σ.commutes (algebraMap L L⟮t⟯ _) }
      induction hc using adjoin_induction with
      | mem z hz =>
        obtain ⟨μ, rfl⟩ := hz
        exact h_inj_hyp_350 μ ▸ (mm Ω F Ω' F' ι j hj μ.1 μ.2 σ').2 ⟨j', hj'⟩
      | algebraMap c => exact σ.commutes c
      | add a b _ _ ha hb => rw [map_add, ha, hb]
      | mul a b _ _ ha hb => rw [map_mul, ha, hb]
      | inv a _ ha => rw [map_inv₀, ha]
  rw [hg', hC] at key
  exact key.trans (Nat.mul_le_mul_left _ (LinearMap.finrank_le_finrank_of_injective (f := (inclusion hle).toLinearMap)
    (inclusion hle).injective))

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrimePart2

section

noncomputable section

namespace ExplicitBounds.ArtinGaloisNs3096

open MvPolynomial

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_358 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

private def mvpolyPolyDef_90 (γ ι : Type) :
    MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

private theorem mvpoly_poly_eq_lem_690 {γ ι S : Type} [CommRing S] (c : γ → S)
    (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_56 c x f = (mvpolyPolyDef_90 γ ι f).eval₂ (aeval c).toRingHom x := by
  have h : mvpolyPolyDef_56 c x =
      (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
        (mvpolyPolyDef_90 γ ι).toRingHom :=
    polynomial_rings_eq_of_mvpoly_poly_lem_358 fun i => by cases i <;> simp [mvpolyPolyDef_56, mvpolyPolyDef_90]
  exact RingHom.congr_fun h f

theorem artin_galois_finite_lem_50 (X : WittSubspaceStruct66) (γ : Type) (c : γ →
    X.K)
    (hc : X.κ = IntermediateField.adjoin ℚ (Set.range c)) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K := by
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))
  have h_le_hyp_11166 : X.κ ≤ L := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _
      (by rw [Set.Sum.elim_range]; exact Set.subset_union_left)
  have h_mem_hyp_3310 : ∀ i, X.T i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
  have hle : (Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ ≤ L.toSubalgebra :=
    fun _ hz => (Algebra.adjoin_le (S := (IntermediateField.extendScalars h_le_hyp_11166).toSubalgebra)
      (Set.range_subset_iff.2 h_mem_hyp_3310)) hz
  have hint : ∀ y : X.K, IsIntegral L y := fun y => by
    have h : IsAlgebraic ((Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ) y :=
      X.basis.isAlgebraic.isAlgebraic y
    exact (IsAlgebraic.tower_top_of_subalgebra_le hle h).isIntegral
  obtain ⟨S, hS⟩ := X.fg
  have htop : IntermediateField.adjoin L (S : Set X.K) = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff]
    have h_step_hyp_47196 : (IntermediateField.adjoin X.κ (S : Set X.K)).restrictScalars ℚ = ⊤ := by
      rw [hS, IntermediateField.restrictScalars_top]
    rw [← h_step_hyp_47196, IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin.mono _ _ _
      (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 h_le_hyp_11166))
  have := IntermediateField.finiteDimensional_adjoin (K := L) (S := (S : Set X.K))
    fun y _ => hint y
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem polynomial_rings_eq_lem_6494 : ArtinGaloisStruct378 := by
  intro K _ _ κ γ ι c x hc hx S _ c' x' h_exists_hyp_278 f hf
  set F := mvpolyPolyDef_90 γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c).toRingHom :=
    polynomial_rings_eq_of_mvpoly_poly_lem_358 fun g => by simp [φ]
  have mvpoly_poly_coeff_eq_lem_106 : map φ.toRingHom F = 0 := by
    refine algebraicIndependent_iff.mp hx _ ?_
    rw [aeval_def, eval₂_map, hcomp, hF, ← mvpoly_poly_eq_lem_690]
    exact hf
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := fun m => by
    have h := RingHom.congr_fun hcomp (F.coeff m)
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      simpa [coeff_map] using congrArg (fun p => p.coeff m) mvpoly_poly_coeff_eq_lem_106
    rw [RingHom.comp_apply, h1, map_zero] at h
    exact h.symm
  have witt_subspace_eq_zero_lem_174 : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    simpa [coeff_map] using h_exists_hyp_278 _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [mvpoly_poly_eq_lem_690, eval₂_eq_eval_map, ← hF, witt_subspace_eq_zero_lem_174, map_zero]

end ExplicitBounds.ArtinGaloisNs3096

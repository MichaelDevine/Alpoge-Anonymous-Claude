module
public import Proofs.WittSubspace.ExplicitInequalitiesWittCoeffEqMvpoly
public import Proofs.PolynomialRings.SchemesCurvesNs28PolynomialRings678

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial MatrixLinearNs24.SchemesCurvesNs28

theorem witt_subspace_eq_of_prime_coeff_lem {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → ArtinGaloisNs1088 p (polynomialRingsDef_678.θ ⊕ polynomialRingsDef_678.η) k) (g w : ℕ)
    (hx : ∀ j, (x j (.inl ())).coeff 0 ^ w ≠ 0) :
    polynomialRingsDef_678.PrimeStruct148 x g w fun _ => rename (IsWittSubspaceLtPred polynomialRingsDef_678) (X (.inl ()) ^ w) where
  homogeneous _ := weighted_homog_eq_of_mvpoly_poly_lem_14 p <| by
    simpa [Cone.mvpolyPolyIdealDef] using (isWeightedHomogeneous_X k polynomialRingsDef_678.mvpolyPolyIdealDef (.inl ())).pow w
  discr_log_abs_le_lem_54 _ := by
    refine le_trans (Finset.sup_le fun d hd => ?_) (Nat.zero_le g)
    exact (weighted_homog_eq_of_mvpoly_poly_lem _ (mem_support_iff.mp hd)).le
  exists_ne_zero j := ⟨(), (coeff_eq_of_mvpoly_poly_lem_150 (𝒞 := polynomialRingsDef_678) (x j) _).trans_ne (by
    simpa only [map_pow, aeval_X] using hx j)⟩
  cross _ _ _ _ _ _ _ := rfl
  scale _ _ _ y _ _ t ht := by
    refine (coeff_eq_of_mvpoly_poly_lem_150 (𝒞 := polynomialRingsDef_678) _ _).trans
      (Eq.trans ?_ (coeff_eq_of_mvpoly_poly_lem_150 (𝒞 := polynomialRingsDef_678) y _).symm)
    simp only [coeff_eq_of_witt_lem_92 ht]

theorem mvpoly_poly_coeff_le_lem_112 : polynomialRingsDef_678.AbelianHeightsNs38 1 := by
  have matrix_linear_le_lem_796 : ∀ a, |(1 : MvPolynomial (polynomialRingsDef_678.θ ⊕ polynomialRingsDef_678.η) ℤ).coeff a| ≤ ((1 : ℕ) : ℤ) := by
    intro a
    rw [coeff_one]
    split_ifs <;> simp
  refine ⟨∅, Empty.elim, by simp, by simp, by simp, fun y => y.elim, by simp, by simp, by simp,
    by simp, fun y => y.elim, by simp, fun _ => ⟨by simp, matrix_linear_le_lem_796⟩, fun _ => ⟨by simp, matrix_linear_le_lem_796⟩,
    fun _ i => by simp⟩

theorem witt_subspace_eq_lem_2732 (g : ℕ) : polynomialRingsDef_678.IsWeightedHomogPrimeTotDegExistsPred2 g 0 0 fun _ => 0 := by
  intro d p _ _ x _
  have h := witt_subspace_eq_of_prime_coeff_lem x g 0 (by simp)
  exact ⟨_, fun f => ⟨by simpa using h.homogeneous f, by simp, h.discr_log_abs_le_lem_54 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem witt_subspace_not_lem_14 (g : ℕ) (p₀ : ℕ → ℕ) :
    ¬ polynomialRingsDef_678.IsWeightedHomogPrimeTotDegExistsPred2 g 0 1 p₀ := by
  intro h
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (p₀ 1 + 1)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨P, hP, coeff_ne_zero_of_val_lem, -⟩ := h 1 p hp (fun _ _ => 0)
    fun _ => ⟨fun G hG => by rw [Ideal.mem_bot.1 hG, map_zero], (), by simp⟩
  obtain ⟨f, hf⟩ := coeff_ne_zero_of_val_lem 0
  refine hf ?_
  have h0 : (P f).coeff 0 = 0 := by
    by_contra hc
    simpa using (hP f).1 hc
  have hz : (fun v : ConvexMeasureNs106 polynomialRingsDef_678.depth =>
      (0 : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)).coeff v.1.2) = fun _ => 0 := by
    funext v
    simp
  rw [ev, hz, aeval_zero', constantCoeff_eq, h0, map_zero]

end Arithmetic2.AbelianHeights.ExplicitInequalities

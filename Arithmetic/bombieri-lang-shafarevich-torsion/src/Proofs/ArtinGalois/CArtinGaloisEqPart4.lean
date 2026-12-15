import Proofs.PolynomialRings.CPolynomialRingsEq
set_option autoImplicit false

namespace ProjectiveVarieties.C
open Filter SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E

theorem artin_galois_eq_lem_7964 : PolynomialRingsStruct340 → ValAbsSumStruct → ValAbsStruct12 := by
  intro o ce ι K _ _ _ p m y τ π top polynomial_rings_eq_lem_3548 h_eq_hyp_8246 h
  obtain ⟨q, c, z, Ξ, t, h1, h2, h3⟩ := ce ι K p m y τ π polynomial_rings_eq_lem_3548 h
  obtain ⟨δ, e2⟩ := (o.val_fld_4424 ℚ K).2.1 p τ polynomial_rings_eq_lem_3548
  have core_arithmetic_iff_lem_206 : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have core_arithmetic_le_lem_4728 : ∀ (O : ValuationSubring K), ∀ x ∈ O, 1 ≤ O.valuation (artinGaloisDef_752 x) := fun O x a => by
    unfold artinGaloisDef_752
    split_ifs with n
    · exact (map_one _).ge
    exact core_arithmetic_iff_lem_206 O _ (inv_ne_zero n) ((inv_inv x).symm ▸ a)
  have mkPlacedTensor : ∀ (O : ValuationSubring K) h, (∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ i * convexMeasureDef_624 π (t h ∘ I) ∈ O) → (∀ u, Ξ h u ∈ O) → ∀ u, 1 ≤ O.valuation (abelianHeightsDef_4 τ π (Ξ h) (t h) u) := by
    rintro O h a b (⟨_ | i, I⟩ | u)
    exacts [core_arithmetic_le_lem_4728 O _ (a 0 I), core_arithmetic_le_lem_4728 O _ (a i.succ I), core_arithmetic_le_lem_4728 O _ (b u)]
  have IsNormLePred22 : ∀ᶠ k in atTop, CoreArithmeticNs150 k y τ π z Ξ t := (o.val_fld_4022 Unit _ K c _ _ _ fun O v _ => (h3 O v).imp fun h r k _ => mkPlacedTensor O h r.1 (fun u => (r.2 u).1) k).and
    (o.val_fld_4022 ι _ K c y _ _ fun O v w => (h3 O v).imp fun h r k => by
      rcases k with k | u
      · exact fun _ => mkPlacedTensor O h r.1 (fun u => (r.2 u).1) k
      intro a
      show 1 ≤ O.valuation (artinGaloisDef_702 _ _)
      unfold artinGaloisDef_702
      split_ifs with n
      · exact (map_one _).ge
      have e := ((r.2 _).2 w).resolve_right (core_arithmetic_iff_lem_206 O _ (fun e => n (by simp [e])) a).not_gt
      rcases u with u | u
      · exact e.ge
      · exact ((map_inv₀ _ _).trans ((congrArg _ e).trans inv_one)).ge)
  have artin_galois_le_lem_2710 := fun t => (o.sized ι K y t).1 (top.ge IntermediateField.mem_top)
  have IsMvpolyPolyCoeffNeZeroPred := fun l => ((o.sized _ K τ (z l)).2 (isAlgebraic_algebraMap (⟨z l, (h1 l).2⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).2 δ e2
  filter_upwards [IsNormLePred22, eventually_ge_atTop q, eventually_ge_atTop c, eventually_ge_atTop m, eventually_all.2 fun I => artin_galois_le_lem_2710 (π I), eventually_all.2 fun a => artin_galois_le_lem_2710 (τ a),
    eventually_all.2 fun l => (artin_galois_le_lem_2710 (z l)).and (IsMvpolyPolyCoeffNeZeroPred l), eventually_all.2 fun h => (eventually_all.2 fun u => artin_galois_le_lem_2710 (Ξ h u)).and
      (eventually_all.2 fun a => eventually_all.2 fun b => artin_galois_le_lem_2710 (t h a b))] with b a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 E
  exact ⟨q, a2, c, a3, m, polynomial_rings_le_lem_1128, z, fun l a => δ a (z l), Ξ, t, π, fun P _ w => (polynomial_rings_eq_lem_3548.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P w,
    h_eq_hyp_8246, polynomial_rings_le_lem_1056, fun a => ⟨polynomial_rings_eq_lem_3548.ne_zero a, polynomial_rings_exists_lem_148 a⟩, fun l => ⟨(h1 l).1, a7 l⟩, fun h => ⟨(core_arithmetic_le_lem_6554 h).1, fun a i => ⟨(core_arithmetic_le_lem_6554 h).2 a i, (h2 h (δ i) a).symm.trans (e2 i a)⟩⟩, a1⟩

end ProjectiveVarieties.C

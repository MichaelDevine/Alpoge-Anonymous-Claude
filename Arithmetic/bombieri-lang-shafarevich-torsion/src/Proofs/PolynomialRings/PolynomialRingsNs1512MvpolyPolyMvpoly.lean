module
public import Proofs.WittSubspace.PolynomialRingsNs1512MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1512
open MvPolynomial Arithmetic2.V.EffectiveForm


private def mvpolyPolyMvpolyDef_178 {R σ τ : Type} [CommRing R] (f : MvPolynomial σ R) (p : σ → Polynomial (MvPolynomial τ R))
    (Δ : MvPolynomial τ R) (d : ℕ) : Polynomial (MvPolynomial τ R) :=
  ∑ a ∈ f.support, Polynomial.C (C (f.coeff a)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_860 {R S σ τ : Type} [CommRing R] [CommRing S] (f : MvPolynomial σ R)
    (p : σ → Polynomial (MvPolynomial τ R)) (Δ : MvPolynomial τ R) {d : ℕ} (hd : f.totalDegree ≤ d)
    (ψ : MvPolynomial τ R →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (mvpolyPolyMvpolyDef_178 f p Δ d).eval₂ ψ y = D ^ d * eval₂ (ψ.comp C) (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [mvpolyPolyMvpolyDef_178, Polynomial.eval₂_finset_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, RingHom.coe_comp, Function.comp_apply]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-(ψ (C (f.coeff a)) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

public theorem mvpoly_poly_eq_lem_2014 : IsMvpolyPolyPrimeLtPred8 := by
  intro h_step_hyp_10226 ι α β γ K _ _ _ _ s ρ n w θ u v π p _ hp G hG
  classical
  let cast : MvPolynomial (Fin (n + 2)) ℤ →+* MvPolynomial (Fin (n + 2)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) :=
    MvPolynomial.map (Int.castRingHom _)
  let CoreArithmeticStruct312 := π.F.map cast
  let h_eq_hyp_4576 := cast π.Δ
  let h_poly_hyp_68 : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) := fun o => (π.num o).map cast
  let q := mvpolyPolyMvpolyDef_178 G h_poly_hyp_68 h_eq_hyp_4576 G.totalDegree
  have h_ne_zero_hyp_1428 : h_eq_hyp_4576 ≠ 0 := by
    intro h0
    have hc : ((π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree) : ℤ) : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) = 0 := by
      have := congrArg (fun P : MvPolynomial (Fin (n + 2)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) =>
        P.coeff (Finsupp.single 0 π.Δ.totalDegree)) h0
      simp only [h_eq_hyp_4576, cast, coeff_map, eq_intCast] at this
      exact this
    have hm := π.ne_zero.2.2.1
    have hmem : Finsupp.single 0 π.Δ.totalDegree ∈ π.Δ.support := mem_support_iff.mpr hm
    have hle : (π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree)).natAbs ≤ 2 ^ s :=
      (Finset.single_le_sum (f := fun a => (π.Δ.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hmem).trans
        π.size.2.2.1.2
    rw [CharP.intCast_eq_zero_iff (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p] at hc
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Int.natCast_dvd.mp hc)
    omega
  have h_step_hyp_24142 : CoreArithmeticStruct312.Monic := π.monic.1.map cast
  have hsep : Polynomial.C h_eq_hyp_4576 ∈ Ideal.span {CoreArithmeticStruct312, CoreArithmeticStruct312.derivative} := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom cast) π.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simpa [CoreArithmeticStruct312, h_eq_hyp_4576, Polynomial.derivative_map] using this
  have hint : ∀ (S : Type) [Field S] (i : MvPolynomial (Fin (n + 2)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) →+* S)
      (O : ValuationSubring S) (f : MvPolynomial (Fin (n + 2)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (y : S),
      Function.Injective i → Prime f → f ∣ h_eq_hyp_4576 → (∀ a, i a ∈ O ∧ (O.valuation (i a) < 1 ↔ f ∣ a)) →
        CoreArithmeticStruct312.eval₂ i y = 0 → q.eval₂ i y / i h_eq_hyp_4576 ^ G.totalDegree ∈ O := by
    intro S _ i O f y hi hf h_step_hyp_49156 hO h_lt_hyp_644
    letI : Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S := (i.comp C).toAlgebra
    let t : Fin (n + 2) → S := fun j => i (X j)
    have hk : (aeval t : MvPolynomial (Fin (n + 2)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) →ₐ[PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p] S).toRingHom = i := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [aeval_C, RingHom.algebraMap_toAlgebra]
      · intro j; simp [t]
    have IsConvexMeasureExistsPred82 : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = i.comp cast := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [cast]
      · intro j; simp [t, cast]
    have h_step_hyp_18922 : aeval t π.Δ = i h_eq_hyp_4576 := congrArg (fun φ : _ →+* S => φ π.Δ) IsConvexMeasureExistsPred82
    have h_step_hyp_60468 : IsMvpolyPolyPropPred82 π O t y f := by
      refine ⟨?_, hf, h_step_hyp_49156, fun a => ?_, ?_⟩
      · intro a b hab
        apply hi
        simpa [← hk] using hab
      · have : aeval t a = i a := congrArg (fun φ : _ →+* S => φ a) hk
        rw [this]; exact hO a
      · rw [IsConvexMeasureExistsPred82, ← Polynomial.eval₂_map]; exact h_lt_hyp_644
    have hmem := hG S O t y f h_step_hyp_60468
    have hD : i h_eq_hyp_4576 ≠ 0 := fun h0 => h_ne_zero_hyp_1428 (hi (by rw [h0, map_zero]))
    have hq := polynomial_rings_eq_of_mvpoly_poly_lem_860 G h_poly_hyp_68 h_eq_hyp_4576 le_rfl i y (Units.mk0 _ hD) rfl
    have zmodDef_48 : aeval (IsCardAbsSumLePred2 π t y) G =
        eval₂ (i.comp C) (fun o => ((Units.mk0 _ hD)⁻¹ : Sˣ).1 * (h_poly_hyp_68 o).eval₂ i y) G := by
      rw [aeval_def]
      congr 1
      funext o
      simp only [IsCardAbsSumLePred2, Units.val_inv_eq_inv_val, Units.val_mk0, h_poly_hyp_68, Polynomial.eval₂_map, ← IsConvexMeasureExistsPred82, h_step_hyp_18922]
    rw [hq, ← zmodDef_48, Units.val_mk0, mul_div_cancel_left₀ _ (pow_ne_zero _ hD)]
    exact hmem
  obtain ⟨P0, hP0⟩ := h_step_hyp_10226 (MvPolynomial (Fin (n + 2)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) CoreArithmeticStruct312 q h_eq_hyp_4576 G.totalDegree h_step_hyp_24142 h_ne_zero_hyp_1428 hsep
    (fun S _ i O f y hi hf h_step_hyp_49156 hO h_lt_hyp_644 => hint S i O f y hi hf h_step_hyp_49156 hO h_lt_hyp_644)
  refine ⟨P0.eval₂ (rename (R := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none), ?_⟩
  intro S _ _ t y D hD h_lt_hyp_644
  let ψ := (aeval t : MvPolynomial (Fin (n + 2)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) →ₐ[PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p] S).toRingHom
  have IsConvexMeasureExistsPred82 : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = ψ.comp cast := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [cast, ψ]
    · intro j; simp [cast, ψ]
  have h_step_hyp_59930 : ψ h_eq_hyp_4576 = D := by
    rw [show ψ h_eq_hyp_4576 = (ψ.comp cast) π.Δ from rfl, ← IsConvexMeasureExistsPred82]; exact hD
  have hP : aeval (fun o : Option (Fin (n + 2)) => o.elim y t)
      (P0.eval₂ (rename (R := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none)) = P0.eval₂ ψ y := by
    have := Polynomial.hom_eval₂ P0 (rename (R := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom
      (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom (X none)
    have hc : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom.comp (rename (R := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom = ψ :=
      MvPolynomial.ringHom_ext (fun c => by simp [ψ]) (fun j => by simp [ψ])
    have hx : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom
        (X none : MvPolynomial (Option (Fin (n + 2))) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) = y := by simp
    rw [hc, hx] at this
    exact this
  have h_step_hyp_40326 : CoreArithmeticStruct312.eval₂ ψ y = 0 := by rw [Polynomial.eval₂_map, ← IsConvexMeasureExistsPred82]; exact h_lt_hyp_644
  have key : ψ h_eq_hyp_4576 ^ G.totalDegree * P0.eval₂ ψ y = CoreArithmeticStruct312.derivative.eval₂ ψ y * q.eval₂ ψ y := by
    have h1 := congrArg (fun P => P.eval₂ ψ y) (Polynomial.modByMonic_add_div (CoreArithmeticStruct312.derivative * q) CoreArithmeticStruct312)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP0, h_step_hyp_40326, zero_mul, add_zero, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, map_pow] at h1
    exact h1
  have hq := polynomial_rings_eq_of_mvpoly_poly_lem_860 G h_poly_hyp_68 h_eq_hyp_4576 le_rfl ψ y D h_step_hyp_59930
  have diff_deriv_eq_lem_12 : CoreArithmeticStruct312.derivative.eval₂ ψ y = π.F.derivative.eval₂ (aeval t).toRingHom y := by
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, ← IsConvexMeasureExistsPred82]
  have hG' : eval₂ (ψ.comp C) (fun o => (D⁻¹ : Sˣ).1 * (h_poly_hyp_68 o).eval₂ ψ y) G =
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G := by
    rw [aeval_def]
    congr 1
    · exact RingHom.ext fun c => aeval_C _ _
    · funext o; simp only [h_poly_hyp_68, Polynomial.eval₂_map, ← IsConvexMeasureExistsPred82]
  rw [hP]
  rw [h_step_hyp_59930, hq, diff_deriv_eq_lem_12, hG'] at key
  apply (D.isUnit.pow G.totalDegree).mul_left_cancel
  rw [key]; ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1512

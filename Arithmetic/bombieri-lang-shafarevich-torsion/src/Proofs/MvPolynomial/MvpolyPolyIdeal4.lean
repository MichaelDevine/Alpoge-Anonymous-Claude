module
public import Proofs.MvPolynomial.MvpolyPolyRingHom15

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4388
open MvPolynomial aux_sym_5167.V.aux_sym_7037


private def mvpolyPolyCoeffDef_10 {R σ τ : Type} [CommRing R] (f : MvPolynomial σ R) (p : σ → Polynomial (MvPolynomial τ R))
    (Δ : MvPolynomial τ R) (d : ℕ) : Polynomial (MvPolynomial τ R) :=
  ∑ a ∈ f.support, Polynomial.C (C (f.coeff a)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

private theorem eval_eq_of_mvpoly_poly_lem_7 {R S σ τ : Type} [CommRing R] [CommRing S] (f : MvPolynomial σ R)
    (p : σ → Polynomial (MvPolynomial τ R)) (Δ : MvPolynomial τ R) {d : ℕ} (hd : f.totalDegree ≤ d)
    (ψ : MvPolynomial τ R →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (mvpolyPolyCoeffDef_10 f p Δ d).eval₂ ψ y = D ^ d * eval₂ (ψ.comp C) (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [mvpolyPolyCoeffDef_10, Polynomial.eval₂_finset_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, RingHom.coe_comp, Function.comp_apply]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-(ψ (C (f.coeff a)) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

public theorem aux_lem_25616 : mvpolyPrimeOptionDef_5 := by
  intro h_step_9001 ι α β γ K _ _ _ _ s ρ n w θ u v π p _ hp G hG
  classical
  let cast : MvPolynomial (Fin (n + 2)) ℤ →+* MvPolynomial (Fin (n + 2)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) :=
    MvPolynomial.map (Int.castRingHom _)
  let aux_sym_6675 := π.F.map cast
  let h_step_26507 := cast π.Δ
  let h_step_34868 : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) := fun o => (π.num o).map cast
  let q := mvpolyPolyCoeffDef_10 G h_step_34868 h_step_26507 G.totalDegree
  have h_step_39671 : h_step_26507 ≠ 0 := by
    intro h0
    have hc : ((π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree) : ℤ) : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) = 0 := by
      have := congrArg (fun P : MvPolynomial (Fin (n + 2)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) =>
        P.coeff (Finsupp.single 0 π.Δ.totalDegree)) h0
      simp only [h_step_26507, cast, coeff_map, eq_intCast] at this
      exact this
    have hm := π.ne_zero.2.2.1
    have hmem : Finsupp.single 0 π.Δ.totalDegree ∈ π.Δ.support := mem_support_iff.mpr hm
    have hle : (π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree)).natAbs ≤ 2 ^ s :=
      (Finset.single_le_sum (f := fun a => (π.Δ.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hmem).trans
        π.size.2.2.1.2
    rw [CharP.intCast_eq_zero_iff (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) p] at hc
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Int.natCast_dvd.mp hc)
    omega
  have h_step_21389 : aux_sym_6675.Monic := π.monic.1.map cast
  have hsep : Polynomial.C h_step_26507 ∈ Ideal.span {aux_sym_6675, aux_sym_6675.derivative} := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom cast) π.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simpa [aux_sym_6675, h_step_26507, Polynomial.derivative_map] using this
  have hint : ∀ (S : Type) [Field S] (i : MvPolynomial (Fin (n + 2)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) →+* S)
      (O : ValuationSubring S) (f : MvPolynomial (Fin (n + 2)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (y : S),
      Function.Injective i → Prime f → f ∣ h_step_26507 → (∀ a, i a ∈ O ∧ (O.valuation (i a) < 1 ↔ f ∣ a)) →
        aux_sym_6675.eval₂ i y = 0 → q.eval₂ i y / i h_step_26507 ^ G.totalDegree ∈ O := by
    intro S _ i O f y hi hf h_step_43487 hO h_step_16711
    letI : Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S := (i.comp C).toAlgebra
    let t : Fin (n + 2) → S := fun j => i (X j)
    have hk : (aeval t : MvPolynomial (Fin (n + 2)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) →ₐ[aux_sym_4249.aux_sym_1256.aux_sym_7932 p] S).toRingHom = i := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [aeval_C, RingHom.algebraMap_toAlgebra]
      · intro j; simp [t]
    have aux_sym_5944 : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = i.comp cast := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [cast]
      · intro j; simp [t, cast]
    have h_step_16715 : aeval t π.Δ = i h_step_26507 := congrArg (fun φ : _ →+* S => φ π.Δ) aux_sym_5944
    have h_step_53513 : auxDef_4411 π O t y f := by
      refine ⟨?_, hf, h_step_43487, fun a => ?_, ?_⟩
      · intro a b hab
        apply hi
        simpa [← hk] using hab
      · have : aeval t a = i a := congrArg (fun φ : _ →+* S => φ a) hk
        rw [this]; exact hO a
      · rw [aux_sym_5944, ← Polynomial.eval₂_map]; exact h_step_16711
    have hmem := hG S O t y f h_step_53513
    have hD : i h_step_26507 ≠ 0 := fun h0 => h_step_39671 (hi (by rw [h0, map_zero]))
    have hq := eval_eq_of_mvpoly_poly_lem_7 G h_step_34868 h_step_26507 le_rfl i y (Units.mk0 _ hD) rfl
    have aux_sym_1515 : aeval (aux_sym_2772 π t y) G =
        eval₂ (i.comp C) (fun o => ((Units.mk0 _ hD)⁻¹ : Sˣ).1 * (h_step_34868 o).eval₂ i y) G := by
      rw [aeval_def]
      congr 1
      funext o
      simp only [aux_sym_2772, Units.val_inv_eq_inv_val, Units.val_mk0, h_step_34868, Polynomial.eval₂_map, ← aux_sym_5944, h_step_16715]
    rw [hq, ← aux_sym_1515, Units.val_mk0, mul_div_cancel_left₀ _ (pow_ne_zero _ hD)]
    exact hmem
  obtain ⟨P0, hP0⟩ := h_step_9001 (MvPolynomial (Fin (n + 2)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) aux_sym_6675 q h_step_26507 G.totalDegree h_step_21389 h_step_39671 hsep
    (fun S _ i O f y hi hf h_step_43487 hO h_step_16711 => hint S i O f y hi hf h_step_43487 hO h_step_16711)
  refine ⟨P0.eval₂ (rename (R := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none), ?_⟩
  intro S _ _ t y D hD h_step_16711
  let ψ := (aeval t : MvPolynomial (Fin (n + 2)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) →ₐ[aux_sym_4249.aux_sym_1256.aux_sym_7932 p] S).toRingHom
  have aux_sym_5944 : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = ψ.comp cast := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [cast, ψ]
    · intro j; simp [cast, ψ]
  have h_step_53045 : ψ h_step_26507 = D := by
    rw [show ψ h_step_26507 = (ψ.comp cast) π.Δ from rfl, ← aux_sym_5944]; exact hD
  have hP : aeval (fun o : Option (Fin (n + 2)) => o.elim y t)
      (P0.eval₂ (rename (R := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none)) = P0.eval₂ ψ y := by
    have := Polynomial.hom_eval₂ P0 (rename (R := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom
      (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom (X none)
    have hc : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom.comp (rename (R := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom = ψ :=
      MvPolynomial.ringHom_ext (fun c => by simp [ψ]) (fun j => by simp [ψ])
    have hx : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom
        (X none : MvPolynomial (Option (Fin (n + 2))) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) = y := by simp
    rw [hc, hx] at this
    exact this
  have h_step_35595 : aux_sym_6675.eval₂ ψ y = 0 := by rw [Polynomial.eval₂_map, ← aux_sym_5944]; exact h_step_16711
  have key : ψ h_step_26507 ^ G.totalDegree * P0.eval₂ ψ y = aux_sym_6675.derivative.eval₂ ψ y * q.eval₂ ψ y := by
    have h1 := congrArg (fun P => P.eval₂ ψ y) (Polynomial.modByMonic_add_div (aux_sym_6675.derivative * q) aux_sym_6675)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP0, h_step_35595, zero_mul, add_zero, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, map_pow] at h1
    exact h1
  have hq := eval_eq_of_mvpoly_poly_lem_7 G h_step_34868 h_step_26507 le_rfl ψ y D h_step_53045
  have aux_sym_2511 : aux_sym_6675.derivative.eval₂ ψ y = π.F.derivative.eval₂ (aeval t).toRingHom y := by
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, ← aux_sym_5944]
  have hG' : eval₂ (ψ.comp C) (fun o => (D⁻¹ : Sˣ).1 * (h_step_34868 o).eval₂ ψ y) G =
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G := by
    rw [aeval_def]
    congr 1
    · exact RingHom.ext fun c => aeval_C _ _
    · funext o; simp only [h_step_34868, Polynomial.eval₂_map, ← aux_sym_5944]
  rw [hP]
  rw [h_step_53045, hq, aux_sym_2511, hG'] at key
  apply (D.isUnit.pow G.totalDegree).mul_left_cancel
  rw [key]; ring

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4388

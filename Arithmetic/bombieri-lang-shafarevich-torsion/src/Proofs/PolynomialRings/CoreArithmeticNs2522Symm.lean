import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixSurj

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 MvPolynomial PolynomialRingsNs254

variable {K : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : PolynomialRingsNs254 g q m C (ConvexMeasureConeNs2 (e '' K))} {Y' : PolynomialRingsNs254 g q m' C' (ConvexMeasureConeNs2 (e '' K))} {c : ArtinGaloisNs2698 g k m}
  {c' : ArtinGaloisNs2698 g k m'}

theorem ArtinGaloisNs2698.PolynomialRingsNs114.symm {S} (h : c.PolynomialRingsNs114 c' K q d S) : c'.PolynomialRingsNs114 c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, schemes_curves_eq_lem_248, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := schemes_curves_eq_lem_248 s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem polynomial_rings_eq_lem_7100 (l : PolynomialRingsStruct432 g k) :
    polynomialRingsDef_378 l = ((16 * artinGaloisDef_112 g k : ℕ) : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem (PolynomialRingsNs1402.up l) := by
  rw [polynomialRingsDef_378, core_arithmetic_eq_lem_118, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem polynomial_rings_exists_lem_78 {l : PolynomialRingsStruct432 g k} (h : PolynomialRingsNs1402.up l = 0) : polynomialRingsDef_378 l = 0 := by
  rw [polynomial_rings_eq_lem_7100, h, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_854, smul_zero]

private theorem polynomial_rings_eq_lem_5298 (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : PolynomialRingsStruct432 g k}
    (h : ∃ t, PolynomialRingsNs1402.up l' = 2 • (PolynomialRingsNs1402.up l + (8 * k * artinGaloisDef_112 g k) • t)) :
    Y.cover.map (polynomialRingsDef_378 l') = 2 • Y.cover.map (polynomialRingsDef_378 l) := by
  obtain ⟨t, h⟩ := h
  rw [polynomial_rings_eq_lem_1268 k₀ hq (x := 2 • PolynomialRingsNs1402.up l) (t := t) (by rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    polynomial_rings_eq_lem_7100, smul_comm 2, show polynomial_rings_ne_zero_of_matrix_abs_lem (2 • PolynomialRingsNs1402.up l) = 2 • polynomial_rings_ne_zero_of_matrix_abs_lem (PolynomialRingsNs1402.up l) from map_nsmul (IsMatrixLinearNeZeroPred10 g) 2 _]

private theorem polynomial_rings_eq_lem_4710 (t : Y.PolynomialRingsNs412 e c) {σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)} {s : RingAut AlgebraicNumbers}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : PolynomialRingsStruct432 g k} (h : c.CoreArithmeticNs3616 s l l') :
    Y.action σ (Y.cover.map (polynomialRingsDef_378 l)) = Y.cover.map (polynomialRingsDef_378 l') :=
  polynomial_rings_eq_lem_858.2 ((polynomial_rings_iff_lem_424 (polynomial_rings_ne_zero_lem_448 _)).2 fun i j => by
    simp only [t.mvpolyPolyDef_1202, hs, ← map_mul, h i j])

private theorem polynomial_rings_prop_lem_2040 {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : PolynomialRingsStruct432 g k, (∃ t, PolynomialRingsNs1402.up l = q • t) → Y.cover.map (polynomialRingsDef_378 l) ∈ S) : Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : artinGaloisDef_112 g k ≠ 0 := by
    unfold artinGaloisDef_112 wittSubspaceDef_174
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : artinGaloisDef_112 g k = q * (16 * q * R.factorial * (u * wittSubspaceDef_174 g (16 * k))) := by
    rw [artinGaloisDef_112]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (AbelianHeightsNs520.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.matrix_linear_eq_of_submodule_lem_32.isTheta i).matrix_linear_iff_lem_10) hQ).core_arithmetic_exists_lem_790 Y.cover.absDef_314 (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := PolynomialRingsNs1402.zmodZmodDef (m := 16 * k * artinGaloisDef_112 g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : PolynomialRingsNs1402.up b = q • l + (16 * k * artinGaloisDef_112 g k) • (-l') := by
    rw [zero_add b, show PolynomialRingsNs1402.up (0 : PolynomialRingsStruct432 g k) = 0 by ext <;> simp [PolynomialRingsNs1402.up], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (polynomial_rings_eq_lem_1268 (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v core_arithmetic_eq_lem_15176 => ⟨l + (16 * v * artinGaloisDef_112 g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [core_arithmetic_eq_lem_15176]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [mvpolyPolyDef_1202, show polynomial_rings_ne_zero_of_matrix_abs_lem (q • l) = q • polynomial_rings_ne_zero_of_matrix_abs_lem l from map_nsmul (IsMatrixLinearNeZeroPred10 g) q l, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, core_arithmetic_eq_lem_118, hM]
  congr 2
  push_cast
  field_simp

theorem ArtinGaloisNs2698.PolynomialRingsNs114.polynomial_rings_eq_lem_3546 {S} (h : c.PolynomialRingsNs114 c' K q d S) (v : c.CoreArithmeticModelNs K n)
    (dvd : q * q * (polynomialRingsDef_400 g q d).factorial ∣ k) (t : Y.PolynomialRingsNs412 e c) (t' : Y'.PolynomialRingsNs412 e c') :
    Y.MatrixLinearNs506 Y' d ((fun p => (Y.cover.map (polynomialRingsDef_378 p.1), Y'.cover.map (polynomialRingsDef_378 p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, schemes_curves_eq_lem_248, ⟨measurableDef_6, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [polynomial_rings_exists_lem_78, z₁, z₂]⟩, ?_, fun σ => ?_, polynomial_rings_prop_lem_2040 v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (polynomial_rings_eq_lem_5298 v.ne_zero hq u) (polynomial_rings_eq_lem_5298 v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := SchemesCurvesNs286.T.artin_galois_eq_lem_5200 e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := schemes_curves_eq_lem_248 ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (polynomial_rings_eq_lem_4710 t hs u).symm (polynomial_rings_eq_lem_4710 t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := measurableDef_6 l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => mvpoly_poly_sum_eq_lem_46 fun μ => e (G i μ)
  have table (l i) : eval (Y.mvpolyPolyDef_1202 (polynomialRingsDef_378 l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.mvpolyPolyDef_1202, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← polynomial_rings_exists_lem_78 z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := polynomial_rings_eq_lem_648.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := polynomial_rings_eq_lem_648.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (polynomial_rings_iff_lem_424 (x := fun i => eval (Y.mvpolyPolyDef_1202 (polynomialRingsDef_378 p.1)) (Q i))
    (Y'.polynomial_rings_ne_zero_lem_448 (polynomialRingsDef_378 p.2))).2 fun i j => by
      simp only [table, t'.mvpolyPolyDef_1202, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.mvpolyPolyDef_1202 a = _ from _root_.funext hκ, mvpoly_poly_eq_lem_336 (hQ i), hu, hκ']
  ring

end CoreArithmeticNs2522

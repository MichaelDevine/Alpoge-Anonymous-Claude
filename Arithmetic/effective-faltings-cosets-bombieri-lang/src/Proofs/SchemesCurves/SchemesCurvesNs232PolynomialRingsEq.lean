import Proofs.SchemesCurves.SchemesCurvesNs232MvpolyPoly1234

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

noncomputable section

namespace SchemesCurvesNs192

variable {K : Ground} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : SchemesCurvesNs232 K}
  {T : PolynomialRingsNs1094 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.ArtinGaloisNs1088 R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {L : Type} [CommRing L] [Algebra K L] {p : MvPolynomial (Fin (r + 1)) K}
    {n : ℕ} (h : p.IsHomogeneous n) (a : L) (x : Fin (r + 1) → L) : aeval (a • x) p = a ^ n * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

private def supp_coeff_deg_le_lem (o : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) : MvPolynomial (Fin (r + 1)) K :=
  ∑ k ∈ Finset.range (q.totalDegree + 1), X o ^ (q.totalDegree - k) * homogeneousComponent k q

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1004 (o : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) :
    (supp_coeff_deg_le_lem o q).IsHomogeneous q.totalDegree :=
  IsHomogeneous.sum _ _ _ fun k hk => by
    convert (isHomogeneous_X_pow (R := K) o (q.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k q) using 1
    exact (Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm

private theorem tot_deg_eq_of_mvpoly_poly_lem_36 (o : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) {L : Type} [Field L]
    [Algebra K L] (y : Fin (r + 1) → L) (hy : y o ≠ 0) :
    aeval y (supp_coeff_deg_le_lem o q) = y o ^ q.totalDegree * aeval ((y o)⁻¹ • y) q := by
  set x := (y o)⁻¹ • y
  have hy' : y = y o • x := by rw [smul_smul, mul_inv_cancel₀ hy, one_smul]
  have e : ∀ k, aeval y (homogeneousComponent k q) = y o ^ k * aeval x (homogeneousComponent k q) := fun k => by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous k q), ← hy']
  calc aeval y (supp_coeff_deg_le_lem o q)
      = ∑ k ∈ Finset.range (q.totalDegree + 1), y o ^ q.totalDegree * aeval x (homogeneousComponent k q) := by
        rw [supp_coeff_deg_le_lem, map_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [map_mul, map_pow, aeval_X, e, ← _root_.mul_assoc, ← pow_add,
          Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ = y o ^ q.totalDegree * aeval x q := by
        rw [← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]

private theorem mvpoly_poly_iff_of_closed_lem (hψ : PolynomialRingsNs1922 T ψ) (X : Set G.X.left) (hX : IsClosed X) {o : Fin (r + 1)}
    (ho : T.IsChart o) : ∃ Q : Finset (MvPolynomial (Fin (r + 1)) K), ∀ (P : T.ArtinGaloisNs1088 Algebraic2) x, T.ArtinGaloisNs1958 P o x →
      (Set.range (ψ Algebraic2 P).toMul.left ⊆ X ↔ ∀ q ∈ Q, aeval x q = 0) := by
  classical
  let Z : Set (PrimeSpectrum (mvpolyPolyDef_1234 ρ o)) := matrixLinearDef_1256 ψ ho ⁻¹' X
  have IsConvexMeasureExistsPred82 : IsClosed Z := hX.preimage (matrixLinearDef_1256 ψ ho).continuous
  let J' : Ideal (MvPolynomial (Fin (r + 1)) K) := (PrimeSpectrum.vanishingIdeal Z).comap (Ideal.Quotient.mk _)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J'
  refine ⟨s, fun P x h => ?_⟩
  set φ := idealDef_230 x (T.matrix_linear_iff_lem_538 h).1 (T.matrix_linear_iff_lem_538 h).2
  have hP := schemes_curves_eq_lem_1166 ho hψ h
  obtain ⟨x₀⟩ : Nonempty (Spec (.of Algebraic2)) := inferInstanceAs (Nonempty (PrimeSpectrum Algebraic2))
  have hsub : Subsingleton (Spec (.of Algebraic2)) := inferInstanceAs (Subsingleton (PrimeSpectrum Algebraic2))
  have hrange : Set.range (ψ Algebraic2 P).toMul.left ⊆ X ↔ (ψ Algebraic2 P).toMul.left x₀ ∈ X :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨z, hz⟩ => hz ▸ Subsingleton.elim x₀ z ▸ H⟩
  have hx0 : x₀.asIdeal = ⊥ := (Ideal.eq_bot_or_top x₀.asIdeal).resolve_right x₀.2.ne_top
  have e1 : Z = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z : Set _) := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, IsConvexMeasureExistsPred82.closure_eq]
  have hx : (ψ Algebraic2 P).toMul.left x₀ =
      matrixLinearDef_1256 ψ ho (PrimeSpectrum.comap (φ : mvpolyPolyDef_1234 ρ o →+* Algebraic2) x₀) := by
    rw [hP]; rfl
  have key : ∀ b : mvpolyPolyDef_1234 ρ o,
      b ∈ (PrimeSpectrum.comap (φ : mvpolyPolyDef_1234 ρ o →+* Algebraic2) x₀).asIdeal ↔ φ b = 0 := fun b => by
    change b ∈ Ideal.comap (φ : mvpolyPolyDef_1234 ρ o →+* Algebraic2) x₀.asIdeal ↔ _
    rw [Ideal.mem_comap, hx0, Ideal.mem_bot]; rfl
  have hφ : ∀ q, φ (Ideal.Quotient.mk _ q) = aeval x q := fun q => Ideal.Quotient.lift_mk _ _ _
  rw [hrange, hx]
  change PrimeSpectrum.comap (φ : mvpolyPolyDef_1234 ρ o →+* Algebraic2) x₀ ∈ Z ↔ _
  rw [e1, PrimeSpectrum.mem_zeroLocus]
  constructor
  · intro H q hq
    have hq' : q ∈ J' := hs ▸ Submodule.subset_span hq
    rw [← hφ, ← key]
    exact H hq'
  · intro H b hb
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [SetLike.mem_coe, key, hφ]
    have hq : q ∈ J' := hb
    have hle := (Submodule.span_le (p := RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) K →ₐ[K] Algebraic2))).2
      fun q hq => RingHom.mem_ker.2 (H q hq)
    rw [← hs] at hq
    exact RingHom.mem_ker.1 (hle hq)

theorem mvpoly_poly_iff_of_closed_lem_2 (hψ : PolynomialRingsNs1922 T ψ) (X : Set G.X.left) (hX : IsClosed X) :
    ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous2 σ ∧
      ∀ P y, T.ConvexMeasureNs74 P y → (Set.range (ψ Algebraic2 P).toMul.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0) := by
  classical
  have h_ne_zero_hyp_604 : ∀ o, T.IsChart o → ∃ Q : Finset (MvPolynomial (Fin (r + 1)) K), ∀ (P : T.ArtinGaloisNs1088 Algebraic2) x,
      T.ArtinGaloisNs1958 P o x → (Set.range (ψ Algebraic2 P).toMul.left ⊆ X ↔ ∀ q ∈ Q, aeval x q = 0) :=
    fun o ho => mvpoly_poly_iff_of_closed_lem hψ X hX ho
  choose Q hQ using h_ne_zero_hyp_604
  let Q' : Fin (r + 1) → Finset (MvPolynomial (Fin (r + 1)) K) := fun o => if ho : T.IsChart o then Q o ho else ∅
  let S := (Finset.univ : Finset (Fin (r + 1))).sigma Q'
  let e := S.equivFin
  refine ⟨S.card, fun i => MvPolynomial.X (e.symm i).1.1 * supp_coeff_deg_le_lem (e.symm i).1.1 (e.symm i).1.2,
    fun i => ⟨_, (isHomogeneous_X K _).mul (polynomial_rings_prop_of_mvpoly_poly_lem_1004 _ _)⟩, ?_⟩
  rintro P y ⟨j₀, h₀, prop_fld_236⟩
  have hat : ∀ o, T.IsChart o → y o ≠ 0 → T.ArtinGaloisNs1958 P o ((y o)⁻¹ • y) := fun o ho hyo => by
    have hu : y j₀ * (y o)⁻¹ * ((y j₀)⁻¹ • y) o = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have := T.smul ho prop_fld_236 hu
    rwa [smul_smul, show y j₀ * (y o)⁻¹ * (y j₀)⁻¹ = (y o)⁻¹ by field_simp] at this
  have eval : ∀ o (q : MvPolynomial (Fin (r + 1)) K), y o ≠ 0 → aeval y (MvPolynomial.X o * supp_coeff_deg_le_lem o q) =
      y o * (y o ^ q.totalDegree * aeval ((y o)⁻¹ • y) q) := fun o q hyo => by
    rw [map_mul, aeval_X, tot_deg_eq_of_mvpoly_poly_lem_36 o q y hyo]
  have hc := T.schemes_curves_mem_lem_198 prop_fld_236
  constructor
  · intro H i
    have hq : (e.symm i).1.2 ∈ Q' (e.symm i).1.1 := (Finset.mem_sigma.1 (e.symm i).2).2
    rcases eq_or_ne (y (e.symm i).1.1) 0 with h0 | h0
    · simp [h0]
    · by_cases ho : T.IsChart (e.symm i).1.1
      · simp only [Q', dif_pos ho] at hq
        rw [eval _ _ h0, (hQ _ ho P _ (hat _ ho h0)).1 H _ hq]
        simp
      · simp [Q', dif_neg ho] at hq
  · intro H
    refine (hQ j₀ hc P _ (hat j₀ hc h₀)).2 fun q hq => ?_
    have hmem : (⟨j₀, q⟩ : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) ∈ S :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, by simpa [Q', dif_pos hc] using hq⟩
    have := H (e ⟨_, hmem⟩)
    simp only [Equiv.symm_apply_apply] at this
    rw [eval j₀ q h₀] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h₀)).resolve_left (pow_ne_zero _ h₀)

end SchemesCurvesNs192

end

end AbelianSetting.SchemesCurvesNs232

import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolyMvpoly

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic2.D

private def mvpolyPolyDef_674 {R : Type*} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem mvpoly_poly_eq_lem_944 {R : Type*} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyDef_674 (mvpolyPolyMvpolyDef_302 G) = G := by
  have h : mvpolyPolyDef_674.comp (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X]))
      ![C X, X]) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvpolyPolyDef_674]
    · intro j
      fin_cases j <;> simp [mvpolyPolyDef_674]
  exact RingHom.congr_fun h G

variable {K : Type} [Field K] [NumberField K]

theorem nat_deg_lt_of_mvpoly_poly_lem_4 {G : MvPolynomial (Fin 2) K} {i : K →+* AlgebraicNumbers}
    (hG : HasLargeHeight (MvPolynomial.map i G)) :
    0 < (mvpolyPolyMvpolyDef_302 G).natDegree := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  by_contra h0
  have hc : mvpolyPolyMvpolyDef_302 G = C ((mvpolyPolyMvpolyDef_302 G).coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  set a := (mvpolyPolyMvpolyDef_302 G).coeff 0
  have h_le_hyp_4510 : G = eval₂ MvPolynomial.C (MvPolynomial.X 0) a := by
    rw [← mvpoly_poly_eq_lem_944 G, hc]
    simp [mvpolyPolyDef_674]
  have key : ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) AlgebraicNumbers →ₐ[AlgebraicNumbers] Ω) :
      MvPolynomial (Fin 2) AlgebraicNumbers →+* Ω).comp
      ((MvPolynomial.map i).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) =
      ((aeval x : AlgebraicNumbers[X] →ₐ[AlgebraicNumbers] Ω) : AlgebraicNumbers[X] →+* Ω).comp (mapRingHom i) := by
    apply Polynomial.ringHom_ext <;> simp
  have ha : aeval x (a.map i) = 0 := by
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom, RingHom.coe_coe] at this
    rw [← this, ← h_le_hyp_4510]
    exact hxy
  have mvpoly_poly_coeff_eq_lem_106 : a.map i = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact hx ⟨_, coeff_ne_zero_of_val_lem, ha⟩
  have ha0 : a = 0 := (Polynomial.map_eq_zero_iff i.injective).mp mvpoly_poly_coeff_eq_lem_106
  apply hirr.ne_zero
  rw [h_le_hyp_4510, ha0]
  simp

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_44 {G : MvPolynomial (Fin 2) K} {i : K →+* AlgebraicNumbers}
    (hG : HasLargeHeight (MvPolynomial.map i G))
    (x₀ : K) : (mvpolyPolyMvpolyDef_302 G).map (evalRingHom x₀) ≠ 0 := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  intro h0
  have hdvd : (C (X - C x₀) : K[X][X]) ∣ mvpolyPolyMvpolyDef_302 G := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    have := congrArg (fun p => p.coeff j) h0
    simpa [Polynomial.coeff_map] using this
  have h_prod_dvd_hyp_2 : (MvPolynomial.X 0 - MvPolynomial.C x₀ : MvPolynomial (Fin 2) K) ∣ G := by
    have := map_dvd mvpolyPolyDef_674 hdvd
    rw [mvpoly_poly_eq_lem_944] at this
    simpa [mvpolyPolyDef_674] using this
  obtain ⟨q, hq⟩ := map_dvd (MvPolynomial.map i) h_prod_dvd_hyp_2
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := hu.map (MvPolynomial.eval (fun _ => i x₀))
    simp at this
  · have coeff_ne_zero_of_val_lem : MvPolynomial.aeval ![x, y] q ≠ 0 := (hu.map (MvPolynomial.aeval ![x, y])).ne_zero
    have h2 := congrArg (MvPolynomial.aeval ![x, y]) hq
    rw [hxy, map_mul] at h2
    have hsub : x - algebraMap AlgebraicNumbers Ω (i x₀) = 0 := by
      simpa [coeff_ne_zero_of_val_lem] using h2.symm
    exact hx (by rw [sub_eq_zero.mp hsub]; exact isAlgebraic_algebraMap _)

end ExplicitBounds.ArtinGaloisNs1930

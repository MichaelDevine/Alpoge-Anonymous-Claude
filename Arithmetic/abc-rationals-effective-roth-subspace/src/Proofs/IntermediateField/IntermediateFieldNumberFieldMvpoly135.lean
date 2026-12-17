import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly134

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module aux_sym_5167.D

private def aux_sym_5095 {R : Type*} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem eq_of_mvpoly_lem_104 {R : Type*} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    aux_sym_5095 (aux_sym_7834 G) = G := by
  have h : aux_sym_5095.comp (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X]))
      ![C X, X]) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [aux_sym_5095]
    · intro j
      fin_cases j <;> simp [aux_sym_5095]
  exact RingHom.congr_fun h G

variable {K : Type} [Field K] [NumberField K]

theorem poly_lt_of_mvpoly_ring_hom_lem {G : MvPolynomial (Fin 2) K} {i : K →+* aux_sym_4014}
    (hG : auxDef_9401 (MvPolynomial.map i G)) :
    0 < (aux_sym_7834 G).natDegree := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  by_contra h0
  have hc : aux_sym_7834 G = C ((aux_sym_7834 G).coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  set a := (aux_sym_7834 G).coeff 0
  have h_step_16401 : G = eval₂ MvPolynomial.C (MvPolynomial.X 0) a := by
    rw [← eq_of_mvpoly_lem_104 G, hc]
    simp [aux_sym_5095]
  have key : ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) aux_sym_4014 →ₐ[aux_sym_4014] Ω) :
      MvPolynomial (Fin 2) aux_sym_4014 →+* Ω).comp
      ((MvPolynomial.map i).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) =
      ((aeval x : aux_sym_4014[X] →ₐ[aux_sym_4014] Ω) : aux_sym_4014[X] →+* Ω).comp (mapRingHom i) := by
    apply Polynomial.ringHom_ext <;> simp
  have ha : aeval x (a.map i) = 0 := by
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom, RingHom.coe_coe] at this
    rw [← this, ← h_step_16401]
    exact hxy
  have aux_sym_5060 : a.map i = 0 := by
    by_contra aux_sym_8036
    exact hx ⟨_, aux_sym_8036, ha⟩
  have ha0 : a = 0 := (Polynomial.map_eq_zero_iff i.injective).mp aux_sym_5060
  apply hirr.ne_zero
  rw [h_step_16401, ha0]
  simp

theorem ne_zero_of_mvpoly_ring_hom_lem_6 {G : MvPolynomial (Fin 2) K} {i : K →+* aux_sym_4014}
    (hG : auxDef_9401 (MvPolynomial.map i G))
    (x₀ : K) : (aux_sym_7834 G).map (evalRingHom x₀) ≠ 0 := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  intro h0
  have hdvd : (C (X - C x₀) : K[X][X]) ∣ aux_sym_7834 G := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    have := congrArg (fun p => p.coeff j) h0
    simpa [Polynomial.coeff_map] using this
  have h_step_53786 : (MvPolynomial.X 0 - MvPolynomial.C x₀ : MvPolynomial (Fin 2) K) ∣ G := by
    have := map_dvd aux_sym_5095 hdvd
    rw [eq_of_mvpoly_lem_104] at this
    simpa [aux_sym_5095] using this
  obtain ⟨q, hq⟩ := map_dvd (MvPolynomial.map i) h_step_53786
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := hu.map (MvPolynomial.eval (fun _ => i x₀))
    simp at this
  · have aux_sym_8036 : MvPolynomial.aeval ![x, y] q ≠ 0 := (hu.map (MvPolynomial.aeval ![x, y])).ne_zero
    have h2 := congrArg (MvPolynomial.aeval ![x, y]) hq
    rw [hxy, map_mul] at h2
    have hsub : x - algebraMap aux_sym_4014 Ω (i x₀) = 0 := by
      simpa [aux_sym_8036] using h2.symm
    exact hx (by rw [sub_eq_zero.mp hsub]; exact isAlgebraic_algebraMap _)

end aux_sym_4781.AuxNs4211

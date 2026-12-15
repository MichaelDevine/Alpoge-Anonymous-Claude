import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField MvPolynomial

section Linear
variable {R : Type} [CommRing R] {σ : Type} [DecidableEq σ]

private theorem coeff_eq_of_mvpoly_poly_lem_278 (f g : MvPolynomial σ R) (j : σ) :
    (f * g).coeff (Finsupp.single j 1) =
      f.coeff 0 * g.coeff (Finsupp.single j 1) + f.coeff (Finsupp.single j 1) * g.coeff 0 := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp

private theorem core_arithmetic_exists_of_deg_lem_2 {μ : σ →₀ ℕ} (h : μ.degree = 1) :
    ∃ j, μ = Finsupp.single j 1 := by
  by_cases h0 : μ = 0
  · subst h0
    simp at h
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  refine ⟨j, ?_⟩
  have hle : Finsupp.single j 1 ≤ μ := by
    rw [Finsupp.single_le_iff]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  have e : μ = Finsupp.single j 1 + (μ - Finsupp.single j 1) := (add_tsub_cancel_of_le hle).symm
  have hd := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single, h] at hd
  have h2 : (μ - Finsupp.single j 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h2
  rw [e, h2, add_zero]

end Linear

section Gradient
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private theorem coeff_eq_of_mvpoly_poly_lem_154 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (mvpolyPolyMvpolyDef_258 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private def deriv_sum_eq_lem_42 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F :=
  fun j => (mvpolyPolyMvpolyDef_258 s P).coeff (Finsupp.single j 1)

private theorem mvpoly_poly_eq_zero_lem_132 (s : Fin r → 𝓞 F) : deriv_sum_eq_lem_42 s 0 = 0 := by
  funext j
  simp [deriv_sum_eq_lem_42, mvpolyPolyMvpolyDef_258]

private theorem mvpoly_poly_eq_lem_304 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    deriv_sum_eq_lem_42 s (P + Q) = deriv_sum_eq_lem_42 s P + deriv_sum_eq_lem_42 s Q := by
  funext j
  simp [deriv_sum_eq_lem_42, mvpolyPolyMvpolyDef_258]

private theorem mvpoly_poly_eq_lem_1310 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    deriv_sum_eq_lem_42 s (P - Q) = deriv_sum_eq_lem_42 s P - deriv_sum_eq_lem_42 s Q := by
  funext j
  simp [deriv_sum_eq_lem_42, mvpolyPolyMvpolyDef_258]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1164 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    deriv_sum_eq_lem_42 s (P * Q) = aeval s P • deriv_sum_eq_lem_42 s Q + aeval s Q • deriv_sum_eq_lem_42 s P := by
  funext j
  have hP := coeff_eq_of_mvpoly_poly_lem_154 s P
  have hQ := coeff_eq_of_mvpoly_poly_lem_154 s Q
  simp only [mvpolyPolyMvpolyDef_258] at hP hQ
  simp only [deriv_sum_eq_lem_42, mvpolyPolyMvpolyDef_258, map_mul, coeff_eq_of_mvpoly_poly_lem_278, hP, hQ, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem deriv_abs_eq_lem_10 (s : Fin r → 𝓞 F) (i : Fin r) : deriv_sum_eq_lem_42 s (X i) = Pi.single i 1 := by
  funext j
  simp [deriv_sum_eq_lem_42, mvpolyPolyMvpolyDef_258, coeff_X', coeff_C, Pi.single_apply, Finsupp.single_left_inj, eq_comm]

private def mvpolyPolySubmoduleDef_10 (s : Fin r → 𝓞 F) : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) (deriv_sum_eq_lem_42 s '' (primePrimeDef s : Set (MvPolynomial (Fin r) ℤ)))

private theorem submodule_eq_of_mvpoly_poly_lem_4 (s : Fin r → 𝓞 F) {P Q : MvPolynomial (Fin r) ℤ} (h : aeval s P = aeval s Q) :
    (Submodule.Quotient.mk (deriv_sum_eq_lem_42 s P) : (Fin r → 𝓞 F) ⧸ mvpolyPolySubmoduleDef_10 s) = Submodule.Quotient.mk (deriv_sum_eq_lem_42 s Q) := by
  rw [Submodule.Quotient.eq, ← mvpoly_poly_eq_lem_1310]
  refine Submodule.subset_span ⟨P - Q, ?_, rfl⟩
  change P - Q ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp [h]

private def mvpolyPolyDef_598 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) :
    Derivation ℤ (𝓞 F) ((Fin r → 𝓞 F) ⧸ mvpolyPolySubmoduleDef_10 s) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun a => Submodule.Quotient.mk (deriv_sum_eq_lem_42 s (Function.surjInv hs a))
      map_zero' := by
        rw [submodule_eq_of_mvpoly_poly_lem_4 s ((Function.surjInv_eq hs 0).trans (map_zero (aeval s)).symm), mvpoly_poly_eq_zero_lem_132]
        rfl
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add, ← mvpoly_poly_eq_lem_304]
        refine submodule_eq_of_mvpoly_poly_lem_4 s ?_
        rw [map_add]
        exact (Function.surjInv_eq hs _).trans
          (congrArg₂ (· + ·) (Function.surjInv_eq hs a) (Function.surjInv_eq hs b)).symm })
    fun a b => by
      simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      have ha : aeval s (Function.surjInv hs a) = a := Function.surjInv_eq hs a
      have hb : aeval s (Function.surjInv hs b) = b := Function.surjInv_eq hs b
      rw [submodule_eq_of_mvpoly_poly_lem_4 s (Q := Function.surjInv hs a * Function.surjInv hs b)
        (by rw [map_mul, ha, hb]; exact Function.surjInv_eq hs _), polynomial_rings_eq_of_mvpoly_poly_lem_1164, ha, hb]

private theorem submodule_eq_of_mvpoly_poly_lem_8 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (i : Fin r) :
    mvpolyPolyDef_598 s hs (s i) = Submodule.Quotient.mk (Pi.single i 1) := by
  rw [← deriv_abs_eq_lem_10]
  exact submodule_eq_of_mvpoly_poly_lem_4 s ((Function.surjInv_eq hs (s i)).trans (aeval_X s i).symm)

private theorem schemes_curves_exists_of_mvpoly_poly_lem_10 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) {v : Fin r → 𝓞 F}
    (core_arithmetic_eq_lem_15176 : v ∈ mvpolyPolySubmoduleDef_10 s) : ∃ P ∈ primePrimeDef s, deriv_sum_eq_lem_42 s P = v := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨P, hP, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, mvpoly_poly_eq_zero_lem_132 s⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, Ideal.add_mem _ hP hQ, mvpoly_poly_eq_lem_304 s P Q⟩
  | smul c x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ'⟩ := hs c
    have hQ : aeval s Q = c := hQ'
    refine ⟨Q * P, Ideal.mul_mem_left _ _ hP, ?_⟩
    have hP0 : aeval s P = 0 := RingHom.mem_ker.1 hP
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1164, hQ, hP0, zero_smul, add_zero]

private theorem mvpoly_poly_prop_lem_16 (s : Fin r → 𝓞 F) {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ primePrimeDef s)
    (δ : 𝓞 F) (i : Fin r) (h : deriv_sum_eq_lem_42 s P = δ • Pi.single i 1) :
    MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
  intro μ hμ
  rcases Nat.lt_or_ge μ.degree 1 with h0 | h1
  · obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
    rw [coeff_eq_of_mvpoly_poly_lem_154, RingHom.mem_ker.1 hP]
    simp
  · obtain ⟨j, rfl⟩ := core_arithmetic_exists_of_deg_lem_2 (show μ.degree = 1 by omega)
    have hj := congrFun h j
    simp only [deriv_sum_eq_lem_42, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj, coeff_C_mul, coeff_X']
    simp [Pi.single_apply, Finsupp.single_left_inj, eq_comm]

end Gradient

theorem mvpoly_poly_exists_lem_64 : IsPolynomialRingsEqPred1156 := by
  intro hK matrix_eq_zero_lem_168 F _ _ m δ x hδ r s hs
  have h_eq_hyp_5496 : ∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
    intro i
    have h_step_hyp_14332 : Submodule.Quotient.mk (δ • Pi.single i 1) = (0 : (Fin r → 𝓞 F) ⧸ mvpolyPolySubmoduleDef_10 s) := by
      rw [Submodule.Quotient.mk_smul, ← submodule_eq_of_mvpoly_poly_lem_8 s hs i,
        ← Derivation.liftKaehlerDifferential_comp_D, ← LinearMap.map_smul, hK F δ (s i) hδ, map_zero]
    obtain ⟨P, hP, hg⟩ := schemes_curves_exists_of_mvpoly_poly_lem_10 s hs ((Submodule.Quotient.mk_eq_zero _).1 h_step_hyp_14332)
    exact ⟨P, mvpoly_poly_prop_lem_16 s hP δ i hg⟩
  obtain ⟨P, hP⟩ := matrix_eq_zero_lem_168 F r m s δ hs h_eq_hyp_5496 (C x)
  refine ⟨P, fun μ hμ => ?_⟩
  have h := hP μ hμ
  rw [← map_mul] at h
  exact h

end Arithmetic2.AllDegreesForm

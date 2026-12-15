import Proofs.PolynomialRings.PolynomialRingsNs1664ArtinGaloisEqPart2
import Proofs.PolynomialRings.ExplicitBoundsMvpolyPoly462

noncomputable section
namespace ExplicitBounds.CurveHeights.PolynomialRingsNs1664
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1034 {K : Type} [Field K] (P : ArtinGaloisNs1316 K) (s : K) :
    (mvpolyPolyDef_462 P).eval s = MvPolynomial.eval ![1, s] P := by
  have key : (Polynomial.evalRingHom s).comp mvpolyPolyDef_462 = MvPolynomial.eval ![1, s] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvpolyPolyDef_462]
    · intro i
      fin_cases i <;> simp [mvpolyPolyDef_462]
  exact RingHom.congr_fun key P

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_526 {K : Type} [Field K] (g : Fin 2 → ArtinGaloisNs1316 K) (v : Fin 2 → K) (P : ArtinGaloisNs1316 K) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) =
        MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem tot_deg_eq_zero_of_mvpoly_poly_lem_6 {D : ℕ} {Δ Φ : ArtinGaloisNs1316 F} (hΔ : Δ.IsHomogeneous D) (h_le_hyp_10234 : Δ ≠ 0)
    (hz : ∀ x z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Δ) = 0 →
        MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Φ) ≠ 0)
    {h : ArtinGaloisNs1316 F} (h1 : h ∣ Δ) (h2 : h ∣ Φ) : h.totalDegree = 0 := by
  by_contra IsPolyCoeffNatDegLePred6
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2)
      (algebraMap F (AlgebraicClosure F))) :=
    MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
  set Δ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Δ with h_step_hyp_55418
  set Φ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Φ with h_step_hyp_48670
  set h' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h with hh'
  have h_ne_zero_hyp_1698 : Δ' ≠ 0 := fun h0 => h_le_hyp_10234 (hinj (by rw [← h_step_hyp_55418, h0, map_zero]))
  have h_step_hyp_18340 : Δ'.IsHomogeneous D := hΔ.map _
  have h_ne_zero_hyp_196 : mvpolyPolyDef_462 Δ' ≠ 0 := fun h0 =>
    h_ne_zero_hyp_1698 (matrix_linear_eq_of_mvpoly_poly_lem_104 h_step_hyp_18340 (MvPolynomial.isHomogeneous_zero _ _ D) (by rw [h0, map_zero]))
  obtain ⟨c, hc⟩ : ∃ c, (mvpolyPolyDef_462 Δ').eval c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h_ne_zero_hyp_196 (Polynomial.funext fun r => by simp [hc r])
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1034] at hc
  set g : Fin 2 → ArtinGaloisNs1316 (AlgebraicClosure F) :=
    ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1] with hg
  have h_step_hyp_16948 : ∀ P : ArtinGaloisNs1316 (AlgebraicClosure F),
      MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 0]
        (MvPolynomial.aeval g P) = P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply P]
    congr 2
    funext i
    fin_cases i <;> simp [hg]
  have hgh : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have h_mvpoly_poly_eq_hyp_48 : (MvPolynomial.aeval g Δ').IsHomogeneous (1 * D) := h_step_hyp_18340.aeval g hgh
  have matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] (MvPolynomial.aeval g Δ') ≠ 0 := by
    have zmodDef_48 : (fun i => MvPolynomial.eval ![0, 1] (g i)) = ![1, c] := by
      funext i
      fin_cases i <;> simp [hg]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_526, zmodDef_48]
    exact hc
  have hdvd : MvPolynomial.aeval g h' ∣ MvPolynomial.aeval g Δ' :=
    map_dvd _ (map_dvd (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) h1)
  have hpos : (MvPolynomial.aeval g h').totalDegree ≠ 0 := by
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have mvpoly_poly_coeff_eq_lem_106 : h' = MvPolynomial.C ((MvPolynomial.aeval g h').coeff 0) := by
      rw [← h_step_hyp_16948 h', h0]
      simp
    have hC : h = MvPolynomial.C (h.coeff 0) := hinj (by
      rw [← hh', mvpoly_poly_coeff_eq_lem_106, MvPolynomial.map_C]
      congr 1
      simpa [hh', MvPolynomial.coeff_map] using
          (congrArg (fun p : ArtinGaloisNs1316 (AlgebraicClosure F) => p.coeff 0) mvpoly_poly_coeff_eq_lem_106).symm)
    exact IsPolyCoeffNatDegLePred6 (by rw [hC, MvPolynomial.totalDegree_C])
  have hle := nat_deg_tot_deg_le_of_mvpoly_poly_lem_26 h_mvpoly_poly_eq_hyp_48 matrix_linear_le_lem_662 hdvd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (mvpolyPolyDef_462 (MvPolynomial.aeval g h')) (fun hd => by
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega)
  have matrix_linear_exists_lem_288 : (fun i => MvPolynomial.eval ![1, t] (g i)) = ![t, 1 + c * t] := by
    funext i
    fin_cases i <;> simp [hg]
  have witt_subspace_eq_zero_lem_174 : MvPolynomial.eval ![t, 1 + c * t] h' = 0 := by
    rw [← matrix_linear_exists_lem_288, ← polynomial_rings_eq_of_mvpoly_poly_lem_526, ← polynomial_rings_eq_of_mvpoly_poly_lem_1034]
    exact ht
  have hnz : t ≠ 0 ∨ 1 + c * t ≠ 0 := by
    by_cases matrix_linear_exists_lem_1318 : t = 0
    · right
      simp [matrix_linear_exists_lem_1318]
    · exact Or.inl matrix_linear_exists_lem_1318
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2
  refine hz t (1 + c * t) hnz ?_ ?_
  · rw [h_step_hyp_55418, hq, map_mul, map_mul, ← hh', witt_subspace_eq_zero_lem_174, zero_mul]
  · rw [h_step_hyp_48670, hr, map_mul, map_mul, ← hh', witt_subspace_eq_zero_lem_174, zero_mul]

end ExplicitBounds.CurveHeights.PolynomialRingsNs1664

import Proofs.TensorLiouville.SmoothHypersurfacesMatrixLinearNs2040
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology

namespace SmoothHypersurfaces.CoreArithmeticNs3214
namespace ArtinGaloisNs1548
variable {n : ℕ}

theorem mvpoly_poly_deriv_exists_lem_52 (p q : MatrixLinearNs2040 n) (α : Fin n →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp

theorem mvpoly_poly_eq_lem (G : MatrixLinearNs2040 n) : subst 1 G = G := by
  have : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) * X j : Fin n → MatrixLinearNs2040 n) = X := funext fun i => by
    rw [Finset.sum_eq_single i (fun j _ h => by rw [Matrix.one_apply_ne h.symm, map_zero, zero_mul]) (by simp), Matrix.one_apply_eq, map_one, one_mul]
  rw [subst, this, aeval_X_left_apply]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial.map φ (subst g F) = subst (g.map φ) (MvPolynomial.map φ F) := by
  unfold subst
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X, map_sum, map_C, Matrix.map_apply]

theorem witt_subspace_eq_of_mvpoly_poly_lem (G : MatrixLinearNs2040 n) (α : Fin n →₀ ℕ) : ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, ∀ g : Matrix (Fin n) (Fin n) ℂ,
    (subst g G).coeff α = eval (fun p => g p.1 p.2) Q := by
  refine ⟨(subst (Matrix.of fun i j => X (i, j)) (MvPolynomial.map C G)).coeff α, fun g => ?_⟩
  have e := polynomial_rings_eq_of_mvpoly_poly_lem_4 (eval fun p : Fin n × Fin n => g p.1 p.2) (Matrix.of fun i j => X (i, j)) (MvPolynomial.map C G)
  have e1 : (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) ℂ)).map (eval fun p => g p.1 p.2) = g := by
    ext i j
    simp
  have e2 : (eval fun p : Fin n × Fin n => g p.1 p.2).comp C = RingHom.id ℂ := RingHom.ext fun a => eval_C a
  rw [← coeff_map, e, e1, MvPolynomial.map_map, e2, MvPolynomial.map_id]

theorem sum_exists_lem_8 (L : MatrixLinearNs2040 n →ₗ[ℂ] MatrixLinearNs2040 n) {s : Finset (Fin n →₀ ℕ)} {F : MatrixLinearNs2040 n} (h : F = ∑ β ∈ s, F.coeff β • monomial β (1 : ℂ)) (α : Fin n →₀ ℕ) :
    (L F).coeff α = ∑ β ∈ s, F.coeff β * (L (monomial β 1)).coeff α := by
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, coeff_sum, coeff_smul, smul_eq_mul]

theorem coeff_eq_of_mvpoly_poly_lem_266 (g : Matrix (Fin n) (Fin n) ℂ) {s : Finset (Fin n →₀ ℕ)} {F : MatrixLinearNs2040 n} (h : F = ∑ β ∈ s, F.coeff β • monomial β (1 : ℂ)) (α : Fin n →₀ ℕ) :
    (subst g F).coeff α = ∑ β ∈ s, F.coeff β * (subst g (monomial β 1)).coeff α :=
  sum_exists_lem_8 (aeval fun i => ∑ j, C (g i j) * X j : MatrixLinearNs2040 n →ₐ[ℂ] MatrixLinearNs2040 n).toLinearMap h α

theorem polynomial_rings_eq_lem_4376 {Φ Ψ : ℂ → MatrixLinearNs2040 n} {ξ ζ : MatrixLinearNs2040 n} {t₀ : ℂ} (h : IsHasDerivCoeffEqPred Φ ξ t₀) (h' : IsHasDerivCoeffEqPred Ψ ζ t₀) :
    IsHasDerivCoeffEqPred (fun t => Φ t * Ψ t) (ξ * Ψ t₀ + Φ t₀ * ζ) t₀ := by
  intro α
  simp only [mvpoly_poly_deriv_exists_lem_52, coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun p _ => (h p.1).mul (h' p.2)

theorem derivCoeffSumDef (Y : Matrix (Fin n) (Fin n) ℂ) (t₀ : ℂ) (G : MatrixLinearNs2040 n) :
    IsHasDerivCoeffEqPred (fun t => subst (1 + (t - t₀) • Y) G) (∑ i, ∑ j, Y i j • (X j * pderiv i G)) t₀ := by
  have one : ∀ G : MatrixLinearNs2040 n, subst (1 + (t₀ - t₀) • Y) G = G := fun G => by
    rw [sub_self, zero_smul, add_zero, ArtinGaloisNs1548.mvpoly_poly_eq_lem]
  induction G using MvPolynomial.induction_on with
  | C a =>
    intro α
    simpa [subst] using hasDerivAt_const t₀ ((C a : MatrixLinearNs2040 n).coeff α)
  | add p q hp hq =>
    intro α
    have := (hp α).add (hq α)
    simp only [subst, map_add (aeval _), map_add (pderiv _), mul_add, smul_add, Finset.sum_add_distrib, mvpoly_poly_deriv_exists_lem_52] at this ⊢
    exact this
  | mul_X p i hp =>
    have hx : IsHasDerivCoeffEqPred (fun t => subst (1 + (t - t₀) • Y) (X i : MatrixLinearNs2040 n)) (∑ j, Y i j • X j) t₀ := by
      intro α
      simp only [subst, aeval_X, coeff_sum, coeff_C_mul, coeff_smul, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
      refine HasDerivAt.fun_sum fun j _ => ?_
      simpa using ((((hasDerivAt_id t₀).sub_const t₀).mul_const (Y i j)).const_add ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).mul_const ((X j : MatrixLinearNs2040 n).coeff α)
    have := polynomial_rings_eq_lem_4376 hp hx
    simp only [one] at this
    convert this using 1
    · exact funext fun t => map_mul (aeval _) _ _
    · simp only [pderiv_mul, mul_add, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_assoc, mul_smul_comm]
      congr 1
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp [mul_comm]

variable {s : Finset (Fin n →₀ ℕ)} {d : ℕ} (hs : ∀ F : MatrixLinearNs2040 n, F.IsHomogeneous d → F = ∑ β ∈ s, F.coeff β • monomial β (1 : ℂ))
include hs
theorem matrix_linear_eq_lem_6810 {g : ℂ → Matrix (Fin n) (Fin n) ℂ} {Φ : ℂ → MatrixLinearNs2040 n} {t₀ : ℂ} (hg : ∀ i j, AnalyticAt ℂ (fun t => g t i j) t₀) (h : MatrixLinearStruct96 d Φ t₀) (α : Fin n →₀ ℕ) :
    AnalyticAt ℂ (fun t => (subst (g t) (Φ t)).coeff α) t₀ := by
  choose Q hQ using witt_subspace_eq_of_mvpoly_poly_lem (n := n)
  refine AnalyticAt.congr ?_ (h.2.mono fun t a => (coeff_eq_of_mvpoly_poly_lem_266 (g t) (hs _ a) α).symm)
  refine Finset.analyticAt_fun_sum _ fun β _ => (h.1 β).mul ?_
  simp only [hQ]
  exact AnalyticAt.aeval_mvPolynomial (f := fun t (p : Fin n × Fin n) => g t p.1 p.2) (fun p => hg p.1 p.2) _

theorem convexMeasureDef_2 {T : Type} {l : Filter T} {g : T → Matrix (Fin n) (Fin n) ℂ} {g₀ : Matrix (Fin n) (Fin n) ℂ} {Φ : T → MatrixLinearNs2040 n} {F : MatrixLinearNs2040 n} (hg : Tendsto g l (𝓝 g₀))
    (h : IsTendstoCoeffEventuallyPred d l Φ F) (α : Fin n →₀ ℕ) : Tendsto (fun t => (subst (g t) (Φ t)).coeff α) l (𝓝 ((subst g₀ F).coeff α)) := by
  choose Q hQ using witt_subspace_eq_of_mvpoly_poly_lem (n := n)
  refine Tendsto.congr' (h.2.1.mono fun t a => (coeff_eq_of_mvpoly_poly_lem_266 (g t) (hs _ a) α).symm) ?_
  rw [coeff_eq_of_mvpoly_poly_lem_266 g₀ (hs _ h.1) α]
  refine tendsto_finsetSum _ fun β _ => (h.2.2 β).mul ?_
  simp only [hQ]
  exact ((MvPolynomial.continuous_eval _).tendsto _).comp (tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hg p.1) p.2)

theorem deriv_sum_eq_of_coeff_lem (g Y : Matrix (Fin n) (Fin n) ℂ) {Φ : ℂ → MatrixLinearNs2040 n} {η : MatrixLinearNs2040 n} {t₀ : ℂ} (h : MatrixLinearStruct96 d Φ t₀) (v : IsHasDerivCoeffEqPred Φ η t₀) (hη : η.IsHomogeneous d) :
    IsHasDerivCoeffEqPred (fun t => subst g (Φ t)) (subst g η) t₀ ∧
    IsHasDerivCoeffEqPred (fun t => subst (1 + (t - t₀) • Y) (Φ t)) (η + ∑ i, ∑ j, Y i j • (X j * pderiv i (Φ t₀))) t₀ := by
  refine ⟨fun α => ?_, fun α => ?_⟩
  · rw [coeff_eq_of_mvpoly_poly_lem_266 g (hs _ hη) α]
    exact (HasDerivAt.fun_sum fun β _ => (v β).mul_const _).congr_of_eventuallyEq (h.2.mono fun t a => coeff_eq_of_mvpoly_poly_lem_266 g (hs _ a) α)
  · have e1 := coeff_eq_of_mvpoly_poly_lem_266 (1 + (t₀ - t₀) • Y) (hs _ hη) α
    have e2 := sum_exists_lem_8 (∑ i, ∑ j, Y i j • (LinearMap.mulLeft ℂ (X j : MatrixLinearNs2040 n) ∘ₗ (pderiv i : Derivation ℂ (MatrixLinearNs2040 n) (MatrixLinearNs2040 n)).toLinearMap)) (hs _ h.2.self_of_nhds) α
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe] at e2
    have matrix_linear_eq_lem_9940 : subst (1 + (t₀ - t₀) • Y) η = η := by rw [sub_self, zero_smul, add_zero, ArtinGaloisNs1548.mvpoly_poly_eq_lem]
    rw [matrix_linear_eq_lem_9940] at e1
    rw [mvpoly_poly_deriv_exists_lem_52, e1, e2, ← Finset.sum_add_distrib]
    exact (HasDerivAt.fun_sum fun β _ => (v β).mul (derivCoeffSumDef Y t₀ (monomial β 1) α)).congr_of_eventuallyEq (h.2.mono fun t a => coeff_eq_of_mvpoly_poly_lem_266 _ (hs _ a) α)
end ArtinGaloisNs1548
end SmoothHypersurfaces.CoreArithmeticNs3214

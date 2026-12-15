import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart22
import Proofs.MatrixLinear.CoreArithmeticNs2522CoeffNatDeg
import Proofs.CoreArithmetic.CoreArithmeticNs2522DetNeZero
import Proofs.PolynomialRings.CoreArithmeticNs2522DerivEqMvpoly
import Proofs.WittSubspace.TAbsExists308

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K MvPolynomial

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : CombinatoricsGraphNs30 g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

private theorem ComplexAnalyticNs28.mvpoly_poly_eq_zero_lem_158 [Fintype ι] (h : ComplexAnalyticNs28 f Λ) (hp : MatrixLinearNs122.MvpolyPolyDerivStruct18 f) :
    ∃ e : Option (Fin g) → ι, ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ z, eval (f z ∘ e) Q = 0) → Q = 0 := by
  refine MatrixLinearNs122.mvpoly_poly_eq_zero_lem_158 (fun z => Matrix.of fun b j => j.elim (f z b) fun i => fderiv ℂ f z (Pi.single i 1) b) hp
    (fun n Q hQ Q₀ z j => ?_) fun z => det_ne_zero_of_lin_indep_matrix_lem_2 fun v core_arithmetic_eq_lem_15176 => ?_
  · obtain _ | i := j
    · have e := has_deriv_eq_of_mvpoly_poly_lem_6 (x := fun s : ℝ => (1 + s : ℂ) • f z) (x' := f z) (t := 0)
        (fun b => by simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const (f z b)) Q
      simp only [mvpoly_poly_eq_lem_864 hQ, Q₀, mul_zero] at e
      simpa using e.unique (hasDerivAt_const _ _)
    · have d := has_deriv_deriv_eq_of_diff_lem_16 h.differentiable z 0 (Pi.single i 1)
      rw [← Complex.ofReal_zero] at d
      have e := has_deriv_eq_of_mvpoly_poly_lem_6 (fun b => (hasDerivAt_pi.1 d b).comp_ofReal) Q
      simp only [Q₀] at e
      simpa using e.unique (hasDerivAt_const _ _)
  · have hb : v none • f z + fderiv ℂ f z (fun i => v (some i)) = 0 := by
      rw [← core_arithmetic_eq_lem_15176, ← Finset.univ_sum_single fun i => v (some i), map_sum]
      funext b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply, Option.elim, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (f z b)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_one (v (some i)), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    have h1 := h.deriv_eq_zero_fld z _ (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hb)
    rw [h1, map_zero, add_zero] at hb
    funext j
    obtain _ | i := j
    · exact (smul_eq_zero.1 hb).resolve_right (h.ne_zero z)
    · exact congrFun h1 i

private theorem CombinatoricsGraphNs30.IsModel.polynomial_rings_iff_of_mvpoly_poly_lem_4 [Fintype ι] (h : X.IsModel ψ f Λ) {κ : Type}
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    (∀ z, eval (L (f z)) Q = 0) ↔ ∀ x, eval (L fun i => ψ i x) Q = 0 := by
  obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  have e : ∀ a, eval (L (f (P a))) Q = 0 ↔ eval (L fun i => ψ i (16 • a)) Q = 0 := fun a => by
    obtain ⟨c, c₀, hc⟩ := h.value a
    rw [hP, hc, map_smul, mvpoly_poly_eq_lem_864 hQ, mul_eq_zero_iff_left (pow_ne_zero n c₀)]
  refine ⟨fun H x => ?_, fun H z => ?_⟩
  · have := (e ((16 : ℝ)⁻¹ • x)).1 (H _)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num)] at this
  · obtain ⟨a, rfl⟩ := P.surjective z
    exact (e a).2 (H _)

private theorem CombinatoricsGraphNs30.SchemesCurvesNs554.matrix_linear_iff_lem_10 [Fintype ι] (s : X.SchemesCurvesNs554 ψ) {κ : Type} (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    AbelianHeightsNs520 (16 * k) X.Ω n fun x => eval (L fun i => ψ i x) Q := by
  classical
  refine AbelianHeightsNs520.eval (w := 1) (fun v => ?_) hQ
  have e : (fun x => L (fun i => ψ i x) v) = ∑ i, (fun _ => L (fun j => if i = j then 1 else 0) v) * ψ i := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => AbelianHeightsNs520.add) AbelianHeightsNs520.mvpoly_poly_eq_lem_20 fun i _ =>
    (AbelianHeightsNs520.const _).mul (s.isTheta i).matrix_linear_iff_lem_10

theorem CombinatoricsGraphNs30.IsModel.sum_exists_lem_64 [Fintype ι] (h : X.IsModel ψ f Λ) (s : X.SchemesCurvesNs554 ψ) {y : ι → ℂ} (y₀ : y ≠ 0)
    (off : ∀ z (c : ℂ), y ≠ c • f z) : ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous (wittSubspaceDef_174 g (16 * k)) ∧
      (∀ x, eval (fun i => ψ i x) Q = 0) ∧ eval y Q ≠ 0 := by
  have N₀ : 16 * k ≠ 0 := mul_ne_zero (by norm_num) X.ne_zero
  have hN : Even (16 * k) := Even.mul_right (by norm_num) k
  have T : SchemesCurvesNs286.T.WittSubspaceNs580 (RingHom.id ℂ) Λ f := ⟨h.embeds.differentiable, h.embeds.ne_zero, h.embeds.fibre,
    h.embeds.deriv_eq_zero_fld, h.embeds.compact, fun z _ _ _ => ⟨1, f z, (one_smul _ _).symm⟩⟩
  obtain ⟨P, d, hP, zero, ne⟩ : ∃ (P : MvPolynomial ι ℂ) (d : ℕ), P.IsHomogeneous d ∧ (∀ z, eval (f z) P = 0) ∧
      eval y P ≠ 0 := by
    by_contra! H
    obtain ⟨z, c, hz⟩ := T.submodule_mem_lem_6 y₀ H
    exact off z c hz
  obtain ⟨e, free⟩ := h.embeds.mvpoly_poly_eq_zero_lem_158 fun τ _ H hH => by
    have := Fintype.ofFinite τ
    choose n hn using fun t => (hH t).1
    have h_lt_hyp_1960 : (∏ t, H t).IsHomogeneous (∑ t, n t) := IsHomogeneous.prod _ _ _ fun t _ => hn t
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (AbelianHeightsNs520.abs_prod_ne_zero_lem X.absDef_314 Finset.univ
      (fun t _ => s.matrix_linear_iff_lem_10 LinearMap.id (hn t)) fun t _ => Function.ne_iff.2
        (not_forall.1 fun H₀ => not_forall.2 (hH t).2 ((h.polynomial_rings_iff_of_mvpoly_poly_lem_4 LinearMap.id (hn t)).2 H₀)))
    obtain ⟨z, hz⟩ := not_forall.1 fun H₀ => hx (by simpa using (h.polynomial_rings_iff_of_mvpoly_poly_lem_4 LinearMap.id h_lt_hyp_1960).1 H₀ x)
    rw [map_prod] at hz
    exact ⟨z, fun t => Finset.prod_ne_zero_iff.1 hz t (Finset.mem_univ t)⟩
  obtain ⟨Q, hQ, Q₀, Q₁⟩ := matrix_linear_prop_of_mvpoly_poly_lem_458 (p := f) (r := wittSubspaceDef_174 g (16 * k)) 0 (fun Q Q' H => by
    by_contra! H'
    obtain ⟨z, _, c, _, _, hz⟩ := T.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 H'.1 H'.2
    exact hz (H z c)) free (fun L => by
    obtain ⟨R, hR, hi⟩ := MatrixLinearNs122.mvpoly_poly_lin_indep_prop_lem (κ := Option (Fin g)) (((g + 1) * (16 * k) ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at hR
    obtain ⟨Q, Q₀, hQ, Q₁⟩ := MatrixLinearNs122.mvpoly_poly_ne_zero_lem_94 (fun x => L fun i => ψ i x) hR hi fun hi => by
      have e := AbelianHeightsNs520.card_le_of_matrix_lem_2 X.absDef_314 hN N₀ (by positivity) (fun u => s.matrix_linear_iff_lem_10 L (hR u)) hi
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
        mul_pow _ (_ ^ g), ← pow_succ'] at e
      exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)
    exact ⟨Q, Q₀, hQ, (h.polynomial_rings_iff_of_mvpoly_poly_lem_4 L hQ).2 Q₁⟩) hP zero ne
  exact ⟨Q, hQ, (h.polynomial_rings_iff_of_mvpoly_poly_lem_4 LinearMap.id hQ).1 Q₀, Q₁⟩

end CoreArithmeticNs2522

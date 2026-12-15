import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties
namespace PolynomialRingsNs1324

theorem matrix_linear_eq_of_mvpoly_poly_lem_4 {E R : Type} [CommRing E] [CommRing R] (φ : E →+* R) {N d : ℕ} {f : MvPolynomial (Fin N) E}
    (h : f.IsHomogeneous d) (c : R) (x : Fin N → R) : eval₂ φ (c • x) f = c ^ d * eval₂ φ x f := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α a => ?_
  have e : (Finsupp.weight fun _ => 1) α = d := h (mem_support_iff.1 a)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at e
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem on {N d : ℕ} {E R J : Type} [Field E] [Field R] [Algebra E R] {G : J → CombinatoricsGraphNs8 N E} {x : Fin N → R}
    (hG : ∀ j, (G j).IsHomogeneous d) (h : ArtinGaloisNs1996 G x) : ArtinGaloisNs2186 (gen G) (algebraMap E R) x := by
  refine ⟨h.1, fun f hf => ?_⟩
  have le : gen G ≤ RingHom.ker (eval₂Hom (algebraMap E R) x) := Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    have m : G j ∈ gen G := Ideal.subset_span ⟨j, rfl⟩
    refine (h.2 (G j) d (hG j)).1 ?_
    first
      | exact ⟨0, fun _ => Ideal.mul_mem_left _ _ m⟩
      | exact fun _ => ⟨0, Ideal.mul_mem_left _ _ m⟩)
  exact le hf

end PolynomialRingsNs1324

open PolynomialRingsNs1324 in
theorem polynomial_rings_eq_lem_3450 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsPolynomialRingsNeZeroPred6 → IsPolynomialRingsIffPred42 → IsArtinGaloisLtPred80 := by
  intro _ _ cc IsSubmoduleAbsExistsPred82 N n d E R J _ _ _ _ _ G l S x D hG hp a b e γ can
  have o := on hG hp.generic
  obtain ⟨h_step_hyp_34788, -, polynomial_rings_prop_of_matrix_det_lem_6⟩ := cc N n a b e d E E R J (algebraMap E R) G γ l S x D hG can o hp.one
    (fun i c => (D i).map_algebraMap c) hp.frame.dual
  have key : ∀ (k : ℕ) (f : CombinatoricsGraphNs8 N E) (O : ValuationSubring R), f.IsHomogeneous (b * k) → Over E O →
      UniformBounds.ArtinGaloisNs1958 D O (a * k) (aeval x f / aeval x (artinGaloisDef_1432 γ l S) ^ k) 1 := by
    intro k f O hf matrix_linear_eventually_lem_124
    have : Nonempty (Fin N) := ⟨l⟩
    obtain ⟨l', hl⟩ := Finite.exists_max fun j => O.valuation (x j)
    have p : 0 < O.valuation (x l') := by
      have h1 := hl l
      rw [hp.one, map_one] at h1
      exact zero_lt_one.trans_le h1
    have x0 : x l' ≠ 0 := (map_ne_zero _).1 p.ne'
    have m : ∀ j, x j / x l' ∈ O := fun j => by
      rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ p]
      exact hl j
    let φ : E →+* O := (algebraMap E R).codRestrict O.toSubring matrix_linear_eventually_lem_124
    let x' : Fin N → O := fun j => ⟨x j / x l', m j⟩
    have ev : ∀ g : CombinatoricsGraphNs8 N E, ((eval₂ φ x' g : O) : R) = eval₂ (algebraMap E R) ((x l')⁻¹ • x) g := fun g => by
      refine (eval₂_comp_left O.subtype φ x' g).trans ?_
      congr 1
      funext j
      exact div_eq_inv_mul _ _
    obtain ⟨S', -, -, hu, -⟩ := IsSubmoduleAbsExistsPred82 N n a b e d E O J φ G γ l' x' hG can (Subtype.ext (div_self x0)) fun j =>
      Subtype.ext (by
        rw [ev, matrix_linear_eq_of_mvpoly_poly_lem_4 _ (hG j), o.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
        rfl)
    have u1 : O.valuation (eval₂ (algebraMap E R) ((x l')⁻¹ • x) (artinGaloisDef_1432 γ l' S')) = 1 := by
      rw [← ev]
      exact (O.valuation_eq_one_iff _).1 hu
    have f1 : O.valuation (eval₂ (algebraMap E R) ((x l')⁻¹ • x) f) ≤ 1 := by
      rw [← ev]
      exact O.valuation_le_one _
    have c1 := polynomial_rings_prop_of_matrix_det_lem_6 l' S' x0
    refine ⟨fun j => x (S' j) / x l', fun j => m _, ?_⟩
    have mvpolyPolyDef_950 : MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14 D (fun j => x (S' j) / x l') = (Matrix.of fun i j => D i (x (S' j) / x l')).det := rfl
    rw [mvpolyPolyDef_950, aeval_def, aeval_def]
    generalize (Matrix.of fun i j => D i (x (S' j) / x l')).det = Δ at c1 ⊢
    have h_step_hyp_58414 : eval₂ (algebraMap E R) ((x l')⁻¹ • x) (artinGaloisDef_1432 γ l' S') ≠ 0 := fun z => by
      rw [z, map_zero] at u1
      exact zero_ne_one u1
    have s1 := matrix_linear_eq_of_mvpoly_poly_lem_4 (algebraMap E R) hf (x l')⁻¹ x
    generalize eval₂ (algebraMap E R) ((x l')⁻¹ • x) (artinGaloisDef_1432 γ l' S') = Γ' at u1 c1 h_step_hyp_58414
    generalize eval₂ (algebraMap E R) ((x l')⁻¹ • x) f = y' at f1 s1
    generalize eval₂ (algebraMap E R) x (artinGaloisDef_1432 γ l S) = Γ at h_step_hyp_34788 c1 ⊢
    generalize eval₂ (algebraMap E R) x f = y at s1 ⊢
    have e1 : Δ ^ a = Γ' * x l' ^ b / Γ := by rw [c1]; field_simp
    have e2 : y / Γ ^ k = y' * Δ ^ (a * k) / Γ' ^ k := by
      rw [pow_mul, e1, s1, pow_mul, inv_pow, inv_pow, div_pow, mul_pow]
      field_simp
    rw [e2, map_div₀, map_mul, map_pow, map_pow, u1, one_pow, div_one]
    exact mul_le_mul_left f1 _
  refine ⟨key, fun a0 matrix_linear_eq_lem_4104 => ⟨hp.frame.fg, n, x ∘ S, D, a * 1, (aeval x (artinGaloisDef_1432 γ l S) ^ 1)⁻¹, hp.frame.tb, ?_, by omega,
    inv_ne_zero (pow_ne_zero _ h_step_hyp_34788), ?_⟩⟩
  · ext i j
    rw [Matrix.of_apply, hp.frame.dual, Matrix.one_apply]
  have reg : ∀ j, GT.Regular2 D (a * 1) ((aeval x (artinGaloisDef_1432 γ l S) ^ 1)⁻¹ * x j) := fun j O _ matrix_linear_eventually_lem_124 => by
    obtain ⟨u, hu, h⟩ := key 1 (X l ^ (b - 1) * X j) O (by
      have h1 := ((isHomogeneous_X E l).pow (b - 1)).mul (isHomogeneous_X E j)
      rwa [show 1 * (b - 1) + 1 = b * 1 by omega] at h1) matrix_linear_eventually_lem_124
    rw [one_mul, ← map_pow O.valuation, O.valuation_le_iff] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c, fun i => ⟨u i, hu i⟩, Eq.trans ?_ hc.symm⟩
    rw [map_mul, map_pow, aeval_X, aeval_X, hp.one, one_pow, one_mul, div_eq_inv_mul]
  refine ⟨?_, fun i => reg (S i)⟩
  have h1 := reg l
  rwa [hp.one, mul_one (M := R)] at h1

end ProjectiveVarieties

module
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom29

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs888
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {E : Type} [Field E] [Algebra k E]

private theorem aeval_eq_of_mvpoly_lem_114 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem aeval_eq_zero_of_mvpoly_lem_22 (G : ω.AuxNs4382) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : AuxNs70 σ) {P Q : G.AuxStruct13 E} {x y : Fin (r + 1) → E} (hx : P.AuxNs346 x) (hy : Q.AuxNs346 y)
    (hPQ : (P - Q).aux_sym_7508 σ) (i : ι') (j : Fin G.n) : aeval x (mvpolyAevalDef_86 (σ i) (G.law j) y) = 0 := by
  obtain ⟨e, he⟩ := hσ i
  rw [alg_hom_aeval_eq_of_mvpoly_lem_26]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  by_cases h0 : (fun l => aeval (Sum.elim x y) (G.law j l)) = 0
  · obtain ⟨z, hz⟩ : ∃ z, (P - Q).AuxNs346 z := ⟨_, AuxNs3590.AuxStruct13.aux_lem_21389 _⟩
    have h1 := aeval_eq_of_mvpoly_lem_114 he (0 : E) z
    rw [zero_smul, (hz.aux_sym_7477 hσ).1 hPQ i, mul_zero] at h1
    rw [h0]
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs : (P - Q).AuxNs346 fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P Q x y hx hy j l hl
    exact (hs.aux_sym_7477 hσ).1 hPQ i

theorem of_mvpoly_aeval_lem_23 (hρ : AuxNs70 ρ) (G : ω.AuxNs4382) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : AuxNs70 σ) {P' Q : G.AuxStruct13 E} {x y : Fin (r + 1) → E} (hx : P'.AuxNs346 x) (hy : Q.AuxNs346 y)
    (h : ∀ i j, aeval x (mvpolyAevalDef_86 (σ i) (G.law j) y) = 0) : (P' - Q).aux_sym_7508 σ := by
  obtain ⟨j, l, hjl⟩ := G.complete E P' Q x y hx hy
  have hs : (P' - Q).AuxNs346 fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P' Q x y hx hy j l hjl
  refine (hs.aux_sym_7477 hσ).2 fun i => ?_
  have := h i j
  rw [alg_hom_aeval_eq_of_mvpoly_lem_26] at this
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using this

theorem aeval_eq_zero_of_mvpoly_lem [Infinite E] (hρ : AuxNs70 ρ) (G : ω.AuxNs4382)
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hσ : AuxNs70 σ) {P Q : G.AuxStruct13 E} {x y : Fin (r + 1) → E}
    (hx : P.AuxNs346 x) (hy : Q.AuxNs346 y) (hPQ : (P - Q).aux_sym_7508 σ) (i : ι') (j : Fin G.n) (d : ℕ) :
    aeval x (homogeneousComponent d (mvpolyAevalDef_86 (σ i) (G.law j) y)) = 0 := by
  set p := mvpolyAevalDef_86 (σ i) (G.law j) y
  have hsum : ∀ t : E, aeval (t • x) p =
      ∑ d ∈ Finset.range (p.totalDegree + 1), t ^ d * aeval x (homogeneousComponent d p) := by
    intro t
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      aeval_eq_of_mvpoly_lem_114 (homogeneousComponent_isHomogeneous d p) t x
  set F : Polynomial E := ∑ d ∈ Finset.range (p.totalDegree + 1),
    Polynomial.C (aeval x (homogeneousComponent d p)) * Polynomial.X ^ d with h_step_29193
  have hF : ∀ t, F.eval t = aeval (t • x) p := by
    intro t
    simp only [h_step_29193, hsum, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.diff (Set.finite_singleton (0 : E))).mono fun t ht => ?_
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at ht
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact aeval_eq_zero_of_mvpoly_lem_22 G hσ (hx.smul ht) hy hPQ i j
  by_cases hd : d ≤ p.totalDegree
  · have := congrArg (fun q : Polynomial E => q.coeff d) hF0
    simp only [h_step_29193, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at this
    simpa [Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero d p (by omega), map_zero]

theorem exists_of_mvpoly_alg_hom_lem_2 (hρ : AuxNs70 ρ) (G : ω.AuxNs4382) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : AuxNs70 σ) (f : E →ₐ[k] E) {P Q : G.AuxStruct13 E} {x y : Fin (r + 1) → E} (hx : P.AuxNs346 x)
    (hfx : ∀ l, f (x l) = x l) (hy : Q.AuxNs346 y) (hPQ : (P - Q).aux_sym_7508 σ) :
    ∃ Q' : G.AuxStruct13 E, Q'.AuxNs346 (fun l => f (y l)) ∧ (P - Q').aux_sym_7508 σ := by
  refine ⟨G.map hρ f Q, G.aux_lem_17408 hρ f hy, ?_⟩
  have hP : G.map hρ f P = P := by
    refine AuxNs3590.AuxStruct13.AuxNs346.ext ?_ hx
    have := G.aux_lem_17408 hρ f hx
    simpa only [hfx] using this
  obtain ⟨z, hz⟩ : ∃ z, (P - Q).AuxNs346 z := ⟨_, AuxNs3590.AuxStruct13.aux_lem_21389 _⟩
  have hfz := G.aux_lem_17408 hρ f hz
  rw [map_sub, hP] at hfz
  refine (hfz.aux_sym_7477 hσ).2 fun i => ?_
  have hcomp := congrArg (fun φ : MvPolynomial (Fin (r + 1)) k →ₐ[k] E => φ (σ i)) (MvPolynomial.comp_aeval z f)
  simp only [AlgHom.comp_apply] at hcomp
  rw [← hcomp, (hz.aux_sym_7477 hσ).1 hPQ i, map_zero]

end AuxNs3019.AuxNs3294.AuxNs888

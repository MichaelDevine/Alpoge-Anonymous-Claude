module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIrred

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {d : ℕ}

private lemma mvpoly_poly_eq_lem_88 (r : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : mvpolyPolyMvpolyDef_266 r s y = Polynomial.eval₂ (MvPolynomial.eval s) y r := by
  unfold mvpolyPolyMvpolyDef_266
  rw [Polynomial.eval_map]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_852 (r : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 r p.1 p.2 := by
  have h : ∀ p : (Fin d → ℂ) × ℂ, mvpolyPolyMvpolyDef_266 r p.1 p.2 =
      ∑ i ∈ Finset.range (r.natDegree + 1), eval p.1 (r.coeff i) * p.2 ^ i := by
    intro p
    rw [mvpoly_poly_eq_lem_88, Polynomial.eval₂_eq_sum_range]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_504 {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval t R) = eval (fun j => eval x (t j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]

private lemma poly_eq_of_mvpoly_lem_80 {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (l : MvPolynomial ι ℂ)
    (x : ι → ℂ) (A : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (Polynomial.eval₂ (aeval t).toRingHom l A) =
      mvpolyPolyMvpolyDef_266 A (fun j => eval x (t j)) (eval x l) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, mvpoly_poly_eq_lem_88]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, mvpoly_poly_eq_lem_88, map_mul, map_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polynomial_rings_eq_of_mvpoly_poly_lem_504]

private def mvpolyPolyMvpolyDef_24 {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ m ∈ r.support, Polynomial.C (MvPolynomial.C (r.coeff m) * D ^ (N - ∑ i, m i)) *
    ∏ i, G i ^ m i

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_110 {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ)
    (hr : r.totalDegree ≤ N) (s : Fin d → ℂ) (y : ℂ) (hD : eval s D ≠ 0) :
    mvpolyPolyMvpolyDef_266 (mvpolyPolyMvpolyDef_24 D G N r) s y =
      eval s D ^ N * eval (fun i => mvpolyPolyMvpolyDef_266 (G i) s y / eval s D) r := by
  rw [mvpoly_poly_eq_lem_88, MvPolynomial.eval_eq' _ r, Finset.mul_sum]
  simp only [mvpolyPolyMvpolyDef_24, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, ← mvpoly_poly_eq_lem_88]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : (∑ i, m i) ≤ N := by
    have := (le_totalDegree hm).trans hr
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le IsPolyCoeffNatDegLePred6
  rw [hj, Nat.add_sub_cancel_left]
  simp only [map_mul, MvPolynomial.eval_C, map_pow, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, pow_add]
  field_simp

theorem polynomial_rings_eq_lem_5282 : IsPolynomialRingsEqPred602 := by
  intro hcov ι _ P h d 𝒢 hP hpres q w hq witt_subspace_prop_of_mvpoly_poly_lem_138 hcont
  obtain ⟨h_eq_hyp_1120, hFi, hD0, hind, -, h_step_hyp_10432, hnum, hsurj, hsep⟩ := hpres
  set mvpolyPolyDef_302 : (Fin d → ℂ) × ℂ → ι → ℂ :=
    fun p i => mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) p.1 p.2 / eval p.1 𝒢.matrix_linear_eq_lem_10600 with h_step_hyp_44660
  have hlift : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → mvpolyPolyMvpolyDef_266 𝒢.eqn p.1 p.2 = 0 →
      mvpolyPolyDef_302 p ∈ zeroLocus ℂ P ∧ 𝒢.combinatorics_graph_eq_of_finrank_lem (mvpolyPolyDef_302 p) = p.1 := by
    intro p hD hF
    obtain ⟨x, hx, hxs, hxy⟩ := hsurj p.1 p.2 hD hF
    have hxe : mvpolyPolyDef_302 p = x := by
      funext i
      have := (hnum x hx (by rw [hxs]; exact hD)).2 i
      rw [hxs, hxy] at this
      simp only [h_step_hyp_44660]
      rw [← this]
      field_simp
    exact hxe ▸ ⟨hx, hxs⟩
  have h_step_hyp_16948 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
      mvpolyPolyDef_302 (𝒢.combinatorics_graph_eq_of_finrank_lem x, eval x 𝒢.sep) = x := by
    intro x hx hD
    funext i
    simp only [h_step_hyp_44660]
    rw [← (hnum x hx hD).2 i]
    field_simp
  have hmaps : Set.MapsTo mvpolyPolyDef_302 {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.matrix_linear_eq_lem_10600 ≠ 0 ∧
      mvpolyPolyMvpolyDef_266 𝒢.eqn p.1 p.2 = 0} {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0} :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := hlift p hp.1 hp.2
      exact ⟨h1, by rw [h2]; exact hp.1⟩
  have h_cont_hyp_228 : ContinuousOn mvpolyPolyDef_302 {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.matrix_linear_eq_lem_10600 ≠ 0 ∧
      mvpolyPolyMvpolyDef_266 𝒢.eqn p.1 p.2 = 0} := by
    refine continuousOn_pi.2 fun i => ?_
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_852 _).continuousOn.div
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1
  set n := q.natDegree
  set N := (Finset.range n).sup fun k => (q.coeff k).totalDegree
  set a : ℕ → Polynomial (MvPolynomial (Fin d) ℂ) := fun k =>
    Polynomial.C 𝒢.matrix_linear_eq_lem_10600 ^ (N * (n - 1 - k)) * mvpolyPolyMvpolyDef_24 𝒢.matrix_linear_eq_lem_10600 𝒢.coreArithmeticDef_472 N (q.coeff k) with ha
  set Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ)) :=
    Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k with hQ
  have h_eq_hyp_5318 : Q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  set v : (Fin d → ℂ) × ℂ → ℂ := fun p => eval p.1 𝒢.matrix_linear_eq_lem_10600 ^ N * w (mvpolyPolyDef_302 p) with core_arithmetic_eq_lem_15176
  have h_cont_hyp_274 : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.matrix_linear_eq_lem_10600 ≠ 0 ∧
      mvpolyPolyMvpolyDef_266 𝒢.eqn p.1 p.2 = 0} :=
    (((MvPolynomial.continuous_eval _).comp continuous_fst).pow N).continuousOn.mul
      (hcont.comp h_cont_hyp_228 hmaps)
  have h_step_hyp_32882 : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → mvpolyPolyMvpolyDef_266 𝒢.eqn p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0 := by
    intro p hD hF
    have hr := witt_subspace_prop_of_mvpoly_poly_lem_138 (mvpolyPolyDef_302 p) (hmaps ⟨hD, hF⟩).1 (hmaps ⟨hD, hF⟩).2
    rw [hq.as_sum] at hr
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at hr
    simp only [hQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have h_abs_hyp_36 : ∀ k ∈ Finset.range n,
        Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2 (a k) * v p ^ k =
          eval p.1 𝒢.matrix_linear_eq_lem_10600 ^ (N * n) * (eval (mvpolyPolyDef_302 p) (q.coeff k) * w (mvpolyPolyDef_302 p) ^ k) := by
      intro k hk
      have matrix_linear_eq_lem_14132 := Finset.mem_range.1 hk
      have h_coeff_tot_deg_le_hyp_2 : (q.coeff k).totalDegree ≤ N :=
        Finset.le_sup (f := fun k => (q.coeff k).totalDegree) hk
      simp only [ha, core_arithmetic_eq_lem_15176, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        ← mvpoly_poly_eq_lem_88]
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_110 _ _ _ _ h_coeff_tot_deg_le_hyp_2 _ _ hD]
      have matrix_linear_eq_lem_5150 : N * n = N * (n - 1 - k) + N + N * k := by
        have : n = (n - 1 - k) + 1 + k := by omega
        conv_lhs => rw [this]
        ring
      rw [matrix_linear_eq_lem_5150, pow_add, pow_add, mul_pow, ← pow_mul]
      simp only [h_step_hyp_44660]
      ring
    rw [Finset.sum_congr rfl h_abs_hyp_36, ← Finset.mul_sum]
    have hlead : v p ^ n = eval p.1 𝒢.matrix_linear_eq_lem_10600 ^ (N * n) * w (mvpolyPolyDef_302 p) ^ n := by
      simp only [core_arithmetic_eq_lem_15176, mul_pow, ← pow_mul]
    rw [hlead, ← mul_add]
    exact mul_eq_zero_of_right _ hr
  obtain ⟨B, A, hB, hBA⟩ := hcov d 𝒢.eqn 𝒢.matrix_linear_eq_lem_10600 h_eq_hyp_1120 hFi hD0 hsep Q v h_eq_hyp_5318 h_step_hyp_32882 h_cont_hyp_274
  refine ⟨Polynomial.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep A, aeval 𝒢.coord (B * 𝒢.matrix_linear_eq_lem_10600 ^ N),
    hind _ (mul_ne_zero hB (pow_ne_zero _ hD0)), fun x hx hD => ?_⟩
  have hF : mvpolyPolyMvpolyDef_266 𝒢.eqn (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep) = 0 := h_step_hyp_10432 x hx
  have := hBA (𝒢.combinatorics_graph_eq_of_finrank_lem x, eval x 𝒢.sep) hD hF
  simp only [core_arithmetic_eq_lem_15176, h_step_hyp_16948 x hx hD] at this
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_504, poly_eq_of_mvpoly_lem_80, map_mul, map_pow]
  change eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) B * eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ^ N * w x = _
  rw [mul_assoc, this]
  rfl

end Arithmetic2.AbelianHeights

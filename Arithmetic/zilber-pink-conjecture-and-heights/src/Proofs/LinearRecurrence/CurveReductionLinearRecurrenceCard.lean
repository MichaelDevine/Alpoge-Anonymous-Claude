import Proofs.PolynomialRings.CurveReductionOpPolynomialRingsEq

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CurveReduction
open Polynomial

theorem linear_recurrence_prop_of_card_lem_4 {σ L : Type} [Field L] {T : σ → L} {D n : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (f : L → L)
    (h : ∀ x ∈ s, CoreArithmeticNs1650 T (f x) D B) (hn : s.card ≤ n) : CoreArithmeticNs1650 T (s.map f).prod (n * D) (B ^ n) := by
  refine CoreArithmeticNs1650.mono (D := s.card * D) (B := B ^ s.card) ?_ (Nat.mul_le_mul_right _ hn) (pow_le_pow_right₀ hB hn)
  clear hn
  induction s using Multiset.induction_on with
  | empty => simpa using (CoreArithmeticNs1650.mvpoly_poly_eq_lem : CoreArithmeticNs1650 T 1 0 1)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm, pow_succ']
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem polynomial_rings_prop_of_sum_lem_18 (h3 : MatrixLinearNs1458) (h4 : ArtinGaloisNs2688) : IsMatrixLinearEqPred1560 := by
  intro σ L _ _ _ _ T hT u D B hB hu
  classical
  haveI := hT.isAlgebraic_field
  haveI : Normal (CoreArithmeticNs98 T) L := artin_galois_eq_lem_7774
  have hi : IsIntegral (CoreArithmeticNs98 T) u := Algebra.IsIntegral.isIntegral u
  obtain ⟨p, -, pd, combinatorics_graph_eq_lem_5482, -⟩ := h3 σ L T hT u hu.1
  obtain ⟨P, hP⟩ : ∃ P, P = (minpoly (CoreArithmeticNs98 T) u).map (algebraMap (CoreArithmeticNs98 T) L) := ⟨_, rfl⟩
  have Pm : P.Monic := hP ▸ (minpoly.monic hi).map _
  have Ps : P.Splits := IsAlgClosed.splits P
  have MatrixLinearNs1610 : P.natDegree = deg_ne_lem T u := by rw [hP, natDegree_map]; rfl
  have CoreArithmeticNs3006 : P.roots.card ≤ deg_ne_lem T u := MatrixLinearNs1610 ▸ card_roots' P
  have h_separable_hyp_18 : P.Separable := hP ▸ (minpoly.irreducible hi).separable.map
  have complex_analytic_ne_zero_lem_68 : u ∈ P.roots := (mem_roots Pm.ne_zero).2 (by rw [hP, IsRoot, eval_map_algebraMap]; exact minpoly.aeval _ _)
  have hr : ∀ x ∈ P.roots, CoreArithmeticNs1650 T x D B := fun x hx => by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := CoreArithmeticNs98 T) (x := x) hi.isAlgebraic (by
      have := (mem_roots Pm.ne_zero).1 hx
      rwa [hP, IsRoot, eval_map_algebraMap] at this)
    exact hu.polynomial_rings_eq_lem_90 g
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  have hd : ∀ x ∈ P.roots, CoreArithmeticNs1650 T (P.derivative.eval x) (deg_ne_lem T u * D) ((2 * B) ^ deg_ne_lem T u) := fun x hx => by
    rw [Ps.eval_root_derivative Pm hx]
    exact linear_recurrence_prop_of_card_lem_4 h2B _ _ (fun y hy => two_mul B ▸ (hr x hx).core_arithmetic_prop_lem_12 (hr y (Multiset.mem_of_mem_erase hy)))
      (Multiset.card_erase_le.trans CoreArithmeticNs3006)
  have h_step_hyp_16972 : abelian_heights_lt_lem_46 T u = P.derivative.eval u := by rw [hP, derivative_map, eval_map_algebraMap]; rfl
  have hm : ∀ s ≤ P.roots, CoreArithmeticNs1650 T (s.map P.derivative.eval).prod (deg_ne_lem T u ^ 2 * D) ((2 * B) ^ deg_ne_lem T u ^ 2) := by
    intro s hs
    have := linear_recurrence_prop_of_card_lem_4 (one_le_pow₀ h2B) s _ (fun x hx => hd x (Multiset.mem_of_le hs hx))
      ((Multiset.card_le_card hs).trans CoreArithmeticNs3006)
    rwa [← mul_assoc, ← pow_mul, ← sq] at this
  have hΔ : mvpolyPolyDef_146 T (resultant p p.derivative (deg_ne_lem T u) (deg_ne_lem T u)) = (P.roots.map P.derivative.eval).prod := by
    have := resultant_eq_prod_eval P P.derivative (deg_ne_lem T u) ((natDegree_derivative_le P).trans (by omega)) Ps
    rw [Pm.leadingCoeff, one_pow, one_mul, MatrixLinearNs1610] at this
    rw [← resultant_map_map, ← derivative_map, combinatorics_graph_eq_lem_5482, ← hP, this]
  refine ⟨h_step_hyp_16972 ▸ hd u complex_analytic_ne_zero_lem_68, resultant p p.derivative (deg_ne_lem T u) (deg_ne_lem T u), fun h0 => ?_, ?_,
    ⟨_, hm _ (Multiset.erase_le u _), ?_⟩, fun q hq => ?_⟩
  · rw [h0, map_zero] at hΔ
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hΔ.symm)
    exact h_separable_hyp_18.eval₂_derivative_ne_zero (RingHom.id L) ((mem_roots Pm.ne_zero).1 hx) e
  · obtain ⟨f, e, hf⟩ := (h4 σ L T hT _ _ _ (one_le_pow₀ h2B)).1 (hΔ ▸ artin_galois_mem_of_mvpoly_poly_lem_90 (CoreArithmeticNs98 T) (artin_galois_mem_lem_278 T) _) (hm _ le_rfl)
    rwa [← inj_eq_lem_172 hT.1 (e.trans hΔ.symm)]
  · rw [h_step_hyp_16972]
    exact (Multiset.prod_map_erase (f := fun x => P.derivative.eval x) complex_analytic_ne_zero_lem_68).trans hΔ.symm
  · obtain rfl : q = p := map_injective _ (inj_eq_lem_172 hT.1) (hq.trans combinatorics_graph_eq_lem_5482.symm)
    obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant q q.derivative pd.le
      ((natDegree_derivative_le q).trans (by omega : q.natDegree - 1 ≤ deg_ne_lem T u)) (Or.inl (minpoly.natDegree_pos hi).ne')
    exact ⟨a, b, by rw [mul_comm a, mul_comm b, e]⟩

end MatrixLinearNs2372.CurveReduction

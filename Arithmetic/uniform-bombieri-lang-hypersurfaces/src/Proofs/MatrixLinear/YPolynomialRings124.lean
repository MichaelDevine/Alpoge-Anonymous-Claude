import Proofs.MatrixLinear.VArtinGaloisNs2080
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs1366.Y
open IntermediateField Set Module UniformPoints2.ArtinGaloisNs2980.W UniformPoints2.ArtinGaloisNs1366.V
open Fintype (card)
variable {k K ι τ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype τ] {z : ι → K} {b φ : K} {c c' s : ℕ}

theorem polynomialRingsDef_124 {x : τ → K} (h : ∀ i, ∃ φ ≠ (0 : K), H k z c φ ∧ H k z c (φ * x i)) : ∃ φ ≠ (0 : K), H k z (card τ * c) φ ∧ ∀ i, H k z (card τ * c) (φ * x i) := by
  classical
  choose g matrixLinearDef_936 g1 g2 using h
  have matrix_linear_le_lem_2338 : ∑ _i : τ, c ≤ card τ * c := by rw [Finset.sum_const, smul_eq_mul]; rfl
  refine ⟨∏ i, g i, Finset.prod_ne_zero_iff.2 fun i _ => matrixLinearDef_936 i, (mvpoly_poly_tot_deg_le_lem_206 _ fun i _ => g1 i).mono matrix_linear_le_lem_2338, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact ((mvpoly_poly_tot_deg_le_lem_206 _ fun i _ => g1 i).mul (g2 i)).mono ((Finset.sum_erase_add _ (fun _ => c) (Finset.mem_univ i)).trans_le matrix_linear_le_lem_2338)
theorem prod_prop_lem (n : card τ ≤ s) {w : τ → K} (h : H k z c φ) (hw : ∀ o, H k z c (φ * w o)) {e : ℕ} (x : τ → Fin (e + 1)) :
    H k z (s * c * e) ((∏ _o : τ, φ ^ e) * ∏ o, w o ^ (x o : ℕ)) := by
  rw [← Finset.prod_mul_distrib]
  refine (mvpoly_poly_tot_deg_le_lem_206 _ (d := fun _ => c * e) fun o _ => ?_).mono (by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]; exact Nat.mul_le_mul_right _ n)
  have := (deriv_coeff_nat_deg_le_lem_6 h (e - x o)).mul (deriv_coeff_nat_deg_le_lem_6 (hw o) (x o))
  rwa [← mul_add, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (x o).2)] at this
theorem mvpoly_poly_exists_of_finrank_lem_4 [CharZero k] (polynomial_rings_eq_lem_4454 : UniformPoints2.IsMvpolyPolyTotDegExistsPred38) (hz : IsTranscendenceBasis k z) [FiniteDimensional (adjoin k (range z)) K] (hs : finrank (adjoin k (range z)) K ≤ s)
    (top : adjoin (adjoin k (range z)) {b} = ⊤) (hb : H k z c' b) (n : card ι ≤ s) {ι' : Type} [Finite ι'] {x : ι' → K} (core_arithmetic_eq_lem_9912 : adjoin k (range x) = ⊤) {l : τ → K}
    (matrixLinearDef_216 : card τ ≤ s + 1) (dep : ¬ AlgebraicIndependent k l) (schemesCurvesDef_408 : φ ≠ 0) (h : H k z c φ) (hl : ∀ o, H k z c (φ * l o)) (hx : ∀ o, H k z c (φ * x o)) :
    ∃ P ≠ (0 : MvPolynomial τ k), P.totalDegree ≤ (s + 1) * (s * ((s + 1) * c + (s + 1) * c + c' * s + 1) ^ s) ∧ MvPolynomial.aeval l P = 0 := by
  classical
  by_contra! q
  obtain ⟨B, hB⟩ : ∃ B, B = (s + 1) * c + (s + 1) * c + c' * s + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = s * B ^ s := ⟨_, rfl⟩
  rw [← hB, ← he] at q
  obtain ⟨R, m, r, y, lR, yx, h_step_hyp_48574, e1, e2⟩ := CoreArithmeticNs3826.W.matrix_linear_eq_of_mvpoly_poly_lem x core_arithmetic_eq_lem_9912 (hz.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype ι)) (l ∘ (Fintype.equivFin τ).symm)
    (mt (algebraicIndependent_equiv _).1 dep)
  have lR : ∀ i, l i ∈ R := fun i => by simpa using lR (Fintype.equivFin τ i)
  have core_arithmetic_le_lem_4728 : LinearIndependent k fun α : τ → Fin (e + 1) => (⟨∏ i, l i ^ (α i : ℕ), prod_mem fun i _ => pow_mem (lR i) _⟩ : R) := LinearIndependent.of_comp R.val.toLinearMap
    (CoreArithmeticNs3826.W.box l e fun A d v => by_contra fun PolynomialRingsNs498 => q A PolynomialRingsNs498 (d.trans (Nat.mul_le_mul_right e matrixLinearDef_216)) v)
  have p0 : ∀ (σ : Type) [Fintype σ], ∏ _o : σ, φ ^ e ≠ 0 := fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ schemesCurvesDef_408
  have li := (linearIndependent_smul core_arithmetic_le_lem_4728 (CoreArithmeticNs3826.W.box y e fun A _ v => h_step_hyp_48574 (v.trans (map_zero _).symm))).map'
    (LinearMap.mulLeft k ((∏ _o : τ, φ ^ e) * ∏ _o : Fin m, φ ^ e)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (mul_ne_zero (p0 _) (p0 _))))
  have := matrix_linear_le_of_lin_indep_lem polynomial_rings_eq_lem_4454 hz.1 hs top hb li (c := (s + 1) * c * e + (s + 1) * c * e) fun x => by
    have := (prod_prop_lem matrixLinearDef_216 h hl x.1).mul (prod_prop_lem (w := y) (s := s + 1) (by rw [Fintype.card_fin]; omega) h (fun o => by obtain ⟨i, e⟩ := yx o; exact e ▸ hx i) x.2)
    rwa [mul_mul_mul_comm] at this
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add] at this
  have := (Nat.pow_le_pow_right e.succ_pos (show card ι + 1 ≤ card τ + m by omega)).trans this
  have mvpoly_poly_eq_lem_1986 : 1 ≤ B := by omega
  have := this.trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_left (show _ ≤ B * (e + 1) by
    rw [hB]; generalize (s + 1) * c = x; generalize c' * s = y; nlinarith [Nat.zero_le (y * e), Nat.zero_le x]) _))
  rw [mul_pow, ← mul_assoc, pow_succ'] at this
  have := (Nat.le_of_mul_le_mul_right this (pow_pos e.succ_pos _)).trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_right mvpoly_poly_eq_lem_1986 n))
  omega
theorem complex_analytic_eq_lem_98 [CharZero k] {Ω μ ν : Type} [Field Ω] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Finite μ] [Finite ν] {t : τ → Ω} (ht : IsTranscendenceBasis k t)
    {e : μ → Ω} (core_arithmetic_eq_lem_17194 : adjoin k (range e) = ⊤) {g : ν → K} (tg : adjoin Ω (range g) = ⊤) : ∃ (d : ℕ) (u : Fin d → K) (θ : K), (∀ i, u i ∈ range g) ∧ IsTranscendenceBasis Ω u ∧
      θ ∈ Submodule.span k (range (Sum.elim (algebraMap Ω K ∘ e) g)) ∧ adjoin k (range fun o : Option (τ ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω K ∘ t) u)) = ⊤ := by
  have a0 : Algebra.IsAlgebraic (Algebra.adjoin Ω (range g)) K := ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, tg.ge trivial⟩ : adjoin Ω (range g)))⟩
  obtain ⟨d, u, complexAnalyticDef_138, hu⟩ : ∃ (m : ℕ) (y : Fin m → K), (∀ i, y i ∈ range g) ∧ IsTranscendenceBasis Ω y := by
    obtain ⟨Y, yx, hY⟩ := exists_isTranscendenceBasis_subset (R := Ω) (range g)
    have := ((finite_range g).subset yx).fintype
    exact ⟨_, _, fun i => yx (Subtype.property _), hY.comp_equiv (Fintype.equivFin Y).symm⟩
  have := (UniformBounds.artin_galois_prop_lem_1352 ht hu).isAlgebraic_field
  have tt : adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g)) = ⊤ := top_unique fun x _ => by
    have : x ∈ adjoin Ω (range g) := tg.ge trivial
    induction this using adjoin_induction with
    | mem x m => obtain ⟨i, rfl⟩ := m; exact subset_adjoin _ _ ⟨.inr i, rfl⟩
    | algebraMap r => exact (adjoin_le_iff (T := (adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g))).comap (IsScalarTower.toAlgHom k Ω K))).2 (by
        rintro _ ⟨i, rfl⟩; exact subset_adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g)) ⟨.inl i, rfl⟩) (core_arithmetic_eq_lem_17194.ge trivial)
    | add x y _ _ p q => exact add_mem (p trivial) (q trivial)
    | inv x _ p => exact inv_mem (p trivial)
    | mul x y _ _ p q => exact mul_mem (p trivial) (q trivial)
  obtain ⟨t1, _⟩ := matrix_linear_eq_lem_9664 (adjoin k (range (Sum.elim (algebraMap Ω K ∘ t) u))) (finite_range _) tt
  obtain ⟨θ, m, t2⟩ := mvpoly_poly_ideal_eq_zero_lem_18 _ t1
  refine ⟨d, u, θ, complexAnalyticDef_138, hu, m, ?_⟩
  have matrix_linear_le_lem_2088 : adjoin k (insert θ (range (Sum.elim (algebraMap Ω K ∘ t) u))) = ⊤ := by rw [← union_singleton, ← adjoin_adjoin_left, t2, restrictScalars_top]
  rw [Option.range_eq]
  exact matrix_linear_le_lem_2088
theorem IsMvpolyPolyCardExistsPred10 {s c : ℕ} (hc : c = (s + s * s + (s + 1)) * (s * s + s + 1)) :
    s + (s + 1) * (s * ((s + 1) * c + (s + 1) * c + (s * s + s) * s + 1) ^ s) ≤ W.SchemesCurvesNs264 7 (100 ^ 2) s := by
  have h : W.AbelianHeightsNs314 7 5 s ((s + 1) * c) := hc ▸ .mul (.computable_eq_lem_30 .coreArithmeticDef_56) (.mul (.add (.add .coreArithmeticDef_56 (.mul .coreArithmeticDef_56 .coreArithmeticDef_56)) (.computable_eq_lem_30 .coreArithmeticDef_56)) (.computable_eq_lem_30 (.add (.mul .coreArithmeticDef_56 .coreArithmeticDef_56) .coreArithmeticDef_56)))
  exact W.AbelianHeightsNs314.mono (j := 12) (.add .coreArithmeticDef_56 (.mul (.computable_eq_lem_30 .coreArithmeticDef_56) (.mul .coreArithmeticDef_56 (.pow (.computable_eq_lem_30 (.add (.add h h) (.mul (.add (.mul .coreArithmeticDef_56 .coreArithmeticDef_56) .coreArithmeticDef_56) .coreArithmeticDef_56))) .coreArithmeticDef_56))))
end UniformPoints2.ArtinGaloisNs1366.Y

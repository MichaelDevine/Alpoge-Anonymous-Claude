import Proofs.CoreArithmetic.ArtinGaloisNs1208ArtinGaloisEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.ArtinGaloisNs1208
open PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.TensorLiouvilleNs16.T PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618

theorem val_lt_lem_68 {c : ℂ} (h : IsAlgebraic ℚ c) : IsPrimeValExistsPred4 fun _ V => c ∈ V ∧ ∀ σ : ℂ ≃+* ℂ, V.valuation (σ c - c) < 1 → σ c = c := by
  obtain ⟨P, n, e⟩ := id h
  refine artin_galois_eq_lem_722 (core_arithmetic_eq_lem_12970 (den h) (core_arithmetic_eq_lem_2868 fun d : P.rootSet ℂ => den (((isAlgebraic_of_mem_rootSet d.2).sub h).inv))) fun _ V k => ⟨k.1, fun σ l =>
    sub_eq_zero.1 (((combinatorics_graph_iff_lem_6 V).1 l).resolve_right fun z => z (k.2 ⟨σ c, (Polynomial.mem_rootSet_of_ne n).2 ?_⟩))⟩
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom c P).trans (by rw [e, map_zero])
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {x : T.X} {k : IntermediateField ℚ ℂ}
theorem mvpoly_poly_ne_zero_lem_258 (h : m.WittSubspaceNs42 k x) (f : T.R) : IsAlgebraic k (T.ev x f) := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ integralClosure k ℂ := m.core_arithmetic_le_lem_2526 (S := (integralClosure k ℂ).toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show IsIntegral k (T.ev x _) from (T.ev x).commutes c ▸ (mem_algebraicClosure_iff'.1 c.2).tower_top)
    fun i => isIntegral_algebraMap (x := (⟨_, h i⟩ : k))
  exact (isIntegral_trans (A := integralClosure k ℂ) _ ((m.artin_galois_mem_lem_254 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict _ fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl)).isAlgebraic
theorem linear_recurrence_eq_lem_872 {f : T.R} (h : f ∈ T.polynomial_rings_exists_lem m.Γ) : IsPrimeValExistsPred4 fun _ V => ∀ x (σ : ℂ ≃+* ℂ), (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a) < 1) →
    (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) → σ (T.ev x f) = T.ev x f := by
  refine artin_galois_eq_lem_722 (polynomial_rings_mem_lem_360 m (fun V => ⨅ s : {s : T.X × (ℂ ≃+* ℂ) // (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (s.2 a - a) < 1) ∧
    ∀ i, s.2 (T.ev s.1 (m.z i)) = T.ev s.1 (m.z i)}, (s.1.2.toRingHom.comp (T.ev s.1.1 : T.R →+* ℂ)).eqLocus (T.ev s.1.1))
    (fun c => artin_galois_eq_lem_722 (val_lt_lem_68 (mem_algebraicClosure_iff.1 c.2)) fun _ V k => Subring.mem_iInf.2 fun s => ?_)
    (fun V i => Subring.mem_iInf.2 fun s => s.2.2 i) h) fun _ V k x σ a b => Subring.mem_iInf.1 k ⟨(x, σ), a, b⟩
  change s.1.2 (T.ev _ _) = T.ev _ _
  rw [AlgHom.commutes]
  exact k.2 _ (s.2.1 _ k.1 (mem_algebraicClosure_iff.1 c.2))

theorem matrix_linear_eq_zero_of_matrix_det_lem_8 (convexMeasureDef_464 : IsSumExistsPred110) : IsMatrixLinearIffPred126 := by
  classical
  intro T m E
  obtain ⟨A, l, fx⟩ := m.polynomial_rings_lt_lem_186 fun f : E => f.1
  obtain ⟨G, _, _, _, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -, matrix_linear_ne_zero_lem_334⟩ := l.SchemesCurvesNs32 ⊤
  have up : ∀ {f}, f ∈ T.polynomial_rings_exists_lem A → f ∈ m.B ⊤ A := fun h => m.val_exists_lem_148.2 ⟨h, m.artin_galois_mem_lem_254 _⟩
  refine artin_galois_eq_lem_722 (core_arithmetic_eq_lem_2868 (P := fun (i : E × m.χ) _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.ArtinGaloisNs1088 V x → m.WittSubspaceNs42 k x →
    (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    V.valuation (T.ev x (m.prod_eq_lem_2 i.2)) = 1 → σ (T.ev x i.1) = T.ev x i.1) fun i => ?_) fun _ V h x k σ a b c d f u =>
      a.2.elim fun e v => h (⟨f, u⟩, ⟨e, v.1⟩) x k σ a b c d v.2
  obtain ⟨N, n, d, a, b, h1, h2⟩ := convexMeasureDef_464 T m A ⟨l.op, l.le, l.norm_integral_eq_of_measurable_lem⟩ _ i.2.2
  have mu := pow_mem (m.matrix_linear_mem_lem_1684 (K := ⊤) ⊤ i.2) N
  obtain ⟨t, t1, t2⟩ := sum_eq_zero_lem_140 (G := G) (a := fun j => ⟨_, up (h1 j).1⟩) (b := fun j => ⟨_, up (h1 j).2.1⟩) (μ := ⟨_, m.artin_galois_le_lem_568 l.le mu⟩)
    (witt_subspace_eq_lem_336.forall.2 fun g => Subtype.ext (by
      simp only [matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_182, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, h2 _ g.2, apply_ite Subtype.val, ZeroMemClass.coe_zero]))
    ⟨_, up (fx i.1)⟩
  refine artin_galois_eq_lem_722 (core_arithmetic_eq_lem_12970 (core_arithmetic_eq_lem_12970 (core_arithmetic_eq_lem_2868 fun j => linear_recurrence_eq_lem_872 (f := (t j).1) fun g u => congrArg Subtype.val ((matrix_linear_ne_zero_lem_334 ⟨g, u⟩ _).symm.trans (t1 ..)))
    (linear_recurrence_eq_lem_872 (m.artin_galois_mem_lem_1256 mu))) (core_arithmetic_eq_lem_2868 fun j => core_arithmetic_eq_lem_12970 (core_arithmetic_mem_lem_248 m (a j)) (core_arithmetic_mem_lem_248 m (b j)))) fun _ V ⟨⟨e1, e2⟩, matrix_linear_eq_lem_9940⟩ x k σ h r s z v => ?_
  have s' := fun a u (w : IsAlgebraic ℚ a) => s a u (w.tower_top k)
  have v' : V.valuation (T.ev x (m.prod_eq_lem_2 i.2 ^ N)) = 1 := by rw [map_pow, map_pow, v, one_pow]
  refine sub_eq_zero.1 ((mul_eq_zero.1 (t2 ℂ ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) (σ.toRingHom.comp ((T.ev x : T.R →+* ℂ).comp
    (Subring.subtype _))) (fun j => e1 j x σ s' z) (e2 x σ s' z))).resolve_left (mul_ne_zero (fun e => ?_) fun e => ?_))
  · exact zero_ne_one ((map_zero _).symm.trans ((congrArg V.valuation e).symm.trans v'))
  have := V.valuation.map_sum_lt one_ne_zero fun j (_ : j ∈ Finset.univ) => core_arithmetic_eq_of_matrix_lem_334 V (s _ (val_lt_lem_84 h (matrix_linear_eq_lem_9940 j).1) (mvpoly_poly_ne_zero_lem_258 r _)) (val_lt_lem_84 h (matrix_linear_eq_lem_9940 j).2)
  have e' : ∑ j, T.ev x (a j) * T.ev x (b j) = T.ev x (m.prod_eq_lem_2 i.2 ^ N) := by simpa using congrArg (T.ev x) (h2 1 (one_mem _))
  simp only [sub_mul, Finset.sum_sub_distrib] at this
  rw [show ∑ j, σ (T.ev x (a j)) * T.ev x (b j) = 0 from e, e', zero_sub, Valuation.map_neg, v'] at this
  exact this.false

end PureShimura.MatrixLinearNs832.ArtinGaloisNs1208

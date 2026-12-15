import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.MatrixLinear.CombinatoricsGraphNs4AbsExistsPred256
import Proofs.ComplexAnalytic.KAbsNeZero
import Proofs.SchemesCurves.TSchemesCurvesExists
set_option autoImplicit false

open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix
namespace CanonicalHeights.P.CombinatoricsGraphNs4
variable {g : ℕ}

theorem mvpolyPolyDef_42 {a : V (Fin g)} (h : a ∈ CoreArithmeticNs1946 g) : ∃ l, polynomial_rings_ne_zero_of_matrix_abs_lem l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩
  | add _ _ _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨l + l', by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩
  | neg _ _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩

theorem int {a b : V (Fin g)} (h : a ∈ CoreArithmeticNs1946 g) (k : b ∈ CoreArithmeticNs1946 g) : ∃ n : ℤ, sym a b = n := by
  obtain ⟨l, rfl⟩ := mvpolyPolyDef_42 h
  obtain ⟨l', rfl⟩ := mvpolyPolyDef_42 k
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [sym, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct]⟩

theorem linear_recurrence_le_lem {b : V (Fin g)} {n : ℕ} (z : n ≠ 0) (h : n • b ∈ CoreArithmeticNs1946 g) : ∃ a, PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem a = b := by
  obtain ⟨l, e⟩ := mvpolyPolyDef_42 h
  have z' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨(fun i => l.1 i / n, fun i => l.2 i / n), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · have : (l.1 i : ℝ) = n • b.1 i := congrFun (congrArg Prod.fst e) i
    simp [PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, this, z']
  · have : (l.2 i : ℝ) = n • b.2 i := congrFun (congrArg Prod.snd e) i
    simp [PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, this, z']

theorem polynomial_rings_dvd_of_mvpoly_poly_lem {a : V (Fin g)} (h : ∀ b, sym a b = 0) : a = 0 :=
  Prod.ext (dotProduct_self_eq_zero.1 (by simpa [sym] using h (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [sym] using h (a.2, 0)))

end CanonicalHeights.P.CombinatoricsGraphNs4

open CanonicalHeights CanonicalHeights.P.CombinatoricsGraphNs4 in
theorem CanonicalHeights.P.prod_eq_lem_2 (core_arithmetic_eq_lem_3584 : CanonicalHeights.IsMatrixDetExistsPred54) (abs_lt_lem_418 : CanonicalHeights.IsMatrixLinearExistsPred238) (core_arithmetic_eq_lem_3772 : CanonicalHeights.IsMatrixExistsPred140) (alg : CanonicalHeights.ArtinGaloisStruct436) (matrix_linear_eq_lem_8448 : CanonicalHeights.IsMatrixLinearLePred78) (matrix_linear_nonempty_lem_12 : CanonicalHeights.IsPolynomialRingsExistsPred100) : CanonicalHeights.IsMatrixLinearNeZeroPred52 := by
  intro K _ A m c s T _ x τ ρ p ψ _ f C ind ⟨N, hN, matrix_linear_le_lem_2338⟩ P
  obtain ⟨H, ϑ, matrix_linear_eq_zero_of_norm_lem_2, hs, ne, val, inj, -⟩ := s.emb.mvpolyPolyDef_720
  have poly_prop_of_coeff_lem_4 := s.emb.base
  have mvpoly_poly_ideal_mem_lem_34 : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ}, MatrixLinearNs1282 Ω → Function.Surjective (convex_measure_exists_lem_240 Ω) := fun q => q.polynomial_rings_prop_lem_1754.elim fun E e => e ▸ E.surjective
  have normDef_18 : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ} {N : Matrix (Fin h) (Fin A.dim) ℂ} {ϑ : (Fin A.dim → ℂ) → MatrixLinearNs1568 (Fin h) 4 → ℂ}, MatrixLinearNs1282 Ω →
      (∀ z b, convex_measure_exists_lem_240 Ω b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • suppCoeffDef 4 Ω b) → ∀ z, ϑ z ≠ 0 := fun q v z => by
    obtain ⟨b, r⟩ := mvpoly_poly_ideal_mem_lem_34 q _
    obtain ⟨κ, k, t⟩ := v z b r
    rw [t]
    exact smul_ne_zero k (q.abelian_heights_ne_zero_lem_360 ⟨2, rfl⟩ (by norm_num) b)
  obtain ⟨E, hE⟩ := s.emb.tr.sg.polynomial_rings_prop_lem_1754
  have combinatorics_graph_eq_lem_5482 : ∀ z, convex_measure_exists_lem_240 s.X.Ω (E.symm z) = z := fun z => (congrFun hE _).symm.trans (E.apply_symm_apply z)
  have hb : ∀ l ∈ s.Λ, ∃ b ∈ CoreArithmeticNs1946 _, convex_measure_exists_lem_240 s.W b = N *ᵥ l := fun l m => (mvpoly_poly_ideal_mem_lem_34 s.finrankDef_12.sg (N *ᵥ l)).imp fun b q =>
    ⟨(QuotientAddGroup.eq_zero_iff b).1 ((ind N hN l 0 b ((poly_prop_of_coeff_lem_4.ker.1 l).2 m) q).symm.trans (by rw [map_zero, map_zero])), q⟩
  obtain ⟨H', h_step_hyp_49074, h_step_hyp_42882, hs', v'⟩ := core_arithmetic_eq_lem_3772 _ _ s.Λ s.W N s.finrankDef_12.sg hb
  have hz : ∀ z w, (star w ⬝ᵥ H *ᵥ z).im = sym (E.symm z) (E.symm w) := fun z w => by rw [← hs, combinatorics_graph_eq_lem_5482, combinatorics_graph_eq_lem_5482, coreArithmeticDef_20]
  obtain ⟨Ω, N', n, sg, dt, n0, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, h2⟩ := core_arithmetic_eq_lem_3584 _ s.Λ ((16 * C + 1) • H - H') poly_prop_of_coeff_lem_4.polynomial_rings_ne_zero_of_matrix_abs_lem (matrix_eq_lem_36 (16 * C) (matrix_linear_eq_zero_of_norm_lem_2.nat_deg_exists_lem_2 poly_prop_of_coeff_lem_4.polynomial_rings_ne_zero_of_matrix_abs_lem fun e => ne 0 (congrFun e 0)).1 (fun z q =>
      E.symm.map_eq_zero_iff.1 (polynomial_rings_dvd_of_mvpoly_poly_lem fun b => by rw [← E.symm_apply_apply b, ← hz, q, dotProduct_zero, Complex.zero_im])) h_step_hyp_42882.core_arithmetic_eq_lem_19180 fun z => by
      obtain ⟨b, r⟩ := mvpoly_poly_ideal_mem_lem_34 s.finrankDef_12.sg (N *ᵥ z)
      obtain ⟨b', r'⟩ := mvpoly_poly_ideal_mem_lem_34 s.finrankDef_12.sg (N *ᵥ (Complex.I • z))
      have t := matrix_linear_le_lem_2338 (E.symm z) (E.symm (Complex.I • z)) b b' (by rw [combinatorics_graph_eq_lem_5482, combinatorics_graph_eq_lem_5482]) (by rw [combinatorics_graph_eq_lem_5482, r]) (by rw [combinatorics_graph_eq_lem_5482, r'])
      refine (hs' _ _ _ _ r' r).trans_le ?_
      rw [hz]
      push_cast
      linarith) fun l q l' q' => by
    obtain ⟨b, o, r⟩ := hb l q
    obtain ⟨b', o', r'⟩ := hb l' q'
    obtain ⟨i, e⟩ := int o o'
    obtain ⟨i', e'⟩ := int (s.emb.tr.ker.1 ((s.emb.matrixLinearDef_1292.1 (E.symm l)).1 ((combinatorics_graph_eq_lem_5482 l).symm ▸ q))) (s.emb.tr.ker.1 ((s.emb.matrixLinearDef_1292.1 (E.symm l')).1 ((combinatorics_graph_eq_lem_5482 l').symm ▸ q')))
    have t := hs' _ _ _ _ r r'
    rw [coreArithmeticDef_20] at t
    refine ⟨(16 * C + 1) * i' - 16 * i, ?_⟩
    rw [coreArithmeticDef_20, (matrix_linear_prop_of_mvpoly_poly_lem_16 _ _ _ _ _).2, t, hz, e, e']
    push_cast
    ring
  obtain ⟨E', h_exp_le_hyp_114⟩ := sg.polynomial_rings_prop_lem_1754
  obtain ⟨j, hj⟩ : ∃ j : V (Fin A.dim) →+ CoreArithmeticNs2664 (IsIntegralExistsPred A) s.e, ∀ a, j a = s.j (E.symm (N' *ᵥ convex_measure_exists_lem_240 Ω a)) :=
    ⟨AddMonoidHom.mk' (fun a => s.j (E.symm (N' *ᵥ convex_measure_exists_lem_240 Ω a))) fun a b => by rw [← h_exp_le_hyp_114, map_add, mulVec_add, map_add, map_add], fun _ => rfl⟩
  have ideal_zmod_eventually_lem : ∀ a, j a = 0 ↔ N' *ᵥ convex_measure_exists_lem_240 Ω a ∈ s.Λ := fun a => by rw [hj, ← s.emb.matrixLinearDef_1292.1, combinatorics_graph_eq_lem_5482]
  obtain ⟨U, t, w, N₀, ex, d₀, h₀⟩ := s.emb.tr.exp
  obtain ⟨M, _, X, π, e, -⟩ := abs_lt_lem_418 K (IsIntegralExistsPred A) s.e s.ε _ Ω j s.finrankDef_12.ex ⟨s.emb.tr.dim, sg, ⟨fun a h => linear_recurrence_eq_lem_486 a ((ideal_zmod_eventually_lem a).1 h), n, n0, fun l h => (ideal_zmod_eventually_lem _).2 (linear_recurrence_eq_lem_500 l h)⟩,
    U, t, w, N₀ * N', ex, (det_mul N₀ N').trans_ne (mul_ne_zero d₀ dt), fun a => by rw [hj, h₀, combinatorics_graph_eq_lem_5482, mulVec_mulVec]⟩
  obtain ⟨-, T', _, x', τ', ρ', p'⟩ := matrix_linear_nonempty_lem_12 _ s.e Ω X.c s.ε X.θ (e ▸ X.finrankDef_12)
  have core_arithmetic_iff_lem_206 : ∀ z, N' *ᵥ (N'⁻¹ *ᵥ z) = z := fun z => by rw [mulVec_mulVec, mul_nonsing_inv _ dt.isUnit, one_mulVec]
  obtain ⟨H₂, h_step_hyp_10258, h_step_hyp_63180, hs₂, v₂⟩ := core_arithmetic_eq_lem_3772 _ _ s.Λ Ω N'⁻¹ sg fun l m => (mvpoly_poly_ideal_mem_lem_34 sg _).imp fun b q => ⟨linear_recurrence_eq_lem_486 b (by rwa [q, core_arithmetic_iff_lem_206]), q⟩
  have al := alg _ _ s.e s.Λ s.u poly_prop_of_coeff_lem_4 _ _ H H₂ ϑ h_step_hyp_10258 s.y matrix_linear_eq_zero_of_norm_lem_2 h_step_hyp_63180 (fun z => ⟨ne z, normDef_18 sg v₂ z⟩) val inj fun z i i0 q => by
    obtain ⟨b, r⟩ := mvpoly_poly_ideal_mem_lem_34 sg (N'⁻¹ *ᵥ z)
    obtain ⟨κ, -, k⟩ := v₂ z b r
    obtain ⟨a, rfl⟩ := linear_recurrence_le_lem (b := b) i0 (linear_recurrence_eq_lem_486 _ (by rwa [← h_exp_le_hyp_114, map_nsmul, h_exp_le_hyp_114, r, mulVec_smul, core_arithmetic_iff_lem_206]))
    obtain ⟨c', k'⟩ := p'.val _ _ (p'.tor a)
    exact ⟨κ * c', x' (τ' a), by rw [k, k', smul_smul]⟩
  choose z hz' using poly_prop_of_coeff_lem_4.combinatorics_graph_eq_lem_462
  choose c' y hy using fun a => al _ a (hz' a)
  have q := matrix_linear_eq_lem_8448 _ _ s.e s.Λ s.u poly_prop_of_coeff_lem_4 _ _ _ H' H₂ H (x ∘ f) y s.y 16 (16 * (16 * C + 1)) ⟨h_step_hyp_49074, h_step_hyp_42882, normDef_18 s.finrankDef_12.sg v', fun z a o => by
      obtain ⟨b, r⟩ := mvpoly_poly_ideal_mem_lem_34 s.finrankDef_12.sg (N *ᵥ z)
      obtain ⟨κ, -, k⟩ := v' z b r
      obtain ⟨c', k'⟩ := p.val _ _ (ind N hN z a b o r)
      exact ⟨κ * c', by rw [k, k', smul_smul]; rfl⟩⟩ ⟨h_step_hyp_10258, h_step_hyp_63180, normDef_18 sg v₂, fun w a o => by
      obtain ⟨χ, -, k⟩ := h_step_hyp_63180.convex_measure_exists_lem_240 (w - z a) ((poly_prop_of_coeff_lem_4.ker.1 _).1 (by simpa using s.u.sub_mem o (hz' a)))
      have := k (z a)
      rw [add_sub_cancel, hy, smul_smul] at this
      exact ⟨_, this⟩⟩ ⟨ϑ, matrix_linear_eq_zero_of_norm_lem_2, ne, val⟩ (by
      have : H₂ = 16 • ((16 * C + 1) • H - H') := CanonicalHeights.P.CombinatoricsGraphNs4.ext fun z w => by
        obtain ⟨b, r⟩ := mvpoly_poly_ideal_mem_lem_34 sg (N'⁻¹ *ᵥ z)
        obtain ⟨b', r'⟩ := mvpoly_poly_ideal_mem_lem_34 sg (N'⁻¹ *ᵥ w)
        refine (hs₂ _ _ _ _ r r').trans ?_
        rw [(matrix_linear_prop_of_mvpoly_poly_lem_16 _ _ 0 _ _).1, h2, r, r', core_arithmetic_iff_lem_206, core_arithmetic_iff_lem_206, coreArithmeticDef_20, Nat.cast_ofNat]
      rw [this, smul_sub, mul_smul, add_sub_cancel]) P
  have r : coeff_sum_mem_lem_80 (ht ∘ x ∘ f) P = coeff_sum_mem_lem_80 (ht ∘ x) (f P) := by simp only [coeff_sum_mem_lem_80, Function.comp_apply, map_nsmul]
  rw [r] at q
  push_cast at q
  linarith

import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.SchemesCurves.TAbsIff32
import Proofs.MatrixLinear.SchemesCurvesNs80CombinatoricsGraphEq
import Proofs.ComplexAnalytic.SchemesCurvesNs136CoreArithmeticNs90
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open CategoryTheory AlgebraicGeometry ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module

theorem SchemesCurvesNs136.on {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 W) (z : Fin g → ℂ) : ∃ a, convex_measure_exists_lem_240 W a = z := by
  obtain ⟨a, b, h⟩ := SchemesCurvesNs80.combinatorics_graph_eq_lem_462 W h.2 z
  exact ⟨(a, b), h⟩

theorem SchemesCurvesNs136.ExpStruct28 {g h C C' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (sg : MatrixLinearNs1282 W) {ψ : MatrixLinearNs2280 g h} {y : MatrixLinearNs2280 h h} (p : CoreArithmeticNs930 Ω W C ψ) (q : CoreArithmeticNs930 W W C' y) :
    CoreArithmeticNs930 Ω W (C' * C) (y ∘ₗ ψ) := by
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := p
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := q
  refine ⟨M * N, fun a => by rw [← mulVec_mulVec, ← n1]; exact m1 _, fun a a' b b' i hb hb' => ?_⟩
  obtain ⟨c, hc⟩ := SchemesCurvesNs136.on sg (N *ᵥ convex_measure_exists_lem_240 Ω a)
  obtain ⟨c', hc'⟩ := SchemesCurvesNs136.on sg (N *ᵥ convex_measure_exists_lem_240 Ω a')
  have h1 := log_sum_prod_exists_lem c c' b b' (by rw [hc', hc, i, mulVec_smul]) (by rw [hb, hc, mulVec_mulVec]) (by rw [hb', hc', mulVec_mulVec])
  rw [Nat.cast_mul, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (polynomial_rings_not_lem_24 a a' c c' i hc hc') (Nat.cast_nonneg _))

theorem SchemesCurvesNs136.matrix_le_lem_74 (core_arithmetic_eq_lem_17394 : IsMatrixLinearLePred100) (g : ℕ) (h : 0 < g) : 2 * (8 * g) ≤ ack 5 g :=
  ((SchemesCurvesNs136.complex_analytic_ne_zero_lem_6 g _ rfl).trans (core_arithmetic_eq_lem_17394.2.2.1 0 g (g + 16) ((Nat.add_le_add_left (by norm_num) g).trans (core_arithmetic_eq_lem_17394.2.1 0 g)))).trans (core_arithmetic_eq_lem_17394.2.2.2.2.1 (0 + 1) (by norm_num) g h)

theorem SchemesCurvesNs136.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (hul : IsSubmoduleExistsPred72) {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {x : G → I → Q} (F : SchemesCurvesStruct258 e Λ u H ϑ x) {z : Fin g → ℂ} {a : G} (h : (z, a) ∈ u) :
    ∃ U : Submodule ℂ (Fin g → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ (∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U) ∧ ∀ n : ℕ, n ≠ 0 → ∀ l ∈ Λ, n • z - l ∈ U →
      ∀ p q, PolynomialRingsNs2168 (fun m : ℤ => x (m • n • a)) (p * q) → PolynomialRingsNs2168 (fun m : ℤ => x (m • n • a)) p ∨ PolynomialRingsNs2168 (fun m : ℤ => x (m • n • a)) q := by
  have hu := fun Γ => hul g G e Λ u F.base I H x Γ ⟨⟨ϑ, F.matrix_linear_eq_zero_of_norm_lem_2, F.ne, F.val⟩⟩
  obtain ⟨U, ⟨u1, core_arithmetic_eq_lem_20322⟩, IsMatrixLinearLePred76⟩ := SchemesCurvesNs136.IsMatrixLinearLePred76 (e := e) (ϑ := ϑ) {U | (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U} (by
    obtain ⟨U, N, n0, r, t⟩ := hu ⊤
    exact ⟨U, r, N, n0, (t z a h).2 (AddSubgroup.mem_top a)⟩)
  refine ⟨U, u1, core_arithmetic_eq_lem_20322, fun n n0 l hl hw p q hpq => ?_⟩
  have IsFinrankHasSumSumExistsPred : (n • z - l, n • a) ∈ u := by
    have := u.sub_mem (u.nsmul_mem h n) ((F.base.ker.1 l).2 hl)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, sub_zero] at this
  have v1 : ∀ p ∈ SchemesCurvesNs136.CoreArithmeticNs90 e ϑ U, PolynomialRingsNs2168 (fun m : ℤ => x (m • n • a)) p := fun p hp m c => by
    obtain ⟨c₀, hc⟩ := F.val (m • (n • z - l)) (m • n • a) (u.zsmul_mem IsFinrankHasSumSumExistsPred m)
    exact SchemesCurvesNs136.abs_le_of_sum_lem hc (F.ne _) (SchemesCurvesNs136.submodule_exists_of_mvpoly_poly_lem_2.1 hp _ (zsmul_mem hw m)) c
  obtain ⟨U', N, MatrixLinearNs996, r, t⟩ := hu (AddSubgroup.zmultiples (n • a))
  have v2 : ∀ p, PolynomialRingsNs2168 (fun m : ℤ => x (m • n • a)) p → p ∈ SchemesCurvesNs136.CoreArithmeticNs90 e ϑ U' := fun p hp => SchemesCurvesNs136.convexMeasureDef_24 F.matrix_linear_eq_zero_of_norm_lem_2.diff r fun v core_arithmetic_eq_lem_15176 k linear_recurrence_eq_lem_476 hk c => by
    obtain ⟨b, hb⟩ := F.base.tor v k linear_recurrence_eq_lem_476 hk
    obtain ⟨c₀, hc⟩ := F.val v b hb
    rw [hc, smul_smul]
    exact SchemesCurvesNs136.tac_step_34 x _ (x b) ((t v b hb).1 core_arithmetic_eq_lem_15176) (by rintro _ ⟨m, rfl⟩; exact hp m) _
  obtain ⟨l', hl', hw'⟩ := (t (n • z) (n • a) (u.nsmul_mem h n)).2 (AddSubgroup.mem_zmultiples _)
  have le := IsMatrixLinearLePred76 U' ⟨r, N * n, mul_ne_zero MatrixLinearNs996 n0, l', hl', by rw [mul_smul]; exact hw'⟩ fun p hp => v2 p (v1 p hp)
  exact (SchemesCurvesNs136.prime_eventually_lem F.matrix_linear_eq_zero_of_norm_lem_2.diff (le (v2 _ hpq))).imp (v1 p) (v1 q)

theorem schemes_curves_eq_lem_1354 (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (hul : CanonicalHeights.IsSubmoduleExistsPred72) (ind : CanonicalHeights.ComplexAnalyticStruct) (artin_galois_exists_lem_806 : CanonicalHeights.IsArtinGaloisExistsPred554) (rat : CanonicalHeights.MvpolyPolyAnalyticStruct4) (core_arithmetic_eq_lem_2512 : CanonicalHeights.IsSchemesCurvesExistsPred46) (fin : CanonicalHeights.IsMvpolyPolyMatrixEventuallyPred) (tendsto_eq_lem_400 : CanonicalHeights.IsMatrixLinearEqPred1916) (tor : CanonicalHeights.IsFinrankNcardAbsLePred8) (core_arithmetic_eq_lem_20880 : CanonicalHeights.IsSchemesCurvesLePred18) : CanonicalHeights.IsFinrankExistsPred6 := by
  intro convexMeasureDef_662 K _ A m c s T _ x τ ρ matrix_linear_nonempty_lem_12 matrixLinearDef_936 ψ hψ f C hf matrix_linear_le_lem_2338 P
  obtain ⟨Λ, u, H, ϑ, F, artin_galois_eq_lem_2998, -⟩ := core_arithmetic_eq_lem_2512 _ s.e s.W s.κ s.ε s.θ s.finrankDef_12 T x τ ρ matrix_linear_nonempty_lem_12
  obtain ⟨N₁, n1⟩ := hψ.1
  obtain ⟨z₀, h₀⟩ := s.emb.base.combinatorics_graph_eq_lem_462 (up A P)
  have matrix_linear_eventually_lem_124 : ∀ (ψ' : MatrixLinearNs2280 A.dim (8 * A.dim)) (f' : CanonicalHeights.CoreArithmeticNs1034 A →+ T) (N : Matrix _ _ ℂ), CoreArithmeticNs146 s ρ ψ' f' → (∀ a, convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem (ψ' a)) = N *ᵥ convex_measure_exists_lem_240 s.X.Ω (linear_recurrence_eq_of_computable_lem a)) →
      (N *ᵥ z₀, f' (up A P)) ∈ u := fun ψ' f' N i h => by
    obtain ⟨b, hb⟩ := SchemesCurvesNs136.on artin_galois_eq_lem_2998.sg (N *ᵥ z₀)
    rw [← hb]
    exact (artin_galois_eq_lem_2998.matrixLinearDef_1292 b _).2 (i N h z₀ _ b h₀ hb)
  obtain ⟨U, u1, ⟨k, linear_recurrence_eq_lem_476, l, hl, hk⟩, complex_analytic_eq_zero_of_mvpoly_poly_lem_12⟩ := SchemesCurvesNs136.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 hul F (matrix_linear_eventually_lem_124 ψ f N₁ hf n1)
  have matrix_linear_eq_lem_10958 : convex_measure_exists_lem_240 s.W '' CoreArithmeticNs1946 (8 * A.dim) = Λ := Set.ext fun z => ⟨by rintro ⟨b, hb, rfl⟩; exact (artin_galois_eq_lem_2998.polynomial_rings_ne_zero_of_matrix_abs_lem b).2 hb, fun h => by
    obtain ⟨b, rfl⟩ := SchemesCurvesNs136.on artin_galois_eq_lem_2998.sg z
    exact ⟨b, (artin_galois_eq_lem_2998.polynomial_rings_ne_zero_of_matrix_abs_lem b).1 h, rfl⟩⟩
  obtain ⟨n, C', y, N, n0, nb, IsMatrixSumEqPred2, h_step_hyp_43356, coreArithmeticDef_1844, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := tendsto_eq_lem_400 _ s.e s.W s.κ s.ε s.θ s.finrankDef_12 s.k s.fd.1
    (fun γ M M0 => (s.law γ M M0).imp fun _ h => ⟨h.1, h.2.1, trivial⟩) U (by rw [matrix_linear_eq_lem_10958]; exact u1)
  have val_fld_3842 : N *ᵥ l ∈ Λ := by
    obtain ⟨b, rfl⟩ := SchemesCurvesNs136.on artin_galois_eq_lem_2998.sg l
    have hb := (artin_galois_eq_lem_2998.polynomial_rings_ne_zero_of_matrix_abs_lem b).1 hl
    obtain ⟨a, rfl⟩ := SchemesCurvesNs286.T.schemes_curves_exists_lem_32 (x := b) one_ne_zero (by rw [one_smul]; exact hb)
    rw [← coreArithmeticDef_1844]
    exact (artin_galois_eq_lem_2998.polynomial_rings_ne_zero_of_matrix_abs_lem _).2 (SchemesCurvesNs286.T.schemes_curves_iff_lem_238.2 (h_step_hyp_43356 a (SchemesCurvesNs286.T.schemes_curves_iff_lem_238.1 hb)))
  have e2 : ∀ a, convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem ((y ∘ₗ ψ) a)) = (N * N₁) *ᵥ convex_measure_exists_lem_240 s.X.Ω (linear_recurrence_eq_of_computable_lem a) := fun a => by rw [← mulVec_mulVec, ← n1]; exact coreArithmeticDef_1844 _
  have h2 : y ∘ₗ ψ ∈ s.Hom := ⟨⟨_, e2⟩, fun a h => h_step_hyp_43356 _ (hψ.2 a h)⟩
  obtain ⟨G, hG⟩ := ind K A m c s T x τ ρ matrix_linear_nonempty_lem_12
  obtain ⟨f', i'⟩ : ∃ f', CoreArithmeticNs146 s ρ (y ∘ₗ ψ) f' := ⟨_, (hG _ h2).1⟩
  have a' := matrix_linear_eventually_lem_124 _ f' _ i' e2
  rw [← mulVec_mulVec] at a'
  generalize N₁ *ᵥ z₀ = z at a' hk complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  have polynomial_rings_eq_lem_4466 : IsOfFinAddOrder (f' (up A P)) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, Nat.pos_of_ne_zero linear_recurrence_eq_lem_476, F.base.ker.2 _ (by
    have q := linear_recurrence_eq_lem_486 _ hk
    rw [mulVec_sub, mulVec_smul] at q
    have := u.sub_mem (u.nsmul_mem a' k) ((F.base.ker.1 _).2 val_fld_3842)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, q, sub_zero] at this)⟩
  have g1 := Nat.pos_of_ne_zero matrixLinearDef_936
  have hB := tor convexMeasureDef_662 _ T _ s.k _ _ x _ _ (artin_galois_exists_lem_806 K A m c s T x τ ρ matrix_linear_nonempty_lem_12 matrixLinearDef_936) ((fin _ _ T s.e Λ u H ϑ x F).1 _ (SchemesCurvesNs136.matrix_le_lem_74 core_arithmetic_eq_lem_17394 _ g1))
  have ho := SchemesCurvesNs136.nat_deg_exists_lem (S := {a | ArtinGaloisNs2824 s.k (x a) ∧ IsOfFinAddOrder a}) (a := f' (up A P)) (fun j => ⟨by
    rw [← map_nsmul, ← map_nsmul]
    exact (rat K A m c s T x τ ρ matrix_linear_nonempty_lem_12 _ h2 f' _ i' (SchemesCurvesNs136.ExpStruct28 artin_galois_eq_lem_2998.sg matrix_linear_le_lem_2338 IsMatrixSumEqPred2) _).1, polynomial_rings_eq_lem_4466.nsmul⟩) hB
  have artin_galois_eq_lem_252 := Nat.mul_pos polynomial_rings_eq_lem_4466.addOrderOf_pos n0
  have h_eq_hyp_4356 := u.nsmul_mem a' (addOrderOf (f' (up A P)))
  rw [Prod.smul_mk, addOrderOf_nsmul_eq_zero] at h_eq_hyp_4356
  refine ⟨_, artin_galois_eq_lem_252, SchemesCurvesNs136.abelian_heights_le_lem_14 finrank_pos s.fd.2 ho nb (ack_le_ack (by norm_num : 7 ≤ 8) le_rfl) ((core_arithmetic_eq_lem_20880 _).1 g1).1, complex_analytic_eq_zero_of_mvpoly_poly_lem_12 _ artin_galois_eq_lem_252.ne' _ ((F.base.ker.1 _).1 h_eq_hyp_4356) ?_⟩
  rw [mul_smul, ← smul_sub, ← neg_sub]
  exact nsmul_mem (neg_mem (linear_recurrence_eq_lem_500 z)) _
end CanonicalHeights.P

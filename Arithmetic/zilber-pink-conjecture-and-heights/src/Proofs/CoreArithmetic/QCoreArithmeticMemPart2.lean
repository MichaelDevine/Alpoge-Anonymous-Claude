import Proofs.ArtinGalois.QArtinGaloisLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.Q
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs
open PureShimura.MatrixLinearNs832.P hiding convex_measure_le_lem_54
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324 matrix_eq_lem_362)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_eq_lem_2750 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2 core_arithmetic_le_lem_6248)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 ContainsSpecialLinear coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 IsMultiplicativeSpectrumPoint)
variable {D : PolynomialRingsNs280} {p d M N j e : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {g g' : T.G}
  {γ γ' : matrixLinearDef_768 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {E : CoreArithmeticNs1920 D.n ℂ} {c y y' : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n}
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs812 ArtinGaloisNs1938 ArtinGaloisNs2378 ZetaLSeriesNs44)

theorem core_arithmetic_mem_lem_84 (l : ConvexMeasureSitesNs m A) (a : g ∈ m.Γ) (h : m.MatrixLinearNs774 V A x x') : m.MatrixLinearNs774 V A (g • x) (g • x') := ⟨h.1.smul a, h.2.1.smul a, fun f r => by
  simpa only [artin_galois_eq_lem_146, inv_inv] using h.2.2 _ ((P.convex_measure_le_lem_54 l).artin_galois_exists_of_submodule_lem V (inv_mem a) r)⟩
theorem core_arithmetic_eq_lem_21866 (n : C.SchemesCurvesNs244 σ y y' u) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : C.SchemesCurvesNs244 σ (arithmeticAction γ y) y' fun N => u N * γ⁻¹.1 := ((matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ y y' u n).2.2.1 γ h).2
theorem artin_galois_ne_zero_lem_312 (h : IsArtinGaloisExistsPred334 v C y) : IsMultiplicativeSpectrumPoint v C N j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem core_arithmetic_eq_lem_24950 (γ γ' : matrixLinearDef_768 D.n) (y) : arithmeticAction (γ * γ') y = arithmeticAction γ (arithmeticAction γ' y) := by rw [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512, ← matrix_eq_lem_1324]; rfl
def CoreArithmeticNs1276 (C : D.LinearRecurrenceNs6) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (v : CoreArithmeticNs226 p) : Prop := ∀ N j A, N.Coprime p → IsMatrixLinearIffPred94 v o (3 * N) j A → m.SchemesCurvesNs856 v.V A →
  ArtinGaloisNs2378 v C (3 * N) j ∧ ∀ x x', IsMultiplicativeSpectrumPoint v C (3 * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.MatrixLinearNs774 v.V A (t • x) (t' • x')
structure PolynomialRingsNs1928 (C : D.LinearRecurrenceNs6) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (E : CoreArithmeticNs1920 D.n ℂ) (v : CoreArithmeticNs226 p) : Prop where
  is : Is o 1 C 3 m
  P : MatrixLinearNs342 D E
  i : CoreArithmeticNs4006 v E
  G : ArtinGaloisNs636 m v.V p
  core_arithmetic_ne_zero_lem_70 : 3 ∈ IsSumEqZeroPred4 D.n p
  mk' : MatrixLinearNs2044 C o m v
  abs_lt_lem_418 : CoreArithmeticNs1276 C o m v
  pt : ∀ x, IsArtinGaloisExistsPred334 v C (o.pr x) ↔ ∃ t : ℂˣ, m.ArtinGaloisNs1088 v.V (t • x)
  matrixLinearDef_900 : ∀ N j : ℕ, N.Coprime p → ∃ A, IsMatrixLinearIffPred94 v o (3 * N) j A ∧ ConvexMeasureSitesNs m A ∧ (j = 0 → N ∈ IsSumEqZeroPred4 D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
    ∀ (d : ℕ) η A', d.Coprime p → ArtinGaloisNs3002 D D d (o.mat η) → IsMatrixLinearIffPred94 v o (3 * N * d ^ 2) j A' → A' ≤ val_lt_lem_128 η A
theorem core_arithmetic_eventually_lem_74 (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (abs_lt_lem_418 : IsMvpolyPolyValIffPred2) (matrixLinearDef_900 : IsCoprimeExistsPred16) (mk : IsCoprimeIffPred) (is : Is o 1 C 3 m) :
    ∃ E, PolynomialRingsNs402 fun _ v => PolynomialRingsNs1928 C o m E v := let ⟨E, P, h⟩ := matrix_linear_iff_of_submodule_lem_24 tensor_liouville_eq_lem e2 MatrixLinearSizeNs D
  ⟨E, matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 h (prime_eq_lem_202 (card_prod_zmod_mem_lem D.n three_pos))) (abs_lt_lem_418 D C 3 T o m three_pos dvd_rfl is).2)
    (matrix_linear_eq_lem_9710 (matrixLinearDef_900 D C 3 T o m three_pos dvd_rfl is).2.1 (mk D C 3 T o m three_pos dvd_rfl is))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
def IsCoreArithmeticExistsPred328 (C : D.LinearRecurrenceNs6) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := σ (C.ζ 3) = C.ζ 3 ∧
  (∃ u, C.SchemesCurvesNs244 σ (o.pr x) (o.pr x) u) ∧ IsArtinGaloisExistsPred136 C o m x σ ∧ ∀ x' i, o.pr x' = o.pr x → T.ev x' (m.z i) = 1 → IsArtinGaloisExistsPred136 C o m x' σ
theorem val_lt_lem_18 (matrix_linear_le_lem_842 : CombinatoricsGraphNs520) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : CombinatoricsGraphNs560) (is : Is o 1 C 3 m) (r : m.WittSubspaceNs42 AlgebraicNumbers x) (cm : D.CombinatoricsGraphNs366 (o.pr x)) :
    (PolynomialRingsNs402 fun _ v => ∀ σ, IsCoeffExistsPred14 v.V 1 σ → IsCoreArithmeticExistsPred328 C o m x σ) ∧ ComplexAnalyticNs6 fun p v => ∀ σ, IsCoeffExistsPred14 v.V p σ → IsCoreArithmeticExistsPred328 C o m x σ := by
  obtain ⟨K, _, h_step_hyp_38882, fx⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_336 is r
  obtain ⟨K', _, fx'⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 D C _ 3 cm three_pos dvd_rfl
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K ⊔ K', σ a = a) → IsCoreArithmeticExistsPred328 C o m x σ := fun σ f => by
    have a := fx' σ fun a t => f a (le_sup_right (a := K) t)
    have b := fx σ fun a t => f a (le_sup_left (b := K') t)
    refine ⟨a.1, a.2.1, b x h_step_hyp_38882, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.matrix_linear_mem_lem_1776 l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ K)) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (h_step_hyp_38882 i)) (h_step_hyp_38882 l))
  exact ⟨matrix_linear_eq_of_prime_lem_28 (matrix_linear_le_lem_842.1 _ inferInstance) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (prime_eq_lem_160 (matrix_linear_le_lem_842.1 _ inferInstance)) (matrix_linear_eq_lem_5428 _)) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem mvpoly_poly_dvd_lem_36 (core_arithmetic_eq_lem_3584 : IsMatrixDetExistsPred54) (ev : PolynomialRingsNs1928 C o m E v) {s Φ I τ w A' z} (B : CoreArithmeticNs3758 m v.V (p ^ e) s g Φ x I τ) (W : ConvexMeasureNs1494 m v.V τ w) (F : IsCoeffExistsPred14 v.V (p ^ e) σ)
    (f : IsArtinGaloisExistsPred136 C o m x σ) (n₀ : ∃ u, C.SchemesCurvesNs244 σ (o.pr x) (o.pr x) u) (rc : CoreArithmeticNs286 v C (o.pr x) (p ^ e) (o.mat g) (3 * N) j) (k : N.Coprime p)
    (l : IsMatrixLinearIffPred94 v o (3 * N) j A) (L : ConvexMeasureSitesNs m A) (measurableDef_2 : m.SchemesCurvesNs856 v.V A) (le : A' ≤ A ⊓ val_lt_lem_128 g A) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (q : o.pr z = arithmeticAction γ y)
    (on : ArtinGaloisNs2186 m v.V w A' z) (pt : m.ArtinGaloisNs1088 v.V (s • g • z)) (polynomial_rings_eq_lem_3886 : PolynomialRingsNs1660 m v.V Φ A' z)
    (fr : ∀ f ∈ m.B v.V A, v.V.valuation (σ (T.ev z f) - T.ev z f ^ p ^ e) < 1) (n : C.SchemesCurvesNs244 σ y y' u) : ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
      IsMultiplicativeSpectrumPoint v C (3 * N) j (mvpoly_poly_eq_lem_4 (matrixMatrixDef_106 β.1 * o.mat g * matrixMatrixDef_106 γ.1) y) y' ∧ CoreArithmeticNs3388 v (3 * N) j (matrixMatrixDef_106 β.1 * o.mat g * matrixMatrixDef_106 γ.1) (matrixMatrixDef_106 (u (3 * N * p ^ j))) := by
  obtain ⟨u₀, n₀⟩ := n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem ev.G.1 k)) (pow_pos ev.G.1.pos j)
  have matrix_linear_mem_lem_1776 := Nat.mul_pos three_pos z0
  obtain ⟨y₂, tensorLiouvilleDef_56, n₂, c⟩ := (matrixLinearDef_1564 C).tot _ σ _ _ u₀ matrix_linear_mem_lem_1776 (Dvd.intro _ rfl) n₀ _ (artin_galois_iff_lem_260 z)
  obtain ⟨β, b, rfl, c'⟩ := core_arithmetic_exists_lem_518 n₂ (q ▸ core_arithmetic_eq_lem_21866 n h)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (artin_galois_mem_lem_1330 ev.P ev.i l) z x₂ tensorLiouvilleDef_56 n₂ c
  obtain ⟨t, cg⟩ := core_arithmetic_eq_lem_3584 T m v.V p ev.G e s g Φ x I τ σ Ψ A B F (artin_galois_prop_of_prime_coprime_lem ev.P ev.i ev.G.1 ev.mk' f n₀ k l L.2.1 a) L measurableDef_2 w A' z _ W le on
    pt polynomial_rings_eq_lem_3886 mv fr
  obtain ⟨b', r, r'⟩ := artin_galois_exists_lem_82 ev.is b
  refine ⟨β, b, ?_, ?_⟩
  · have := ((ev.abs_lt_lem_418 N j A k l measurableDef_2).2 (b' • g • z) (b' • x₂)).2 ⟨t, s', by simpa only [T.polynomialRingsDef_124] using core_arithmetic_mem_lem_84 L r cg⟩
    rwa [artin_galois_eq_lem_326 r' x₂, o.eqv, o.eqv, q, r', ← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512, ← core_arithmetic_eq_lem_9512] at this
  · have := matrix_linear_eq_lem_14044 ev.P ev.i γ h (matrix_linear_eq_lem_13402 ev.P ev.i (matrix_linear_mem_lem_992 ev.P ev.i β.1 (rc σ u₀ F n₀)) (matrix_eq_lem_1324 β.1 _ ▸ matrix_linear_eq_lem_7030 ev.P ev.i (matrix_eq_lem_450
      (core_arithmetic_dvd_lem_168 (c' _ z0) (matrix_dvd_lem_12 artin_galois_eq_lem_6518 (core_arithmetic_dvd_lem_168 (core_arithmetic_ne_zero_lem_468 n₂ _ _ matrix_linear_mem_lem_1776 (Dvd.intro_left _ rfl)) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) c)
        (matrix_eq_lem_450 (core_arithmetic_ne_zero_lem_468 n₀ _ _ matrix_linear_mem_lem_1776 (Dvd.intro_left _ rfl))))))))))
    rwa [← matrix_eq_lem_1324, Units.inv_mul_cancel_right] at this
theorem core_arithmetic_eq_lem_25210 {k : CoreArithmeticNs2402} (r : m.WittSubspaceNs42 k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic ((MatrixLinearNs2372.CurveReduction.artin_galois_iff_lem_806 (algebraMap k ℂ)).2 fun O h => m.matrix_linear_mem_lem_264 (T.ev x : T.R →+* ℂ) O
    (m.core_arithmetic_le_lem_2526 (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      ((MatrixLinearNs2372.CurveReduction.artin_galois_iff_lem_806 (algebraMap k ℂ)).1 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.artin_galois_mem_lem_254 f))
theorem witt_subspace_prop_lem_668 (h : m.ArtinGaloisNs1088 V x) {i} (u : V.valuation (T.ev x (m.z i)) = 1) : ∃ t : ℂˣ, m.ArtinGaloisNs1088 V (t • x) ∧
    ∀ l, T.ev (t • x) (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) :=
  ⟨(Units.mk0 (T.ev x (m.z i)) fun z => by simp [z] at u)⁻¹, core_arithmetic_eq_of_val_lem_8 h (by simp [u]), fun l => (m.matrix_linear_mem_lem_1776 l _ x).trans (by simp [div_eq_inv_mul])⟩
theorem schemes_curves_finite_of_mvpoly_poly_lem (inj : AbsStruct34) (matrix_linear_mem_lem_1216 : IsArtinGaloisExistsPred192) (polynomial_rings_eq_zero_lem_436 : IsArtinGaloisExistsPred36) (core_arithmetic_eq_lem_3584 : IsMatrixDetExistsPred54) (ev : PolynomialRingsNs1928 C o m E v) (r : m.WittSubspaceNs42 AlgebraicNumbers x) (pt : m.ArtinGaloisNs1088 v.V x)
    (fx : ∀ σ, IsCoeffExistsPred14 v.V 1 σ → IsCoreArithmeticExistsPred328 C o m x σ) (rc : CoreArithmeticNs286 v C (o.pr x) 1 1 (3 * N) j) (k : N.Coprime p) (l : IsMatrixLinearIffPred94 v o (3 * N) j A) (L : ConvexMeasureSitesNs m A)
    (measurableDef_2 : m.SchemesCurvesNs856 v.V A) : ArtinGaloisNs1938 v C N j := by
  intro K σ y u IsMvpolyPolyCoeffNeZeroPred polynomial_rings_eq_lem_5384 polynomial_rings_eq_lem_4404 n
  have F : IsCoeffExistsPred14 v.V 1 σ := fun a h al => by rw [pow_one]; exact polynomial_rings_eq_lem_5384 a h (al.tower_top K)
  obtain ⟨I, τ, c⟩ := (inj T m v.V p ev.G _).1 pt
  obtain ⟨w, W⟩ := matrix_linear_mem_lem_1216 T m v.V p ev.G x I τ c
  obtain ⟨z, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨t, h⟩ := (ev.pt z).1 polynomial_rings_eq_lem_4404
  obtain ⟨i, un⟩ := matrix_linear_eq_of_zmod_lem_140 h
  obtain ⟨t', h', q⟩ := witt_subspace_prop_lem_668 h un
  obtain ⟨g, a, on⟩ := polynomial_rings_eq_zero_lem_436 T m v.V p ev.G w W.1 A L.1 _ h'
  obtain ⟨γ, b, b'⟩ := (artin_galois_iff_lem_124 ev.is).1 a
  have rk : m.WittSubspaceNs42 K (g • t' • t • z) := fun l => by
    obtain ⟨_, ε, prodDef_104, -⟩ := ev.is.prodDef_104
    obtain ⟨s, prodDef_104⟩ := prodDef_104 (t • z)
    rw [← m.core_arithmetic_mem_lem_118 l g a, T.matrix_linear_eq_lem_3452, q, prodDef_104, prodDef_104, mul_div_mul_left _ _ fun z => by simp [prodDef_104, z] at un, ← Finset.prod_div_distrib, matrix_linear_ne_zero_lem_240, polynomial_rings_exists_lem_664]
    exact prod_mem fun _ _ => IsMvpolyPolyCoeffNeZeroPred _ _
  obtain ⟨β, d, sp, complex_analytic_eq_lem_432⟩ := mvpoly_poly_dvd_lem_36 core_arithmetic_eq_lem_3584 ev (witt_subspace_eq_lem_2848 inj ev.G c r) W (by simpa using F) (fx σ F).2.2.1 (fx σ F).2.1 (by simpa using rc) k l L measurableDef_2
    (le_inf le_rfl fun _ h => by simpa using h) b (by rw [artin_galois_eq_lem_326 b', polynomial_rings_exists_lem_664, polynomial_rings_exists_lem_664]) on (by simpa using on.1)
    ⟨1, one_mem _, by simp, fun i => by simpa using m.artin_galois_le_lem_568 L.2.1 (m.core_arithmetic_mem_lem_880 _ i)⟩
    (fun f h => by simpa using polynomial_rings_eq_lem_5384 _ (val_lt_lem_84 on.1.1 h) (core_arithmetic_eq_lem_25210 rk f)) n
  rw [map_one, mul_one, ← matrix_eq_lem_1324, ← Units.val_mul] at sp complex_analytic_eq_lem_432
  have := (artin_galois_iff_of_prime_lem ev.P ev.i ev.G.1 (Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem ev.G.1 k)) (core_arithmetic_ne_zero_lem_468 n)).1 (matrix_linear_eq_lem_13402 ev.P ev.i (matrix_linear_eq_lem_5786 ev.P ev.i
    (coprime_mem_lem_2 (((ev.abs_lt_lem_418 N j A k l measurableDef_2).1 _ _ (artin_galois_ne_zero_lem_312 polynomial_rings_eq_lem_4404)).2 _ (mul_mem d b) (core_arithmetic_eq_lem_4192 (β * γ) _ ▸ sp)))) complex_analytic_eq_lem_432)
  exact ⟨(core_arithmetic_iff_lem_420 (core_arithmetic_ne_zero_lem_468 n) (Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem ev.G.1 k)) (Dvd.intro_left _ rfl)).2 (matrix_eq_lem_450 (coprime_eq_lem_40 k (combinatorics_graph_eq_lem_1198
    (Dvd.intro_left _ rfl) this.1))), matrix_eq_lem_350 (n := D.n) ▸ (combinatorics_graph_iff_lem_384 ev.P ev.i).2 (((combinatorics_graph_iff_lem_384 ev.P ev.i).1 this.2).mvpoly_poly_eq_lem_14.convexMeasureDef_16 (by noncomm_ring))⟩
theorem matrix_eq_lem_2064 {S : WittSubspaceNs1120} (al : CoreArithmeticNs3762.IsPrimeExistsPred136 S) (D : PolynomialRingsNs280) :
    PolynomialRingsNs402 fun _ v => ∀ d α y, ArtinGaloisNs3002 D D d α → IsArtinGaloisExistsPred334 v (S.C D) y → IsArtinGaloisExistsPred334 v (S.C D) (mvpoly_poly_eq_lem_4 α y) :=
  (al D D).imp fun _ h => ⟨h.1, fun p a b V _ l => (h.2 p a b ⟨V, l⟩).2.1⟩
theorem core_arithmetic_eq_lem_16902 (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) : IsArtinGaloisEqPred2016 := by
  intro _ MatrixLinearSizeNs matrixDetMatrixDef_20 core_arithmetic_prop_of_prime_lem_8 mvpoly_poly_ideal_mem_lem_2 _ inj _ matrix_linear_mem_lem_1216 polynomial_rings_eq_zero_lem_436 core_arithmetic_eq_lem_3584 abs_lt_lem_418 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrix_linear_iff_lem_120 matrixLinearDef_900 mk rec abs_ne_zero_lem_140 mvpoly_poly_tot_deg_exists_lem_44 S al D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨T, o, m, is⟩ := tower matrixDetMatrixDef_20 (S.C D)
  obtain ⟨x, rfl, r⟩ := (abs_lt_lem_418 D _ 3 T o m three_pos dvd_rfl is).1 c (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1
  obtain ⟨E, ev⟩ := core_arithmetic_eventually_lem_74 tensor_liouville_eq_lem e2 MatrixLinearSizeNs abs_lt_lem_418 matrixLinearDef_900 mk is
  have h := matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 ev (prime_eq_lem_202 ((mvpoly_poly_ideal_mem_lem_2 T m m).2 x r))) (val_lt_lem_18 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 is r (matrix_linear_iff_lem_120 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 ⟨S⟩ matrix_linear_mem_of_mvpoly_poly_lem_134
  refine ⟨matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_9710 h r1) ?_, core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 r2 (mvpoly_poly_tot_deg_exists_lem_44 S al D _ 𝔱 3 T o m matrix_linear_mem_of_mvpoly_poly_lem_134 three_pos dvd_rfl is))
    (prime_eq_lem_160 (matrix_linear_eq_lem_9710 h (matrix_linear_eq_lem_9710 (abs_ne_zero_lem_140 D _ 3 T o m three_pos dvd_rfl is) (matrix_eq_lem_2064 al D))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, primeDef_258, -⟩ := ev.matrixLinearDef_900 M 0 (prime_coprime_exists_lem hp a)
    exact schemes_curves_finite_of_mvpoly_poly_lem inj matrix_linear_mem_lem_1216 polynomial_rings_eq_zero_lem_436 core_arithmetic_eq_lem_3584 ev r pt fx (rc _ (card_sum_le_lem_134 ev.core_arithmetic_ne_zero_lem_70 a)) (prime_coprime_exists_lem hp a) l L (core_arithmetic_prop_of_prime_lem_8 T m v.V p ev.G A L (primeDef_258 rfl a))
  rintro p v hp ⟨⟨rc, measurableDef_2⟩, ⟨⟨ev, pt⟩, fx⟩, abs_ne_zero_lem_140, IsMvpolyPolyCardExistsPred10⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.matrixLinearDef_900 M j k
  have mvpoly_poly_card_le_lem_30 := ev.abs_lt_lem_418 M j A k l (measurableDef_2 M j A k l)
  refine ⟨mvpoly_poly_card_le_lem_30.1, schemes_curves_finite_of_mvpoly_poly_lem inj matrix_linear_mem_lem_1216 polynomial_rings_eq_zero_lem_436 core_arithmetic_eq_lem_3584 ev r pt fx (rc _ j ((prime_coprime_exists_lem hp ev.core_arithmetic_ne_zero_lem_70).mul_left k)).1 k l L (measurableDef_2 M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have linear_recurrence_eq_lem_500 := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.matrixLinearDef_900 _ j linear_recurrence_eq_lem_500
  obtain ⟨t, t', cg⟩ := ((ev.abs_lt_lem_418 _ j A' linear_recurrence_eq_lem_500 l' (measurableDef_2 _ j A' linear_recurrence_eq_lem_500 l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (abs_ne_zero_lem_140 IsMvpolyPolyCardExistsPred10 d k' (.inr fun N => measurableDef_2 N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (mvpoly_poly_card_le_lem_30.2 _ _).2 ⟨t, t', T.polynomialRingsDef_124 η t z ▸ T.polynomialRingsDef_124 η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [artin_galois_eq_lem_146, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.val_exists_lem_148.2 ⟨fun a q => by
    rw [← artin_galois_exists_lem_764, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, artin_galois_exists_lem_764,
      (m.val_exists_lem_148.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.val_exists_lem_148.1 ((iso.1 _).1 ((artin_galois_eq_lem_12 η f).symm ▸ val_iff_lem_46 bot_le h))).2⟩)
theorem sum_le_lem_1456 {w A'} (le : A' ≤ A) (h : ArtinGaloisNs2186 m V w A' x) : ArtinGaloisNs2186 m V w A x := ⟨h.1, fun f r => h.2 f (val_iff_lem_46 le r)⟩
theorem core_arithmetic_exists_lem_1038 (polynomial_rings_eq_zero_lem_436 : IsArtinGaloisExistsPred36) (G : ArtinGaloisNs636 m V p) {w} (W : m.PolynomialRingsNs106 V w) (op : A ∈ T.Op) (pt : m.ArtinGaloisNs1088 V x) :
    ∃ g ∈ m.Γ, ∀ A' ∈ T.Op, ∃ η ∈ A, ArtinGaloisNs2186 m V w A' ((η * g) • x) := by
  by_contra! h
  haveI := m.artin_galois_eq_lem_8906 op
  choose B mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun q : m.IsSubmoduleCardProdLePred A => h _ (inv_mem q.out.2)
  obtain ⟨g, a, on⟩ := polynomial_rings_eq_zero_lem_436 T m V p G w W _ (m.artin_galois_mem_lem_10 B mvpoly_poly_eq_lem_1986) x pt
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨g, a⟩⁻¹
  exact polynomial_rings_eq_lem_4406 (⟨g, a⟩⁻¹ : m.Γ) t.1.1 t.2 (by simpa [e] using sum_le_lem_1456 (inf_le_right.trans (iInf_le B _)) on)
theorem core_arithmetic_eq_lem_25802 (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) : IsArtinGaloisEqPred740 := by
  rintro _ MatrixLinearSizeNs _ _ _ _ polynomial_rings_eq_zero_lem_436 core_arithmetic_eq_lem_3584 abs_lt_lem_418 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrix_linear_iff_lem_120 matrixLinearDef_900 mk rec mvpoly_poly_tot_deg_exists_lem_44 S al D c 𝔱 _ T o m matrix_linear_mem_of_mvpoly_poly_lem_134 M0 LinearRecurrenceNs110 is rfl
  obtain ⟨x₀, rfl, r⟩ := (abs_lt_lem_418 D _ 3 T o m M0 LinearRecurrenceNs110 is).1 c (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1
  obtain ⟨E, ev⟩ := core_arithmetic_eventually_lem_74 tensor_liouville_eq_lem e2 MatrixLinearSizeNs abs_lt_lem_418 matrixLinearDef_900 mk is
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (rec D (S.C D) _ 𝔱 ⟨S⟩ matrix_linear_mem_of_mvpoly_poly_lem_134).1.2 (mvpoly_poly_tot_deg_exists_lem_44 S al D _ 𝔱 3 T o m matrix_linear_mem_of_mvpoly_poly_lem_134 M0 LinearRecurrenceNs110 is))
    (core_arithmetic_eq_lem_14050 (prime_eq_lem_160 ev) (val_lt_lem_18 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 is r (matrix_linear_iff_lem_120 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1).2)) ?_
  rintro p v hp ⟨⟨rc, measurableDef_2⟩, ev, fx⟩ s δ Φ x I τ w y ty polynomialRingsDef_452 matrix_linear_mem_lem_1776 B W pt h
  have op := (T.up _ m.op.1).2.1 _ (core_arithmetic_le_lem_1346 m.op.1 δ)
  obtain ⟨g, a, k⟩ := core_arithmetic_exists_lem_1038 polynomial_rings_eq_zero_lem_436 ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.matrix_linear_eq_lem_3452 η, (m.val_exists_lem_148.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.matrixLinearDef_900 M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (core_arithmetic_le_lem_1346 L.1 δ))
  have le : A ⊓ val_lt_lem_128 δ A ≤ m.Γ ⊓ val_lt_lem_128 δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, matrix_linear_eq_lem_9940⟩ := h _ (mul_mem b.1 a) (sum_le_lem_1456 le on)
  obtain ⟨γ, d, d'⟩ := (artin_galois_iff_lem_124 is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (artin_galois_iff_lem_124 is (g := δ * η * δ⁻¹)).1 b.2
  have F' : IsCoeffExistsPred14 v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, complex_analytic_eq_lem_432⟩ := mvpoly_poly_dvd_lem_36 (e := 1) core_arithmetic_eq_lem_3584 ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ polynomialRingsDef_452 matrix_linear_mem_lem_1776) (polynomialRingsDef_452 ▸ (fx σ F').2.1)
    (by simpa [polynomialRingsDef_452] using (rc _ j ((prime_coprime_exists_lem hp ev.core_arithmetic_ne_zero_lem_70).mul_left c)).2 _ ty) c l L (measurableDef_2 M j A c l) le_rfl d (artin_galois_eq_lem_326 d' y) on p1
    ⟨ε, val_iff_lem_46 le e1, e2, fun i => val_iff_lem_46 le (matrix_linear_eq_lem_9940 i)⟩ (fun f h => by simpa using F _ (val_lt_lem_84 on.1.1 h)) n
  rw [show matrixMatrixDef_106 β.1 * o.mat δ * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, matrix_eq_lem_1324, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp complex_analytic_eq_lem_432
  exact ⟨_, mul_mem q f, by rwa [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512], (artin_galois_iff_of_prime_lem ev.P ev.i hp (Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem hp c)) (core_arithmetic_ne_zero_lem_468 n)).1 complex_analytic_eq_lem_432⟩

end PureShimura.MatrixLinearNs832.Q

import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart10
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8
import Proofs.SchemesCurves.CoreArithmeticNs2522Tor
import Proofs.CoreArithmetic.ArtinGaloisNs2628FinrankNeZero

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Filter Topology

variable {g m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {σ : RingAut ℂ}

theorem schemes_curves_prop_lem_368 (s : MatrixLinearNs1282 Ω) {a a'} {d : ℂ} (h : ∀ b, σ (suppCoeffDef m Ω a b) = d * suppCoeffDef m Ω a' b) :
    IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 m Ω) σ (convex_measure_exists_lem_240 Ω a) (convex_measure_exists_lem_240 Ω a') := by
  simp only [s.complex_analytic_eq_lem_190, Pi.smul_apply, smul_eq_mul, map_mul] at h
  exact ⟨_, funext fun b => ((eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _))).2 (h b)).trans (by
    rw [← mul_assoc d, ← mul_assoc]
    rfl)⟩

theorem schemes_curves_prop_lem_764 {k : ℕ} (k₀ : k ≠ 0) {z w} (h : IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 (4 * k) Ω) σ z w) :
    IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 4 Ω) σ (k • z) (k • w) := by
  have lt (a : Fin 4) : k * a < 4 * k := by nlinarith [a.2, k₀.bot_lt]
  have sub (b : MatrixLinearNs1568 (Fin g) 4) : ∃ b', ∀ z, abelianHeightsDef_556 4 Ω (k • z) b = abelianHeightsDef_556 (4 * k) Ω z b' := by
    refine ⟨(fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩), fun z => ?_⟩
    rw [abelianHeightsDef_556, abelianHeightsDef_556, show IsConvexMeasureExistsPred2 (m := 4 * k) _ = IsConvexMeasureExistsPred2 b by ext <;> simp only [IsConvexMeasureExistsPred2] <;> push_cast <;> field_simp,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, Nat.cast_mul, mul_assoc]
  refine h.imp fun c hc => funext fun b => ?_
  obtain ⟨b', e⟩ := sub b
  rw [Pi.smul_apply, e, e]
  exact congrFun hc b'

theorem schemes_curves_eq_lem_686 {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 (Fin g) → AlgebraicNumbers} (h : PolynomialRingsNs1700 2 E θ) {U : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)} (m₀ : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → U a - a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) {a b} (ha : m • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) (hb : m • b ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) :
    E (IsMatrixSumEqPred2 (U a) (U b)) = E (IsMatrixSumEqPred2 a b) := by
  have key {a} (ha : m • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g)) : ∃ y ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, U a = a + (2 * m) • y := by
    obtain ⟨b, rfl⟩ := core_arithmetic_exists_lem_780 (m := 2 * m) (by positivity) a
    exact ⟨_, hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha),
      by rw [smul_sub, add_sub_cancel, map_nsmul]⟩
  obtain ⟨x, hx, p⟩ := key ha
  obtain ⟨y, hy, q⟩ := key hb
  obtain ⟨r, -, e₁, -⟩ := CoreArithmeticNs2794.core_arithmetic_eq_lem_23332 ha hy
  obtain ⟨s, -, e₂, -⟩ := CoreArithmeticNs2794.core_arithmetic_eq_lem_23332 hx hb
  obtain ⟨t, -, e₃, -⟩ := CoreArithmeticNs2794.core_arithmetic_eq_lem_23332 hx hy
  rw [p, q, ← mul_one (E (IsMatrixSumEqPred2 a b)), ← core_arithmetic_eq_lem_23210 h (r + s + 2 * m ^ 2 * t), ← h.add]
  congr 1
  simp only [PolynomialRingsNs458.polynomial_rings_eq_lem_4414, map_add, map_nsmul, LinearMap.smul_apply, LinearMap.add_apply] at e₁ e₂ e₃ ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ ⊢
  push_cast
  linear_combination 2 * e₁ + 2 * e₂ + 4 * m ^ 2 * e₃

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e} {hσ : ∀ z ∈ K, σ (e z) = e z}

open CategoryTheory in
theorem schemes_curves_exists_lem_66 (t : SchemesCurvesNs116 A Ω j) {n : ℕ} {a'} (h : j (n • a') = 0) : ∃ a, j (n • a) = 0 ∧ val_lt_lem_128 A hσ (j a) = j a' := by
  obtain ⟨a, ha⟩ := t.combinatorics_graph_eq_lem_462 (val_lt_lem_128 A (σ := σ.symm) (fun z m => σ.symm_apply_eq.2 (hσ z m).symm) (j a'))
  refine ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, h, map_zero], ?_⟩
  rw [ha]
  refine SchemesCurvesNs36.ArtinGaloisNs1088.ext ?_
  change SchemesCurvesNs36.specMap (σ : ℂ →+* ℂ) ≫ SchemesCurvesNs36.specMap (σ.symm : ℂ →+* ℂ) ≫ (j a').artinGaloisDef_16 = _
  rw [← Category.assoc, ← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp]
  simp

theorem schemes_curves_prop_lem_1562 (t : SchemesCurvesNs116 A Ω j) (h : ∀ (n : ℕ) a a', n ≠ 0 → j (n • a) = 0 → val_lt_lem_128 A hσ (j a) = j a' →
    IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 4 Ω) σ (convex_measure_exists_lem_240 Ω a) (convex_measure_exists_lem_240 Ω a')) {a a'} (p : val_lt_lem_128 A hσ (j a) = j a') :
    IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 4 Ω) σ (convex_measure_exists_lem_240 Ω a) (convex_measure_exists_lem_240 Ω a') := by
  have s := t.sg
  obtain ⟨Λ, -, idealDef_134⟩ := witt_subspace_iff_lem_84 s
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  obtain ⟨q, hq⟩ := t.IsCombinatoricsGraphNePred hσ (P a')
  have key : ∀ i l, q (P a') i * abelianHeightsDef_556 4 Ω (P a') l = q (P a') l * abelianHeightsDef_556 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (idealDef_134.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (abs_eq_lem_938 a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨⟨n, v, n₀, r⟩, _, w⟩ => ?_)
    obtain ⟨k, k₀, hk⟩ := t.ker.2
    obtain ⟨b₀, z, y⟩ := schemes_curves_exists_lem_66 (hσ := hσ) t (n := k * n) (a' := b) (by
      rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, r, hk _ (abs_iff_lem_32.2 ⟨v, rfl⟩)])
    obtain ⟨d, hd⟩ := w _ _ y (by rw [hP])
    obtain ⟨c, hc⟩ := h _ _ _ (mul_ne_zero k₀ n₀) z y
    have d0 : d ≠ 0 := fun z => (schemes_curves_eq_lem_2880 (witt_subspace_eq_lem_3548 s) σ).ne b₀ (by rw [hd, z, zero_smul])
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun hc i
    simp only [s.complex_analytic_eq_lem_190, map_mul, e2, Pi.smul_apply, smul_eq_mul] at e1
    refine mul_left_cancel₀ d0 ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← e1, ← e1, hP]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (s.abelian_heights_ne_zero_lem_360 (m := 4) (by decide) four_ne_zero a')
  refine schemes_curves_prop_lem_368 s (d := d * q (P a') l / suppCoeffDef 4 Ω a' l) fun i => ?_
  rw [congrFun hd i, div_mul_eq_mul_div, eq_div_iff hl, s.complex_analytic_eq_lem_190, ← hP]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, mul_left_comm (q _ i), key, mul_left_comm _ (q _ l), ← mul_assoc]

theorem schemes_curves_eq_lem_1516 [NumberField K] (t : SchemesCurvesNs116 A Ω j) (principal : ∀ l, j (polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0) {M : ℕ} (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M)
    (root : σ (ex (1 / 8)) = ex (1 / 8)) (fixed : ∀ P, (4 * M ^ 2) • P = 0 → val_lt_lem_128 A hσ P = P) :
    (∀ b : MatrixLinearNs1568 (Fin g) M, σ (coreArithmeticDef_2526 b) = coreArithmeticDef_2526 b) ∧
      ∀ a a', val_lt_lem_128 A hσ (j a) = j a' → IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 M Ω) σ (convex_measure_exists_lem_240 Ω a) (convex_measure_exists_lem_240 Ω a') := by
  have s := t.sg
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨_, _, X, π, abs_lt_lem_418, rfl, hπ⟩ := schemes_curves_exists_of_matrix_lem_2 t hε
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_5200 e hσ
  have inj := SchemesCurvesNs36.inj_prop_lem_106 A (i := algebraMap K AlgebraicNumbers) e rfl
  have ker (a) : j a = 0 ↔ a ∈ CoreArithmeticNs1946 g := ⟨fun h => t.ker.1 h, fun h => (abs_iff_lem_32.1 h).elim fun l q => q ▸ principal l⟩
  have act (Q : SchemesCurvesNs36.CoreArithmeticNs1034 A) : val_lt_lem_128 A hσ (SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl Q) = SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl (γ • Q) :=
    (SchemesCurvesNs450.schemes_curves_eq_lem_1958 rfl _ _ (artin_galois_eq_lem_5448 hσ) Q).trans (SchemesCurvesNs450.schemes_curves_eq_lem_1958 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * M ^ 2) (Q : SchemesCurvesNs36.CoreArithmeticNs1034 A) (h : n • Q = 0) : γ • Q = Q := inj ((act Q).symm.trans
    (fixed _ (d.elim fun c q => by rw [← map_nsmul, q, mul_nsmul, h, nsmul_zero, map_zero])))
  have zero (a) (h : a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) : π (1 • a) = 0 := inj (by rw [one_smul, hπ, map_zero, ker, schemes_curves_iff_lem_238]; exact h)
  obtain ⟨c, θ, finrankDef_12, law⟩ := (abs_lt_lem_418.subsetEqualIndicator one_ne_zero zero).schemes_curves_eq_lem_2
  replace law := law γ (abs_lt_lem_418.mvpoly_poly_le_of_submodule_lem one_ne_zero zero (e.injective (by rw [← hγ, hε]; simpa using root))
    (fix ((h_dvd_hyp_98.trans (dvd_pow_self M two_ne_zero)).mul_left 4)))
  have matrixDef_210 := X.IsIntegralExistsPred.matrixDef_210 2 le_rfl
  have up {m n : ℕ} {a : PolynomialRingsStruct384 (Fin g)} (d : m ∣ n) (h : m • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) : n • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one {N : ℕ} {U : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)} (u : ∀ a, (4 * M ^ 2 * N) • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → Unit →
      γ • π a = π (U a)) (a) (h : (4 * M ^ 2) • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) : U a - a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := abs_lt_lem_418.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← u a (up (dvd_mul_right _ _) h) (),
      fix dvd_rfl _ (by rw [← map_nsmul, ← zero _ h, one_smul]), sub_self])
  have c₀ : c ≠ 0 := (sum_exists_lem_110 finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have mem (a) : convex_measure_exists_lem_240 X.Ω a ∈ matrixMatrixDef_12 X.Ω ↔ j a = 0 := by
    rw [ker, abs_iff_lem_32]
    exact ⟨fun ⟨l, q⟩ => ⟨_, P.injective (by rw [hP, ← q]; exact (schemes_curves_eq_of_matrix_lem_46 _ l).symm)⟩,
      fun ⟨l, q⟩ => ⟨Sum.elim l.1 l.2, q ▸ (schemes_curves_eq_of_matrix_lem_46 _ _).symm⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {a} (h : j (n • a) = 0) : ∃ b, linear_recurrence_eq_of_computable_lem b = a := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158
    ((abs_iff_lem_32.1 ((ker _).1 h)).elim fun l q => ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n a).trans q⟩)
  have val (m a b) : suppCoeffDef m X.Ω (linear_recurrence_eq_of_computable_lem a) b = c * e (polynomialRingsDef_1212 m ε θ a b) := by
    rw [← SchemesCurvesNs448.witt_subspace_eq_lem_2528, PolynomialRingsNs410.polynomialRingsDef_1212, PolynomialRingsNs410.polynomialRingsDef_1212, map_mul, finrankDef_12.ex, finrankDef_12.mvpolyPolyDef_720, mul_left_comm]
  have tor {m : ℕ} (h : Even m) (m₀ : m ≠ 0) : WittSubspaceNs24 e (matrixMatrixDef_12 X.Ω) (abelianHeightsDef_556 m X.Ω) :=
    have k := core_arithmetic_eq_lem_1250 s h m₀
    ⟨k.1, k.2, k.4, k.3, k.5, fun z n n₀ q => by
      obtain ⟨a, rfl⟩ := P.surjective z
      rw [← map_nsmul, hP, mem] at q
      obtain ⟨a, rfl⟩ := rat n₀ q
      exact ⟨_ * c, polynomialRingsDef_1212 m ε θ a, hP ▸ ((eq_inv_smul_iff₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _)).2 (s.complex_analytic_eq_lem_190 m (linear_recurrence_eq_of_computable_lem a)).symm).trans
        (funext fun b => by rw [Pi.smul_apply, val]; exact (mul_assoc _ _ _).symm)⟩⟩
  have fin {m : ℕ} (h : Even m) (d : m ∣ M) (n : ℕ) (a a') (n₀ : n ≠ 0) (q : j (n • a) = 0)
      (p : val_lt_lem_128 A hσ (j a) = j a') : IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 m X.Ω) σ (convex_measure_exists_lem_240 X.Ω a) (convex_measure_exists_lem_240 X.Ω a') := by
    have m₀ := ne_zero_of_dvd_ne_zero M₀ d
    obtain ⟨a, rfl⟩ := rat n₀ q
    replace q := up (dvd_mul_left n (4 * M ^ 2)) (schemes_curves_iff_lem_218.1 ((ker _).1 q))
    obtain ⟨U, ⟨-, u₁⟩, tensorLiouvilleDef_56⟩ := law (4 * M ^ 2 * n) (by positivity)
    refine (schemes_curves_iff_lem_46 (tor h m₀) (schemes_curves_prop_lem_368 s (a' := linear_recurrence_eq_of_computable_lem (U a)) (d := σ c / c) fun b => ?_)).2 (by
      rw [← hP, ← map_sub, hP, mem, map_sub, ← p, ← hπ, ← hπ, act]
      exact sub_eq_zero.2 (congrArg _ (tensorLiouvilleDef_56 a q ()).symm))
    obtain ⟨y, y₁, y₂, y₃⟩ := core_arithmetic_exists_lem_420 matrixDef_210 m₀ (fun x k => one tensorLiouvilleDef_56 x
      (up (mul_dvd_mul (by decide) (pow_dvd_pow_of_dvd d 2)) k)) (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 m₀ b)
    have artin_galois_exists_lem_488 := up ((d.trans (dvd_pow_self M two_ne_zero)).mul_left 4 |>.mul_right n) (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 m₀ b)
    have matrix_linear_prop_lem_860 : (4 * M ^ 2 * n) • m • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := by rw [smul_comm]; exact nsmul_mem q m
    have combinatorics_graph_eq_lem_5482 := (polynomial_rings_eq_lem_4538 s one_ne_zero).convex_measure_exists_lem_240 (m • U a + polynomialRingsDef_1072 b) y y₁
    beta_reduce at combinatorics_graph_eq_lem_5482
    rw [finrankDef_12.mvpolyPolyDef_720, finrankDef_12.mvpolyPolyDef_720, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at combinatorics_graph_eq_lem_5482
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, polynomialRingsDef_1212, polynomialRingsDef_1212, map_mul γ.1,
      (u₁ _ artin_galois_exists_lem_488).2 _ matrix_linear_prop_lem_860, (u₁ _ (by rw [smul_add]; exact add_mem matrix_linear_prop_lem_860 artin_galois_exists_lem_488)).1, map_add, map_nsmul, y₂, ← add_assoc, combinatorics_graph_eq_lem_5482,
      ← mul_assoc, ← matrixDef_210.add, ← mul_one (ε (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) _)), ← y₃, ← matrixDef_210.add]
    congr 4
    simp only [IsMatrixSumEqPred2, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (m • U a).1,
      dotProduct_comm (m • U a).2]
    ring
  have ev : Even M := even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)
  refine ⟨fun b => ?_, fun a a' p => ?_⟩
  · have := NeZero.mk M₀
    obtain ⟨U, ⟨-, u₁⟩, tensorLiouvilleDef_56⟩ := law (4 * M ^ 2 * 1) (by positivity)
    have d : M ∣ 4 * M ^ 2 * 1 := ⟨4 * M, by ring⟩
    rw [show coreArithmeticDef_2526 b = e (ε (IsMatrixSumEqPred2 (polynomialRingsDef_1072 (b.1, 0)) (polynomialRingsDef_1072 (0, b.2)))) by
      simp [hε, coreArithmeticDef_2526, IsMatrixSumEqPred2, polynomialRingsDef_1072, IsConvexMeasureExistsPred2, artinGaloisDef_132, dotProduct], hγ, (u₁ _ (up d (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 M₀ _))).2 _
      (up d (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 M₀ _)), schemes_curves_eq_lem_686 matrixDef_210 M₀ (fun x k => one tensorLiouvilleDef_56 x (up ⟨2, by ring⟩ k)) (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 M₀ _)
      (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 M₀ _)]
  obtain ⟨φ, hφ⟩ : ∃ φ, IsSchemesCurvesPropPred98 (Λ := matrixMatrixDef_12 X.Ω) (abelianHeightsDef_556 M X.Ω) σ φ := by
    refine CoreArithmeticNs896.polynomial_rings_prop_lem_266 (tor ev M₀) hγ (fun z n n₀ q => ?_) fun w w' n n₀ q q' => ?_
    · obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', ha⟩ := t.combinatorics_graph_eq_lem_462 (val_lt_lem_128 A hσ (j a))
      rw [← map_nsmul, hP, mem] at q
      exact ⟨_, hP ▸ fin ev dvd_rfl n _ _ n₀ q ha.symm⟩
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    rw [← map_nsmul, hP, mem] at q q'
    obtain ⟨a, ha, ha'⟩ := schemes_curves_exists_lem_66 (hσ := hσ) t q
    obtain ⟨b, hb, hb'⟩ := schemes_curves_exists_lem_66 (hσ := hσ) t q'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨fin ev dvd_rfl n _ _ n₀ ha ha', fin ev dvd_rfl n _ _ n₀ hb hb', fin ev dvd_rfl n _ _ n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩
  have four := schemes_curves_prop_lem_1562 t (fin (by decide) (.trans (by decide) h_dvd_hyp_98)) p
  obtain ⟨k, rfl⟩ := (show 4 ∣ 8 by decide).trans h_dvd_hyp_98
  have k₀ := right_ne_zero_of_mul M₀
  obtain ⟨z, hz⟩ : ∃ z, k • z = convex_measure_exists_lem_240 X.Ω a :=
    ⟨(k : ℂ)⁻¹ • _, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀)]⟩
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (φ z)
  rw [← hz] at four ⊢
  refine hφ _ _ ?_
  rw [QuotientAddGroup.mk_nsmul, map_nsmul, ← hw, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem]
  exact (schemes_curves_iff_lem_46 (tor (by decide) four_ne_zero) (schemes_curves_prop_lem_764 k₀ (hφ _ _ hw.symm))).1 four

end CoreArithmeticNs2522

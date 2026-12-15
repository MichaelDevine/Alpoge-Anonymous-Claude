import Proofs.PolynomialRings.PolynomialRingsNs1812CoreArithmeticLt
import Proofs.MatrixLinear.ArtinGaloisNs2478MatrixSumEq

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.MatrixLinearNs826.PolynomialRingsNs1812
open Matrix Complex Filter Topology Set Pointwise
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 matrix_linear_le_lem_14)
variable {D : PolynomialRingsNs280} {r j : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {f : IsMatrixDetPrimeExistsPred2 D} {p : IsPolynomialRingsEqPred490 D.n ℝ}

theorem core_arithmetic_mem_of_norm_lem_6 (h : D.ComplexAnalyticNs154 f) (m : ∀ i, (θ · i) ∈ D.IsNormAbsExistsPred8) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖θ x‖) ^ j) :
    f ∈ D.IsNormAbsExistsPred8 := by
  choose B n e using fun i => (m i).2
  refine ⟨h, C * (1 + ∑ i, |B i|) ^ j, (∑ i, n i) * j, fun x hx => (b x hx).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add (one_le_pow₀ (matrix_linear_le_lem_14 x))
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (e i x hx).trans (mul_le_mul ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) (pow_le_pow_right₀ (matrix_linear_le_lem_14 x)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)))) j) c0
theorem IsCombinatoricsGraphIffPred16 {r₀ l : ℝ} {𝒜 : Set (CoreArithmeticNs1920 D.n ℚ)} (abelianHeightsDef_526 : 0 < r₀) (l1 : 1 < l)
    (IsNormLePred22 : ∀ r ≥ r₀, matrixLinearDef_486 D p (l * r) ⊆ ⋃ a ∈ 𝒜, (submoduleMatrixMatrixDef_2 a).mulVec '' matrixLinearDef_486 D p r) :
    ∀ y ∈ D.X, ∀ᶠ m : ℕ in atTop, ∃ w ∈ 𝒜 ^ m, ∃ x ∈ matrixLinearDef_486 D p r₀, submoduleMatrixMatrixDef_2 w *ᵥ x = y := by
  have k : ∀ m : ℕ, ∀ y ∈ matrixLinearDef_486 D p (l ^ m * r₀), ∃ w ∈ 𝒜 ^ m, ∃ x ∈ matrixLinearDef_486 D p r₀, submoduleMatrixMatrixDef_2 w *ᵥ x = y := fun m => by
    induction m with
    | zero => exact fun y h => ⟨1, by simp, y, by simpa using h, by rw [L.matrix_eq_lem_870, one_mulVec]⟩
    | succ m ih =>
      intro y h
      rw [pow_succ', mul_assoc] at h
      obtain ⟨a, q, x, h', rfl⟩ := mem_iUnion₂.1 (IsNormLePred22 _ (le_mul_of_one_le_left abelianHeightsDef_526.le (one_le_pow₀ l1.le)) h)
      obtain ⟨w, s, x, t, rfl⟩ := ih x h'
      exact ⟨a * w, pow_succ' 𝒜 m ▸ Set.mul_mem_mul q s, x, t, by rw [L.matrix_eq_lem_2850, mulVec_mulVec]⟩
  exact fun y hy => (((tendsto_pow_atTop_atTop_of_one_lt l1).atTop_mul_const abelianHeightsDef_526).eventually_gt_atTop _).mono
    fun m h => k m y ⟨hy, h⟩
theorem abs_mem_lem_288 {S : Set (CoreArithmeticNs1920 D.n ℚ)} (o : PolynomialRingsNs2040 D 1) (h : ∀ a ∈ S, PolynomialRingsNs2040 D a) (m : ℕ) : ∀ w ∈ S ^ m, PolynomialRingsNs2040 D w := by
  induction m with
  | zero => exact fun w q => (Set.mem_one.1 (pow_zero S ▸ q)).symm ▸ o
  | succ m ih =>
    rw [pow_succ]
    rintro _ ⟨a, s, b, t, rfl⟩
    exact ArtinGaloisNs2478.core_arithmetic_eq_lem_18252 (ih a s) (h b t)

theorem matrixDef_140 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (det_deriv_eq_lem_6 : IsBijIffPred) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) (schemes_curves_eq_zero_of_diff_on_diff_lem : IsDiffAnalyticSubmoduleNeZeroPred) (rk : IsMvpolyPolyExistsPred36) (mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372) (poly_prop_of_coeff_lem_4 : IsMatrixLinearExistsPred546) (polynomial_rings_eq_lem_4406 : IsCompactNormIffPred) (abs_subset_lem : F.IsAbsMemPred16)
    (el : IsAbsExistsPred82) (polynomial_rings_eq_lem_3886 : IsComplexAnalyticEventuallyPred4) (e1 : IsComplexAnalyticExistsPred4) : IsComplexAnalyticEventuallyPred8 := by
  intro D K k r θ B ι _ j f 𝒢 Q hf g1 g2 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  obtain ⟨p, -, hp⟩ := closure_nonempty_iff.1 ⟨_, (abs_subset_lem D).2.2 ⊤ _ ⟨mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩⟩
  obtain ⟨U, u, R⟩ := polynomial_rings_eq_lem_3886 D K k r θ B p hp
  obtain ⟨r₀, l, n, l1, sub, 𝒜, a1, a2, a3, IsNormLePred22⟩ := (poly_prop_of_coeff_lem_4 D p hp.1).2.2.2 U u
  have mvpoly_poly_tot_deg_exists_lem_18 := fun g (h : PolynomialRingsNs2040 D g) => MatrixLinearNs826.K.matrix_linear_mem_lem_54 h.1
  have core_arithmetic_iff_lem_206 : ∀ g, PolynomialRingsNs2040 D g → ∀ x, submoduleMatrixMatrixDef_2 g⁻¹ *ᵥ submoduleMatrixMatrixDef_2 g *ᵥ x = x := fun g h x => by
    rw [mulVec_mulVec, mul_eq_one_comm.1 (MatrixLinearNs826.K.matrix_det_eq_lem_346 h.1), one_mulVec]
  have wd := IsCombinatoricsGraphIffPred16 ((Nat.cast_nonneg _).trans_lt n) l1 IsNormLePred22
  obtain ⟨m, h1, h2⟩ := (((eventually_all_finite g1).2 fun g q => wd _ ((mvpoly_poly_tot_deg_exists_lem_18 g (g2 g q)).2 p hp.1)).and
    ((eventually_all_finite witt_subspace_eq_lem_336).2 fun q h => wd q (core_arithmetic_exists_lem_182 q h).1)).exists
  choose! w abelianHeightsDef_260 x x1 core_arithmetic_le_lem_5742 using h1
  choose! v v1 z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using h2
  have cont_mem_lem_4 := abs_mem_lem_288 (a3 1 a2).1 (fun a h => (a3 a h).1) m
  obtain ⟨S, s0, s1, s, s2⟩ : ∃ S : Set (CoreArithmeticNs1920 D.n ℚ), S.Finite ∧ 𝒜 ⊆ S ∧ (∀ a ∈ S, PolynomialRingsNs2040 D a ∧ submoduleMatrixMatrixDef_2 a *ᵥ p ∈ matrixLinearDef_486 D p r₀) ∧
      𝒢 ⊆ S ^ (m + 1) := by
    refine ⟨_, a1.union (g1.image fun g => (w g)⁻¹ * g), subset_union_left, ?_, fun g h => ?_⟩
    · rintro _ (h | ⟨g, h, rfl⟩)
      · exact a3 _ h
      · exact ⟨ArtinGaloisNs2478.core_arithmetic_eq_lem_18252 (ArtinGaloisNs2478.core_arithmetic_eq_lem_376 (cont_mem_lem_4 _ (abelianHeightsDef_260 g h))) (g2 g h), by
          rw [L.matrix_eq_lem_2850, ← mulVec_mulVec, ← core_arithmetic_le_lem_5742 g h, core_arithmetic_iff_lem_206 _ (cont_mem_lem_4 _ (abelianHeightsDef_260 g h))]; exact x1 g h⟩
    · rw [pow_succ]
      exact ⟨_, pow_subset_pow_left subset_union_left (abelianHeightsDef_260 g h), _, .inr ⟨g, h, rfl⟩, (mul_assoc _ _ _).symm.trans (by
        rw [ArtinGaloisNs2478.det_eq_lem_44 (cont_mem_lem_4 _ (abelianHeightsDef_260 g h)), one_mul])⟩
  have matrix_linear_mem_lem_962 := abs_mem_lem_288 (a3 1 a2).1 fun a h => (s a h).1
  have up : ∀ i ≤ m + 1, S ^ i ⊆ S ^ (m + 1) := fun i => pow_subset_pow_right (s1 a2)
  have : ∀ i : ℕ, (S ^ i).Finite := fun i => by
    induction i with
    | zero => exact pow_zero S ▸ finite_one
    | succ i ih => exact pow_succ S i ▸ ih.mul s0
  have := (this (m + 1)).fintype
  obtain ⟨J, F, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, f1, f2⟩ : ∃ (J : Fin r ⊕ ι → ℕ) (F : Fin r ⊕ ι → IsMatrixDetPrimeExistsPred2 D), (∀ i, k * J (.inl i) = k) ∧ (∀ i, J (.inr i) = j i) ∧
    (∀ i, F (.inl i) = (θ · i)) ∧ ∀ i, F (.inr i) = f i := ⟨Sum.elim (fun _ => 1) j, Sum.elim (fun i => (θ · i)) f,
      fun _ => mul_one k, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have r1 : ∀ a, PolynomialRingsNs2058 D (k * J a) (F a) := by
    rintro (i | i)
    · rw [mvpolyPolyDef_950, f1]; exact finrankSubmoduleDef_2 cn B i
    · rw [core_arithmetic_eq_lem_9840, f2]; exact hf i
  have r2 := fun a : ↥(S ^ (m + 1)) × (Fin r ⊕ ι) => polynomial_rings_eq_lem_7224 rk K B (dvd_mul_right _ _) (r1 a.2) (matrix_linear_mem_lem_962 _ _ a.1.2)
  obtain ⟨op, polynomial_rings_le_lem_1078, -⟩ := polynomial_rings_eq_lem_4406 D p hp.1 r₀
  have p0 := (polynomial_rings_le_lem_1078 n).1
  refine (R _ _ _ S r2 s0 (fun a h => ⟨(s a h).1, sub (s a h).2⟩) (z '' Q) (image_subset_iff.2 fun q h => sub (matrix_linear_mem_lem_1776 q h))
    (witt_subspace_eq_lem_336.image _) (forall_mem_image.2 fun q h => ?_)).mono fun σ ⟨θ', F', h⟩ => ?_
  · obtain ⟨α, a, -⟩ := ((el D).1 q (core_arithmetic_exists_lem_182 q h)).2.1 0 (zero_mem _) _ univ_mem
    have := (ArtinGaloisNs2478.matrix_linear_eq_lem_540 (ArtinGaloisNs2478.core_arithmetic_eq_lem_376 (cont_mem_lem_4 _ (v1 q h))) a).2.1
    rwa [show submoduleMatrixMatrixDef_2 (v q)⁻¹ *ᵥ q = z q from (congrArg _ (matrix_linear_ne_zero_lem_38 q h)).symm.trans (core_arithmetic_iff_lem_206 _ (cont_mem_lem_4 _ (v1 q h)) _)] at this
  obtain ⟨c, ⟨rfl, rfl, matrix_linear_eq_lem_12938⟩, -, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := h p (sub p0)
  obtain ⟨θ₁, t1, t2, matrix_linear_le_lem_2088⟩ := e1 D K k r θ B c θ' r₀ l 𝒜 n l1 a1 a2 matrix_linear_eq_lem_12938 (fun a q => ⟨(a3 a q).1, (a3 a q).2,
    (combinatoricsGraphDef_290 rfl a (s1 q)).1⟩) IsNormLePred22 fun x q => (h x (sub q)).imp fun d a => a.1
  obtain ⟨Φ, h_mvpoly_poly_hyp_26, h_mem_hyp_3796⟩ := mvpoly_poly_le_of_submodule_lem D K k r θ B c θ₁ D.X _ _ _ polynomial_rings_ne_zero_lem_456 (poly_prop_of_coeff_lem_4 D _ hp.1).2.1 matrix_linear_le_lem_2088 hp.1 (ArtinGaloisNs1958.polynomial_rings_eq_lem_78 det_deriv_eq_lem_6 ⟨rfl, rfl, matrix_linear_eq_lem_12938⟩ op p0 t1).2.2 r2
  have hΦ : ∀ a, ∀ x ∈ D.X, IsMatrixLinearEventuallyPred26 D (Φ a) x := fun a x q => (h_mem_hyp_3796 x q).elim fun d e => e.1.2.1 ▸ artin_galois_prop_lem_1672 det_deriv_eq_lem_6 (e.2 a)
  have e0 : ∀ a, EqOn (F' a) (Φ a) (matrixLinearDef_486 D c.y' r₀) := fun a => (schemes_curves_eq_zero_of_diff_on_diff_lem D _).2.2 _ _ op
    (inter_self (matrixLinearDef_486 D c.y' r₀) ▸ (poly_prop_of_coeff_lem_4 D _ hp.1).2.2.1 _ hp.1 r₀) (fun y q => ⟨(h y (sub q)).elim fun d e =>
      e.1.2.1 ▸ artin_galois_prop_lem_1672 det_deriv_eq_lem_6 (e.2.2.1 a), hΦ a y q.1⟩) _ p0 ((cont_eq_zero_lem det_deriv_eq_lem_6 (combinatoricsGraphDef_634 a)).1 (h_mvpoly_poly_hyp_26 a))
  have o : 1 ∈ S ^ (m + 1) := one_mem_pow (s1 a2)
  have s1' : ∀ w φ, EqOn (idealIdealDef D (submoduleMatrixMatrixDef_2 1) w φ) φ D.X := fun w φ y q => L.matrix_eq_lem_870.symm ▸ MatrixLinearNs826.K.ideal_iff_lem_122 cn q
  have E : ∀ a, ∀ i ≤ m + 1, ∀ u ∈ S ^ i, ∀ hu, EqOn (Φ (⟨u, hu⟩, a)) (idealIdealDef D (submoduleMatrixMatrixDef_2 u) (k * J a) (Φ (⟨1, o⟩, a))) D.X := fun a i => by
    induction i with
    | zero =>
      intro _ u q hu
      obtain rfl := Set.mem_one.1 (pow_zero S ▸ q)
      exact (s1' _ _).symm
    | succ i ih =>
      rw [pow_succ S i]
      rintro le _ ⟨u, q, b, t, rfl⟩ hu y hy
      have hu' := up i (Nat.le_of_succ_le le) q
      have IsCoreArithmeticEqPred2272 := mvpoly_poly_tot_deg_exists_lem_18 b (s b t).1
      have e : ∀ φ, EqOn (idealIdealDef D (submoduleMatrixMatrixDef_2 b) (k * J a) (idealIdealDef D (submoduleMatrixMatrixDef_2 u) (k * J a) φ)) (idealIdealDef D (submoduleMatrixMatrixDef_2 (u * b)) (k * J a) φ) D.X :=
        fun φ y q => (L.matrix_eq_lem_2850 u b).symm ▸ MatrixLinearNs826.K.matrix_eq_lem_2272 cn _ IsCoreArithmeticEqPred2272 q
      exact ((schemes_curves_eq_zero_of_diff_on_diff_lem D _).2.2 _ _ polynomial_rings_ne_zero_lem_456 isPreconnected_connectedComponentIn (fun y q => ⟨hΦ _ y q, (h_mem_hyp_3796 _ (IsCoreArithmeticEqPred2272.2 y q)).elim fun d e =>
        polynomial_rings_eq_lem_5442 cn det_deriv_eq_lem_6 artinGaloisDef_132 IsCoreArithmeticEqPred2272 q e.1.2.1 (e.2 (⟨u, hu'⟩, a))⟩) _ hp.1 (((cont_eq_zero_lem det_deriv_eq_lem_6 (h_mvpoly_poly_hyp_26 (⟨_, hu⟩, a))).1 (matrix_det_prod_ne_zero_lem det_deriv_eq_lem_6 ((combinatoricsGraphDef_290 rfl b t).2 (⟨u, hu'⟩, a))
          (e _))).trans (polynomial_rings_eq_lem_6200 IsCoreArithmeticEqPred2272 ((e0 _).eventuallyEq_of_mem (op _ (s b t).2).2))) hy).trans
        ((congrArg (· / _) (ih (Nat.le_of_succ_le le) u q hu' (IsCoreArithmeticEqPred2272.2 y hy))).trans (e _ hy))
  have M : ∀ a, Φ (⟨1, o⟩, a) ∈ D.IsNormAbsExistsPred8 := fun a => (int det_deriv_eq_lem_6 rk B (r2 (⟨1, o⟩, a)) c.σ).elim fun C b =>
    core_arithmetic_mem_of_norm_lem_6 ((schemes_curves_eq_zero_of_diff_on_diff_lem D _).1.2 (hΦ _)) t2 b.1 fun x q => (h_mem_hyp_3796 x q).elim fun d e => b.2 x d _ _ e.1 (e.2 _)
  have A : ∀ d : CoreArithmeticNs3204 D, (∀ a, K.J d (k * J a) (F a) (Φ (⟨1, o⟩, a))) → K.CombinatoricsGraphNs80 d k θ (fun x i => Φ (⟨1, o⟩, .inl i) x) ∧
      ∀ i, K.J d (k * j i) (f i) (Φ (⟨1, o⟩, .inr i)) := fun d e =>
    ⟨fun i => by simpa only [mvpolyPolyDef_950, f1] using e (.inl i), fun i => by simpa only [core_arithmetic_eq_lem_9840, f2] using e (.inr i)⟩
  refine ⟨fun x i => Φ (⟨1, o⟩, .inl i) x, fun i => Φ (⟨1, o⟩, .inr i), fun i => M _, fun i => M _, fun y hy => ?_⟩
  obtain ⟨d, d1, d2⟩ := h_mem_hyp_3796 y hy
  have d3 := A d fun a => matrix_det_prod_ne_zero_lem det_deriv_eq_lem_6 (d2 (⟨1, o⟩, a)) (s1' _ _)
  refine ⟨?_, d, ⟨d1.1, d1.2.1, d3.1⟩, d3.2, fun g q => ?_⟩
  · by_cases q : y ∈ Q
    · obtain ⟨d, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := h _ (sub (matrix_linear_mem_lem_1776 y q))
      have core_arithmetic_eq_lem_15176 := up m m.le_succ (pow_subset_pow_left s1 (v1 y q))
      have IsMatrixDetNeZeroPred8 := mvpoly_poly_tot_deg_exists_lem_18 _ (matrix_linear_mem_lem_962 _ _ core_arithmetic_eq_lem_15176)
      obtain ⟨e, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := core_arithmetic_eq_lem_2118 (K := K) cn det_deriv_eq_lem_6 artinGaloisDef_132 IsMatrixDetNeZeroPred8 d
      have := A e fun a => IsCardProdExistsPred12 det_deriv_eq_lem_6 (u4 _ _ _ (IsCardProdExistsPred12 det_deriv_eq_lem_6 (polynomial_rings_exists_lem_690 (⟨_, core_arithmetic_eq_lem_15176⟩, a)) op (polynomial_rings_eq_lem_4406.symm ▸ matrix_linear_mem_lem_1776 y q) fun x t =>
        (e0 _ t).trans (E a _ le_rfl _ core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176 t.1))) polynomial_rings_ne_zero_lem_456 e.ok.2.1 (matrix_linear_eq_of_ideal_lem cn IsMatrixDetNeZeroPred8)
      exact ⟨e, ⟨u1.trans mvpoly_poly_eq_lem_1986, by rw [wittMvpolyPolyDef_84, polynomial_rings_eq_lem_4406, matrix_linear_ne_zero_lem_38 y q], this.1⟩, fun _ => by rw [core_arithmetic_eq_lem_20322, polynomial_rings_eq_lem_3516 ⟨y, q, rfl⟩, matrix_linear_ne_zero_lem_38 y q], this.2⟩
    · exact ⟨d, ⟨d1.1, d1.2.1, d3.1⟩, fun t => (q t).elim, d3.2⟩
  · have := fun a => IsCardProdExistsPred12 det_deriv_eq_lem_6 (d2 (⟨g, s2 q⟩, a)) polynomial_rings_ne_zero_lem_456 d.ok.2.1 (E a _ le_rfl g (s2 q) _)
    exact ⟨fun i => by have := this (.inl i); rwa [mvpolyPolyDef_950, f1] at this, fun i => by simpa only [core_arithmetic_eq_lem_9840, f2] using this (.inr i)⟩

end PureShimura.MatrixLinearNs826.PolynomialRingsNs1812

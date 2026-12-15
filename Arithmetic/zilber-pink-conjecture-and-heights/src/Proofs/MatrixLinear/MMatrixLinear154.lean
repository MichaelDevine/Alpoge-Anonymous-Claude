import Proofs.MatrixLinear.MMvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs1720MatrixLinearMvpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.MatrixLinearNs1720
variable {r : ℕ} [Fact r.Prime] {D : PolynomialRingsNs280} {Z : IsPolynomialRingsEqPred490 D.n ℚ_[r]}

theorem matrix_linear_prop_lem_154 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[r] 𝔸] {G : Submonoid 𝔸} {X Y : 𝔸} (b : AbelianHeightsNs314 G) (h : MatrixLinearNs1736 r G X) (h' : MatrixLinearNs1736 r G Y) :
    MatrixLinearNs1736 r G (X * Y - Y * X) := by
  choose k linear_recurrence_eq_lem_486 a a1 a2 using fun i : ℕ => ((eventually_ge_atTop i).and (h (1 / (i + 1)) Nat.one_div_pos_of_nat)).exists
  choose g g1 g2 coreArithmeticDef_2204 using fun i => (b _ (a1 i)).2
  have ta : Tendsto a atTop (𝓝 X) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => (a2 i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have tg : Tendsto g atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun i => ‖(r : ℚ_[r]) ^ k i • a i‖)
    (fun _ => norm_nonneg _) (fun i => by
      rw [← g2 i, add_mul, one_mul, sub_add_cancel_left, norm_neg]; exact norm_sum_eq_lem_28 (b _ (g1 i)).1 _)
    (by simpa using (((core_arithmetic_ne_zero_lem_778 (l := r)).comp (tendsto_atTop_mono linear_recurrence_eq_lem_486 tendsto_id)).smul ta).norm))
  refine MatrixLinearNs1736.submodule_mem_lem_6.mem_of_tendsto (mul_one (X * Y - Y * X) ▸ ((ta.mul_const Y).sub (ta.const_mul Y)).mul tg) (.of_forall fun i => ?_)
  have := (MatrixLinearNs1720.deriv_sum_eq_zero_lem r G).smul_mem ((r : ℚ_[r]) ^ k i)⁻¹ ((MatrixLinearNs1720.deriv_sum_eq_zero_lem r G).sub_mem (h'.conj b (a1 i) (g1 i) (g2 i)) h')
  rwa [show (1 + (r : ℚ_[r]) ^ k i • a i) * Y * g i - Y = (r : ℚ_[r]) ^ k i • ((a i * Y - Y * a i) * g i) by
    rw [← smul_mul_assoc, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    linear_combination (norm := noncomm_ring) Y * g2 i, inv_smul_smul₀ (pow_ne_zero _ convexMeasureDef_642)] at this
theorem cont_eq_lem_378 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : ∃ a : ℚ_[r] → CoreArithmeticNs1920 D.n ℚ_[r], Continuous a ∧ a 0 = ad D.L _ Z ∧
    ∀ t, tot_deg_exists_of_mvpoly_poly_lem_8 D (t • Z) = 1 + t • a t := by
  obtain ⟨N, e⟩ := h
  refine ⟨fun t => ∑ m ∈ Finset.range (N + 1), t ^ m • ((m + 1).factorial : ℚ)⁻¹ • ad D.L _ Z ^ (m + 1), by fun_prop,
    by simp [Finset.sum_range_succ'], fun t => ?_⟩
  rw [tot_deg_exists_of_mvpoly_poly_lem_8, matrix_linear_eq_zero_lem_1314, IsNilpotent.exp_eq_sum (k := N + 2) (by rw [smul_pow, pow_add _ N, pow_add _ N, e, zero_mul, smul_zero]),
    Finset.sum_range_succ', add_comm, Finset.smul_sum]
  exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun m _ => by rw [smul_pow, smul_comm, smul_smul t, pow_succ' t])
theorem matrix_linear_eq_lem_12666 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : tot_deg_exists_of_mvpoly_poly_lem_8 D Z * tot_deg_exists_of_mvpoly_poly_lem_8 D (-Z) = 1 := by rw [tot_deg_exists_of_mvpoly_poly_lem_8, tot_deg_exists_of_mvpoly_poly_lem_8, matrix_linear_eq_lem_11984]; exact h.exp_mul_exp_neg_self
theorem matrix_linear_eq_lem_8324 (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : IsNilpotent (ad D.L _ (t • Z)) := matrix_linear_eq_zero_lem_1314 t Z ▸ h.smul t
def contDef_48 (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : GL (Fin D.n) ℚ_[r] :=
  ⟨tot_deg_exists_of_mvpoly_poly_lem_8 D (t • Z), tot_deg_exists_of_mvpoly_poly_lem_8 D (-(t • Z)), matrix_linear_eq_lem_12666 (matrix_linear_eq_lem_8324 h t), mul_eq_one_comm.1 (matrix_linear_eq_lem_12666 (matrix_linear_eq_lem_8324 h t))⟩
theorem cont_eq_lem_292 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : Continuous (contDef_48 h) ∧ contDef_48 h 0 = 1 := by
  obtain ⟨a, c, -, e⟩ := cont_eq_lem_378 h
  have : Continuous fun t : ℚ_[r] => tot_deg_exists_of_mvpoly_poly_lem_8 D (t • Z) := by simp only [e]; fun_prop
  exact ⟨Units.continuous_iff.2 ⟨this, (this.comp continuous_neg).congr fun t => congrArg (tot_deg_exists_of_mvpoly_poly_lem_8 D) (neg_smul t Z)⟩,
    Units.ext ((e 0).trans (by simp))⟩

theorem val_lt_lem_294 : PolynomialRingsStruct452 := by
  intro D r _ S N hN mvpolyPolySuppDef_90
  let G : Submonoid (CoreArithmeticNs1920 D.n ℚ_[r]) :=
    { carrier := {g | MatrixLinearNs2814 D.L g ∧ (g ∈ S ∧ ‖g‖ ≤ 1) ∧ ∃ g', (g' ∈ S ∧ ‖g'‖ ≤ 1) ∧ g * g' = 1}
      one_mem' := ⟨fun x => by simp, ⟨one_mem _, polynomial_rings_le_lem_8⟩, 1, ⟨one_mem _, polynomial_rings_le_lem_8⟩, mul_one 1⟩
      mul_mem' := fun {g k} ⟨a, b, g', c, d⟩ ⟨a', b', k', c', d'⟩ => ⟨a.mul a', ⟨mul_mem b.1 b'.1, (matrixLinearDef_216 b.2 _).trans b'.2⟩, k' * g',
        ⟨mul_mem c'.1 c.1, (matrixLinearDef_216 c'.2 _).trans c.2⟩, by rw [mul_assoc, ← mul_assoc k, d', one_mul, d]⟩ }
  have IsMvpolyPolyCardExistsPred10 : AbelianHeightsNs314 G := fun g ⟨a, b, g', c, d⟩ => ⟨b.2, g', ⟨a.core_arithmetic_eq_lem_90 d, c, g, b, mul_eq_one_comm.1 d⟩, d, mul_eq_one_comm.1 d⟩
  have al := mvpolyPolySuppDef_90 ((MatrixLinearNs1720.deriv_sum_eq_zero_lem r G).comap (matrixDef_478 D.L ℚ_[r])) (fun x a y b => show MatrixLinearNs1736 r G (ad D.L _ (ad D.L _ x *ᵥ y)) from
    matrix_linear_eq_lem_4996 x y ▸ matrix_linear_prop_lem_154 IsMvpolyPolyCardExistsPred10 a b) fun Z m ε e => by
      obtain ⟨n, s⟩ := hN Z m
      obtain ⟨a, c, a0, matrix_linear_eq_lem_13958⟩ := cont_eq_lem_378 n
      have k : ∀ᶠ t : ℚ_[r] in 𝓝 0, tot_deg_exists_of_mvpoly_poly_lem_8 D (t • Z) ∈ S ∧ ‖tot_deg_exists_of_mvpoly_poly_lem_8 D (t • Z)‖ ≤ 1 := by
        filter_upwards [((continuous_id.smul c).norm.tendsto 0).eventually_lt_const (u := 1) (by simp)] with t h
        exact ⟨s t, (core_arithmetic_prop_lem_1014 (by simpa [matrix_linear_eq_lem_13958] using h)).choose_spec.2.1⟩
      filter_upwards [core_arithmetic_ne_zero_lem_778.eventually k, (neg_zero (G := ℚ_[r]) ▸ core_arithmetic_ne_zero_lem_778.neg).eventually k, matrixLinearDef_60 (l := r) ‖ad D.L ℚ_[r] Z‖ (pow_pos (abelianHeightsDef_526 (l := r)) 2),
        core_arithmetic_ne_zero_lem_778.eventually (Metric.tendsto_nhds.1 (c.tendsto 0) ε e)] with j linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
      have hm := matrix_eq_lem_780 (L := D.L) (y := (r : ℚ_[r]) ^ j • Z) (by rw [matrix_linear_eq_zero_lem_1314, norm_smul, norm_pow]; exact linear_recurrence_eq_lem_320.le)
      have := matrix_linear_eq_lem_10852 (matrix_linear_eq_lem_8324 n (r ^ j)) (mul_one 1)
      rw [one_mul, mul_one, one_mul, mul_one] at this
      rw [this] at hm
      rw [neg_smul] at linear_recurrence_eq_lem_500
      exact ⟨_, matrix_linear_eq_lem_13958 _ ▸ show tot_deg_exists_of_mvpoly_poly_lem_8 D _ ∈ G from ⟨hm, linear_recurrence_eq_lem_486, _, linear_recurrence_eq_lem_500, matrix_linear_eq_lem_12666 (matrix_linear_eq_lem_8324 n _)⟩, by rwa [a0, dist_eq_norm] at linear_recurrence_eq_lem_844⟩
  obtain ⟨ε, e0, h⟩ := MatrixLinearNs1720.val_lt_lem_294 (l := r) IsMvpolyPolyCardExistsPred10 {g | MatrixLinearNs2814 D.L g} (fun g m x IsMatrixLinearLePred76 => m.1.mul IsMatrixLinearLePred76) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := MatrixLinearNs1604.deriv_sum_eq_of_coeff_lem D.mem X t a h1 h2 h3
    exact al.ge (x := y) trivial
  refine ⟨ε, e0, fun g complex_analytic_eq_lem_432 d => Metric.mem_closure_iff.2 fun ε' e' => ?_⟩
  obtain ⟨k, m, d'⟩ := h g complex_analytic_eq_lem_432.2 ((matrix_norm_iff_lem e0).2 d).le ε' e'
  exact ⟨k, m.2.1.1, by rwa [dist_comm, dist_eq_norm]⟩

theorem matrix_linear_prop_lem_214 {K : Type} [Field K] [CharZero K] {h Z : IsPolynomialRingsEqPred490 D.n K} {m : ℤ} (m0 : m ≠ 0) (w : Z ∈ ConvexMeasureNs1494 (ad D.L _ h) m) :
    IsNilpotent (ad D.L K Z) := by
  have e := matrix_linear_eq_lem_4996 (L := D.L) h Z
  rw [coeff_iff_lem_68.1 w, matrix_linear_eq_zero_lem_1314] at e
  generalize ad D.L _ h = H, ad D.L _ Z = B at e
  by_contra n
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (j * m : K)) (fun i j e =>
    Nat.cast_injective (mul_right_cancel₀ (Int.cast_ne_zero.2 m0) e)) (fun j => Module.End.hasEigenvalue_of_hasEigenvector
      (x := B ^ j) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun z => n ⟨j, z⟩⟩)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  change H * B ^ j - B ^ j * H = _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show H * B ^ (j + 1) - B ^ (j + 1) * H = (H * B ^ j - B ^ j * H) * B + B ^ j * (H * B - B * H) by rw [pow_succ]; noncomm_ring,
      ih, ← e, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul, Nat.cast_succ, add_one_mul]
theorem matrix_linear_eq_of_submodule_abs_lem {h : IsPolynomialRingsEqPred490 D.n ℚ_[r]} (t : ⨆ k, ConvexMeasureNs1494 (ad D.L _ h) k = ⊤) (w : Z ∈ ConvexMeasureNs1494 (ad D.L _ h) 2)
    (al : ∀ W : Submodule ℚ_[r] (IsPolynomialRingsEqPred490 D.n ℚ_[r]), Z ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤) (W) (s : Lie.Sub D.L W)
    (n : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ ConvexMeasureNs1494 (ad D.L _ h) m}, Y ∈ W) : W = ⊤ := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ_[r] (IsPolynomialRingsEqPred490 D.n ℚ_[r]), ∀ x, x ∈ U ↔ ∀ W, Lie.Sub D.L W ∧
    (∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ ConvexMeasureNs1494 (ad D.L _ h) m}, Y ∈ W) → x ∈ W := ⟨sInf _, fun _ => Submodule.mem_sInf⟩
  have u1 : Lie.Sub D.L U := fun x a y b => (hU _).2 fun W c => c.1 x ((hU x).1 a W c) y ((hU y).1 b W c)
  have core_arithmetic_eq_lem_20322 : ∀ Y m, m ≠ 0 → Y ∈ ConvexMeasureNs1494 (ad D.L _ h) m → Y ∈ U := fun Y m a b => (hU Y).2 fun W c => c.2 Y ⟨m, a, b⟩
  suffices H : ⊤ ≤ (MatrixLinearNs1604.MatrixLinearNs898 (U : Set _) U).comap (matrixDef_478 D.L ℚ_[r]) from
    eq_top_iff.2 fun x _ => (hU x).1 ((al U (core_arithmetic_eq_lem_20322 Z 2 two_ne_zero w) fun b => H (x := b) trivial).ge trivial) W ⟨s, n⟩
  refine t.ge.trans (iSup_le fun m b coreArithmeticDef_2492 y my => show ad D.L _ b *ᵥ y ∈ U from ?_)
  obtain rfl | m0 := eq_or_ne m 0
  · refine ((hU y).1 my (U ⊓ U.comap (ad D.L _ b).mulVecLin) ⟨fun x a y c => ⟨u1 x a.1 y c.1, ?_⟩, fun Y ⟨m, a, c⟩ =>
      ⟨core_arithmetic_eq_lem_20322 Y m a c, core_arithmetic_eq_lem_20322 _ m a (coeff_iff_lem_68.2 ?_)⟩⟩).2
    · show ad D.L _ b *ᵥ ad D.L _ x *ᵥ y ∈ U
      rw [matrix_linear_eq_lem_128]
      exact U.add_mem (u1 _ a.2 y c.1) (u1 x a.1 _ c.2)
    · rw [mulVecLin_apply, matrix_linear_eq_lem_128, coeff_iff_lem_68.1 coreArithmeticDef_2492, coeff_iff_lem_68.1 c]; simp [sum_eq_zero_lem_176, mulVec_smul]
  · exact u1 b (core_arithmetic_eq_lem_20322 b m m0 coreArithmeticDef_2492) y my

end PureShimura.CoreArithmeticNs3740.M

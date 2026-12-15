import Proofs.ComplexAnalytic.QComplexAnalyticExists
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1968CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K Filter Topology
open PolynomialRingsNs1684 (PolynomialRingsNs232 val_iff_lem_8 ConvexMeasureSitesNs)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ}
variable [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
theorem core_arithmetic_eq_lem_10862 (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) : IsCoreArithmeticEqPred2754 := fun red ln norm_sum_eq_lem_28 IsMvpolyPolySumEqZeroPred pos sumDef_340 li nb D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c₁, h, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₂, -, pos⟩ := pos D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₃, -, sumDef_340⟩ := sumDef_340 D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₄, -, li⟩ := li D C g IsCoreArithmeticExistsPred526
  obtain ⟨h_step_hyp_20200, -, nb⟩ := nb D C g IsCoreArithmeticExistsPred526
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200, by omega, fun p _ e o c M k Λ P Δ ρ U ev g y E U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' y' E' m r u a u' a' => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M k
  replace nb := (nb p e o (by omega) Λ P Δ).2 ρ
  obtain ⟨-, P₀, n0, a0⟩ := Δ.combinatoricsGraphDef_256
  obtain ⟨i, f₀, cd, -⟩ := e.val_fld_2590.fn 3 Δ.c a0.1
  replace sumDef_340 := sumDef_340 p e o (by omega) M k P₀ Δ.c _ _ ((MvPowerSeries.map e.ι).comp Δ.F) m a0 i f₀ cd
  obtain ⟨-, e2, matrix_linear_eq_lem_9940⟩ := IsMvpolyPolySumEqZeroPred p e.toLoc Δ.m
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 combinatorics_graph_prop_lem_2.pos
  have abelianHeightsDef_526 := (inv_pos.2 p0).trans_le r
  have mvpolyPolyProdDef_8 : ∀ (v : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) i,
      v.toRingHom.comp (MvPowerSeries.map e.ι) (.X i) = v (.X i) := fun v i => congrArg v (MvPowerSeries.map_X _ _)
  have matrix_linear_le_lem_2088 : ∀ κ f, PolynomialRingsNs232 C e.v M κ f → ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, AbelianHeightsNs112 e.H e.μ Λ Z → CoreArithmeticNs3798 e B Z → MatrixLinearProductsNs U g Z Q →
      CoreArithmeticNs3162 M k Q x F → matrix_linear_le_lem_4 C e.v κ f x ≤ p ^ (-A)) → ∀ U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' y' E', Δ.ArtinGaloisNs2186 ρ U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' → CoreArithmeticNs3162 M k U' y' E' →
        matrix_linear_le_lem_4 C e.v κ f y' ≤ ρ ^ (A / B) := fun κ f b A B constantZero h U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' y' E' u' a' => by
    obtain ⟨G, hG⟩ := sumDef_340 κ f b
    have v : ∀ (w : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) Q g x F, Δ.ArtinGaloisNs2186 ρ Q (w.toRingHom.comp
        (MvPowerSeries.map e.ι)) g → CoreArithmeticNs3162 M k Q x F → matrix_linear_le_lem_4 C e.v κ f x = e.v.ν (w G).1 := fun w Q g x F u a => by
      have := hG w Q _ x F (((red _ _).2 ((red _ _).2 n0.1).1).2.1 Q (.inl u.1)) u.2.2.2.2.2 a
      rw [complex_analytic_eq_lem_112 this.1, this.2]
    obtain ⟨w, rfl⟩ := e2 ev u.2.1
    obtain ⟨w', rfl⟩ := e2 matrix_linear_ne_zero_of_mvpoly_poly_lem_16 u'.2.1
    refine (v w' _ _ _ _ u' a').trans_le (matrix_linear_eq_lem_9940 G w w' A ρ B constantZero ((pow_le_of_le_one (inv_pos.2 p0).le (r.trans u.2.2.2.1.le)
      constantZero.ne').trans r) u.2.2.2.1 (fun i => ((congrArg e.v.ν (sub_eq_add_neg _ _)).trans_le (e.v.sum_le_lem_288 _ _)).trans (max_le
        (mvpolyPolyProdDef_8 w' i ▸ u'.2.2.1 i) ((e.v.ν.map_neg _).trans_le (mvpolyPolyProdDef_8 w i ▸ u.2.2.1 i)))) fun w'' d => ?_)
    obtain ⟨Z, Q, g'', l, s, q, n⟩ := ((nb U _ g u).2 r).2 B (w''.toRingHom.comp (MvPowerSeries.map e.ι)) constantZero
      (fun x => (congrArg w'' (MvPowerSeries.map_C _ _)).trans (w''.commutes _)) fun i => by rw [mvpolyPolyProdDef_8, mvpolyPolyProdDef_8]; exact d i
    obtain ⟨x, F, b⟩ := (p1 M k U y E m a).2.1 Q q.1.1 n.2.2.2.2.2.2.1
    exact (v w'' _ _ _ _ n b).symm.trans_le (h Z Q x F l s q b)
  have mvpolyPolyIdealDef_138 := (p2 U g (nb U ev g u).1).1 M k y E a
  have mvpolyPolyDef_720 := fun i => ((ho D).2.1 _ ((C.base 3 three_pos dvd_rfl).1.artin_galois_prop_lem_1672 i).1).1
  have t1 : ∀ κ f, PolynomialRingsNs232 C e.v M κ f → ∀ n : ℕ, (∀ Z w, AbelianHeightsNs112 e.H e.μ Λ Z → CoreArithmeticNs1946 e.toPolynomialRingsNs1658 (g⁻¹ * E) Z w →
      (fun z => f (w z)) =O[𝓝 0] fun z : ℂ => ‖z‖ ^ n) → ∀ U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' y' E', Δ.ArtinGaloisNs2186 ρ U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' → CoreArithmeticNs3162 M k U' y' E' →
        matrix_linear_le_lem_4 C e.v κ f y' ≤ ρ ^ n := fun κ f b n h U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' y' E' u' a' => by
    have l := (Real.continuousAt_const_rpow abelianHeightsDef_526.ne').tendsto.comp
      (((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (n : ℝ)).comp (tendsto_add_atTop_nat 1))
    rw [one_mul, Real.rpow_natCast] at l
    refine ge_of_tendsto' l fun B => (matrix_linear_le_lem_2088 κ f b ((B + 1) * n : ℕ) (1 + (B + 1)) (by positivity) (fun Z Q x F l s q d => ?_)
      U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' y' E' u' a').trans_eq (congrArg (ρ ^ ·) (by simp only [Function.comp]; push_cast; ring))
    obtain ⟨Z, s₀, rfl⟩ := complex_analytic_exists_lem_68 s
    obtain ⟨w, t⟩ := complex_analytic_exists_lem_36 ln mvpolyPolyIdealDef_138 s₀.1
    obtain ⟨i, ch, hS⟩ := li U g y E Z w m (nb U ev g u).1 a s₀ t
    obtain ⟨S, s1, s2⟩ := hS κ f b
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := complex_analytic_eq_lem_1012 IsMvpolyPolySumEqZeroPred e.toLoc B
    obtain ⟨S, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 fun j (q : j < n) => Subtype.ext (analytic_order_coeff_eq_zero_of_norm_lem s1 (by
      simpa only [div_eq_mul_inv, mul_one, Function.comp_apply] using (h Z w (fun i z => l i (mul_ne_zero (pow_ne_zero _
        (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)) z)) t).mul (((((mvpolyPolyDef_720 i y ch.1).tendsto.comp (tendsto_eventually_lem_42 ln mvpolyPolyIdealDef_138 t)).pow κ).inv₀
          (pow_ne_zero κ ch.2.1)).isBigO_one ℝ)) j q)
    have := s2 v Q x F (core_arithmetic_eq_lem_15176 ▸ q) d
    rw [complex_analytic_eq_lem_112 this.1, this.2, map_mul, map_pow, Real.rpow_neg p0.le, Real.rpow_natCast, ← inv_pow, ← e.v.hp.2, pow_mul,
      ← map_pow e.v.ν, ← core_arithmetic_eq_lem_15176, ← map_pow e.v.ν]
    exact (map_mul _ _ _).trans_le (mul_le_of_le_one_right (e.v.ν.nonneg _) (mono_le_lem_54 (v S)))
  refine ⟨fun S cl h Z w l t => ?_, fun κ f b => ⟨fun n o => t1 κ f b n (fun Z w _ t => (o.comp_tendsto
    (tendsto_eventually_lem_42 ln mvpolyPolyIdealDef_138 t)).trans ((tendsto_eq_lem_326 ln mvpolyPolyIdealDef_138 t).norm_norm.pow n)) U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' y' E' u' a',
      fun A B constantZero h => matrix_linear_le_lem_2088 κ f b A B constantZero h U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' y' E' u' a'⟩⟩
  have mvpoly_poly_le_of_submodule_lem := (nb U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' u').1
  have tendsto_norm_eventually_lem := (p2 U' g' mvpoly_poly_le_of_submodule_lem).1 M k y' E' a'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  refine (complex_analytic_eventually_lem_24 ln ho tendsto_norm_eventually_lem t).mono fun z q => by_contra fun n => ?_
  obtain ⟨κ, f, b, linear_recurrence_eq_lem_96, f1⟩ := (norm_sum_eq_lem_28 D C p e.v k₀ M wt m.1 m.2.1).2.2.1 S cl _ q.1 n
  obtain ⟨j, hj⟩ := complex_analytic_exists_lem_32 e.toLoc Z (pow_pos (inv_pos.2 p0) 1)
  have s : CoreArithmeticNs3798 e 1 ((p : ℂ) ^ j • Z) := ⟨artin_galois_eq_lem_8278 t.1 _, hj⟩
  obtain ⟨i, ch, hS⟩ := li U' g' y' E' _ _ m mvpoly_poly_le_of_submodule_lem a' s (complex_analytic_exists_lem_110 t _)
  obtain ⟨T, s1, s2⟩ := hS κ f b
  obtain rfl : T = 0 := polynomial_rings_iff_lem_318 IsMvpolyPolySumEqZeroPred fun v _ => by
    obtain ⟨Q, q⟩ := ((p2 U' g' mvpoly_poly_le_of_submodule_lem).2 _ (complex_analytic_exists_lem_12 s (v .X))).1
    obtain ⟨_, _, n⟩ := ((nb U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g' u').2 r).1 _ Q (complex_analytic_exists_lem_12 s (v .X)) q fun i z => (complex_analytic_eq_lem_994 (complex_analytic_eq_lem_994 l _) _ i z).2
    obtain ⟨x, F, d⟩ := (p1 M k U' y' E' m a').2.1 Q q.1.1 n.2.2.2.2.2.2.1
    have := s2 v Q x F q d
    exact Subtype.ext (e.v.ν.eq_zero.1 ((ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one abelianHeightsDef_526.le u.2.2.2.1) fun j =>
      ((complex_analytic_eq_lem_112 this.1).trans (congrArg _ this.2)).symm.trans_le (t1 κ f b j (fun Z w l t => (Asymptotics.isBigO_zero _ _).congr'
        ((h Z w l t).mono fun z m => (f1 _ m).symm) .rfl) Q _ _ x F n d)).antisymm (e.v.ν.nonneg _)))
  have ideal_zmod_eventually_lem : (p : ℂ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)
  exact linear_recurrence_eq_lem_96 (q.2 f b.1.1 (((((continuous_id.div_const ((p : ℂ) ^ j)).tendsto' 0 0 (zero_div _)).eventually
    ((matrix_abs_ne_zero_lem s1).2 (map_zero _))).and (((mvpolyPolyDef_720 i y' ch.1).tendsto.comp (tendsto_eventually_lem_42 ln tendsto_norm_eventually_lem t)).eventually_ne ch.2.1)).mono
      fun z d => (div_eq_zero_iff.1 (by simpa only [id, div_mul_cancel₀ z ideal_zmod_eventually_lem, Function.comp_apply] using d.1)).resolve_right (pow_ne_zero κ d.2)))
theorem core_arithmetic_eq_lem_16330 : IsCoreArithmeticEqPred894 := fun red _ pr pos nb IsPolynomialRingsIffPred48 hk D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c₁, h, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₂, -, pos⟩ := pos D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₃, -, nb⟩ := nb D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₄, -, IsPolynomialRingsIffPred48⟩ := IsPolynomialRingsIffPred48 D C g IsCoreArithmeticExistsPred526
  obtain ⟨h_step_hyp_20200, -, hk⟩ := hk D C g IsCoreArithmeticExistsPred526
  refine ⟨2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200), by omega, fun p _ e o c M k k' Λ P P' Δ Δ' r j a A U U' A' v₁ v₂ v₃ h_eq_hyp_874
    g₁ g₂ g₃ g₄ y E y' E' m abelianHeightsDef_526 hb u₁ tensorLiouvilleDef_56 u₃ u₄ mv b a₁ a₄ κ f n F or => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  replace IsPolynomialRingsIffPred48 := IsPolynomialRingsIffPred48 p e o (by omega) M
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 combinatorics_graph_prop_lem_2.one_lt
  have p0 := one_pos.trans p1'
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 abelianHeightsDef_526
  have ρ : (p : ℝ)⁻¹ ≤ p ^ (-1 / r : ℝ) := (Real.rpow_neg_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le p1'.le (by
    rw [neg_div, neg_le_neg_iff]; exact div_le_self zero_le_one r1))
  have rr : ∀ {P A U : ArtinGaloisNs1088 e}, PolynomialRingsNs6 P A → PolynomialRingsNs6 P U → PolynomialRingsNs6 A U := fun a b => ((red _ _).2 ((red _ _).2 a).1).2.1 _ (.inl b)
  obtain ⟨x, G, a₂⟩ := (p1 M k A y E m a₁).2.1 U (rr u₁.1 tensorLiouvilleDef_56.1) tensorLiouvilleDef_56.2.2.2.2.2.2.1
  obtain ⟨x', G', a₃⟩ := (p1 M k' A' y' E' m a₄).2.1 U' (rr u₄.1 u₃.1) u₃.2.2.2.2.2.2.1
  obtain ⟨α, h_le_hyp_4946, h_step_hyp_20330, h_step_hyp_37622⟩ := (p1 M k' U' x' G' m a₃).2.2 j U k x G mv a₂
  obtain ⟨N, Ψ, MatrixLinearNs996, WittSubspaceWeightNs10, polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14⟩ := pr D C p e.v j a M κ f _ m hb F ⟨α, h_le_hyp_4946⟩
  have l₂ := ((nb P Δ).2 _ U v₂ g₂ tensorLiouvilleDef_56).1
  have l₃ := ((nb P' Δ').2 _ U' v₃ g₃ u₃).1
  have q := CoreArithmeticNs2402.linear_recurrence_eq_lem_954 (CoreArithmeticNs2402.linear_recurrence_eq_lem_872 (complex_analytic_eq_lem_578 tensorLiouvilleDef_56.2.2.2.2.1)) (complex_analytic_eq_lem_578 u₃.2.2.2.2.1)
  have IsMatrixLinearLePred76 : ∀ {k Q h x G}, SchemesCurvesNs922 Q h → CoreArithmeticNs3162 M k Q x G → x ∈ D.X := fun l a => ((p2 _ _ l).1 M _ _ _ a).1
  have s := ((IsPolynomialRingsIffPred48 k' Λ P' Δ' _ U' v₃ g₃ x' G' A' h_eq_hyp_874 g₄ y' E' m ρ u₃ a₃ u₄ a₄).2 _ Ψ polynomial_rings_eq_lem_7434).2 (n / r) (2 + j) (by omega)
    fun Z Q' z' F' l s t' d' => by
      have s' := complex_analytic_prop_lem_22 s q.1 b
      obtain ⟨Q, t⟩ := ((p2 U g₂ l₂).2 _ (matrix_linear_eventually_of_submodule_lem (j := 1) s')).1
      obtain ⟨_, _, w⟩ := (((nb P Δ).2 _ U v₂ g₂ tensorLiouvilleDef_56).2 ρ).1 _ Q (matrix_linear_eventually_of_submodule_lem (j := 1) s') t (complex_analytic_mem_lem_22 q.2 fun i z => (l i z).2)
      obtain ⟨z, F₀, d⟩ := (p1 M k U x G m a₂).2.1 Q t.1.1 w.2.2.2.2.2.2.1
      obtain ⟨γ, h_mem_hyp_2934, δ, h_step_hyp_59176, rfl⟩ := hk p e o (by omega) M k' k U' U Q' Q g₃ g₂ x' G' x G _ α Z z' F' z F₀ m l₃ l₂ a₃ a₂ h_le_hyp_4946.1
        h_step_hyp_20330 h_step_hyp_37622 (matrix_linear_eventually_of_submodule_lem s) s' t' t d' d
      have := ((IsPolynomialRingsIffPred48 k Λ P Δ _ A v₁ g₁ y E Q _ _ _ F₀ m ρ u₁ a₁ w d).2 κ f F).1 n or
      rw [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512, ← core_arithmetic_eq_lem_9512, ← Real.rpow_mul_natCast p0.le] at this
      exact (((norm_abs_exists_lem_14 z' (IsMatrixLinearLePred76 (((p2 U' g₃ l₃).2 Z (matrix_linear_eventually_of_submodule_lem (j := 1 + j) (add_assoc 1 1 j ▸ s))).2 Q' t').1 d')).1 _
        (has_sum_eq_lem_32 combinatorics_graph_prop_lem_2 h_le_hyp_4946 h_step_hyp_59176 h_mem_hyp_2934)).1.trans this).trans_eq (congrArg _ (by ring))
  obtain ⟨β, h_le_hyp_11092, h_le_hyp_1686⟩ := (norm_abs_exists_lem_14 y' (IsMatrixLinearLePred76 ((nb P' Δ').2 _ A' h_eq_hyp_874 g₄ u₄).1 a₄)).2
  refine ⟨β, h_le_hyp_11092, le_of_pow_le_pow_left₀ MatrixLinearNs996.ne' (by positivity) ((h_le_hyp_1686.trans (mul_le_mul_of_nonneg_left s
    (by positivity))).trans ?_)⟩
  rw [← Real.rpow_mul p0.le, ← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  have w : (N * (2 + j : ℕ) : ℝ) ≤ p ^ ((2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200)) * (j + 1)) := by
    exact_mod_cast (Nat.mul_le_mul WittSubspaceWeightNs10 ((add_comm 2 j).trans_le (Nat.lt_pow_self (n := j + 1) combinatorics_graph_prop_lem_2.one_lt))).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right combinatorics_graph_prop_lem_2.pos (by
        nlinarith [Nat.mul_le_mul_right (j + 1) (show 1 ≤ c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 by omega)])))
  have N2 : (0 : ℝ) < N := Nat.cast_pos.2 MatrixLinearNs996
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left n.cast_nonneg (by positivity)
    (mul_le_mul_of_nonneg_left w (by positivity : (0 : ℝ) ≤ r ^ 2))) N2.le
  rw [show (n : ℝ) / (r ^ 2 * (N * (2 + j : ℕ))) * N = -(-1 / r * (n / r / (2 + j : ℕ))) by field_simp] at this
  push_cast at this ⊢
  linarith
end PureShimura.CoreArithmeticNs1968.Q

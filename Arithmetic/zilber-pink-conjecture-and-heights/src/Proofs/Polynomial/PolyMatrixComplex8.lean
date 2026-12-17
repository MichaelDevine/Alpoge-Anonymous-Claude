import Proofs.Polynomial.PolyMatrixRingHomEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.Y
open Matrix Complex Filter Topology Metric
open aux_sym_6671.N (AuxNs120 complexDef_122 auxDef_11238 aux_sym_8136)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 aux_sym_2164 aux_lem_273 complex_analytic_iff_lem_4)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150 aux_eq_lem_10405)

theorem aux_sym_6249 (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238) (aux_sym_6407 : N.auxDef_13518) (cn : auxDef_10560) : aux_sym_4547 := by
  intro D M a K M0 hK aux_sym_9204
  obtain ⟨c1, c2⟩ := (ch D).1 _ aux_sym_4150
  have pp : ∀ ξ, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ ξ = D.pm D.y₀ *ᵥ ξ := fun ξ => by
    rw [mulVec_mulVec]; exact congrArg (· *ᵥ ξ) (N.MatrixDetNs5.aux_eq_lem_10830 (N.MatrixDetNs5.aux_sym_8728 aux_sym_4150))
  have a0 : ∀ ξ, AuxNs120 D (D.e2 (D.pm D.y₀ *ᵥ ξ)) := fun ξ => (aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 _ aux_sym_4150).2.1 _ (pp ξ))
  obtain ⟨G, hG⟩ : ∃ G : (Fin a.m → ℂ) × aux_sym_3583 D.n ℂ → aux_sym_5046 D.n ℂ, G = fun p => D.e2 (a.aux_sym_4347 p.1) * D.e2 (D.pm D.y₀ *ᵥ p.2) :=
    ⟨_, rfl⟩
  have ga : ∀ p, AuxNs120 D (G p) := fun p => hG ▸ aux_sym_2164 (of_complex_lem_42 aux_sym_1524 a _) (a0 _)
  have aux_sym_5420 : ∀ p, aux_sym_5904 (subalgebraComplexAnalyticDef_2 p) G := fun p => hG ▸ (aux_sym_9621.e2 (D := D) (aux_sym_9621.aux_decl_322 (complex_analytic_iff_lem_4.2 analyticAt_fst) _)).mul
    (aux_sym_9621.e2 ((aux_sym_5904.const _).aux_sym_192 (complex_analytic_iff_lem_4.2 analyticAt_snd)))
  have ad : ∀ z z' ξ, G (z + z', ξ) = D.e2 (a.aux_sym_4347 z) * G (z', ξ) := fun z z' ξ => by
    simp only [hG, (aux_sym_1524 D).2.1, mul_assoc]
  have aux_sym_3262 : ∀ x ∈ D.X, ∀ ξ, D.co D.y₀ x = D.pm D.y₀ *ᵥ ξ → ∀ z y, D.aux_sym_1065 (a.aux_sym_4347 z) x y ↔ complexDef_122 D (G (z, ξ)) D.y₀ y :=
    fun x hx ξ e z y => hG ▸ aux_lem_12298 aux_sym_1524 aux_sym_4150 (a0 ξ) (e ▸ (c2 x hx).2.1) (of_complex_lem_42 aux_sym_1524 a z)
  have sp : ∀ z' ξ, (∃ y, complexDef_122 D (G (z', ξ)) D.y₀ y) → ∀ z y,
      D.aux_sym_1065 (a.aux_sym_4347 z) (aux_sym_489 D.y₀ (G (z', ξ))) y ↔ complexDef_122 D (G (z + z', ξ)) D.y₀ y := fun z' ξ h z y =>
    ad z z' ξ ▸ aux_lem_12298 aux_sym_1524 aux_sym_4150 (ga _) (aux_lem_340 h) (of_complex_lem_42 aux_sym_1524 a z)
  have aux_sym_599 : IsOpen {p | ∃ y, complexDef_122 D (G p) D.y₀ y} := isOpen_iff_mem_nhds.2 fun p ⟨y, t⟩ =>
    (aux_sym_8472 aux_sym_1524 aux_sym_6407 aux_sym_4150 (aux_sym_5420 p) ga t).1.mono fun q h => ⟨_, h⟩
  obtain ⟨η, h1, aux_sym_5940⟩ := ((((Continuous.tendsto' (f := fun (η : ℝ) (_ : Fin a.m) => -(I * η)) (by fun_prop) 0 0
    (by ext; simp)).eventually ((hK.image_of_continuousOn (c1.mono aux_sym_9204)).eventually_forall_of_forall_eventually
      (P := fun z ξ => ∃ y, complexDef_122 D (G (z, ξ)) D.y₀ y) (by
        rintro _ ⟨x, hx, rfl⟩
        exact aux_sym_599.mem_nhds ((a.pos 0 (fun _ => le_rfl) x (aux_sym_9204 hx)).imp fun y =>
          (aux_sym_3262 x (aux_sym_9204 hx) _ (c2 x (aux_sym_9204 hx)).1.symm 0 y).1)))).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨c, hc⟩ : ∃ c : Fin a.m → ℂ, c = fun _ => -(I * η) := ⟨_, rfl⟩
  rw [← hc] at h1
  have ci : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ j, 0 ≤ ((z - c) j).im := fun z h j => by
    simp only [hc, Pi.sub_apply, sub_neg_eq_add, add_im, I_mul_im, ofReal_re]; linarith [h j]
  have h_step_54488 : IsOpen {ξ | ∃ y, complexDef_122 D (G (c, ξ)) D.y₀ y} := aux_sym_599.preimage (f := fun ξ => (c, ξ)) (by fun_prop)
  have ex : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ ξ, (∃ y, complexDef_122 D (G (c, ξ)) D.y₀ y) →
      ∃ y, complexDef_122 D (G (z, ξ)) D.y₀ y := fun z h ξ m => (a.pos _ (ci z h) _ (aux_lem_340 m).1).imp fun y t => by
    simpa only [sub_add_cancel] using (sp c ξ m _ y).1 t
  have aux_sym_1371 := fun p (h : ∃ y, complexDef_122 D (G p) D.y₀ y) => (cn D).1 _ (ga p) _ aux_sym_4150 _ (aux_lem_340 h)
  refine ⟨η, aux_sym_5940, _, h_step_54488, h1, fun x hx m z hz => (ex z hz _ m).imp fun y => (aux_sym_3262 x hx _ (c2 x hx).1.symm z y).2,
    fun k f hf => ?_⟩
  obtain ⟨Θ, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ext M0 aux_sym_5940 h_step_54488 (F := fun p => f (aux_sym_489 D.y₀ (G p)) / D.aux_sym_9256 (G p) D.y₀ ^ k) (fun z hz ξ m => by
      obtain ⟨m1, -, aux_sym_1112⟩ := aux_sym_8472 aux_sym_1524 aux_sym_6407 aux_sym_4150 (aux_sym_5420 (z, ξ)) ga (aux_lem_340 (ex z hz ξ m))
      exact (complex_analytic_of_eventually_lem_3 hf.1.1 (m1.mono fun q h => h.1) aux_sym_1112).div (AnalyticAt.pow (mem_of_subalgebra_complex_lem_2 (aux_sym_5420 (z, ξ)) D.y₀) k)
        (pow_ne_zero _ (aux_sym_1371 _ (ex z hz ξ m)).1)) (fun z hz ξ m n => by
      obtain ⟨γ, g1, g2, aux_sym_8244⟩ := aux_sym_9676 aux_sym_1524 a M n
      have t := aux_lem_340 (ex z hz ξ m)
      have t' := (aux_eq_lem_10405 g2).2.2 _ t.1
      have n0 := ((cn D).1 _ (aux_eq_lem_10405 g2).1 _ t.1 _ t').1
      beta_reduce
      rw [ad, ← aux_sym_8244, aux_lem_30529 aux_sym_1524 aux_sym_4150 (aux_sym_2164 (aux_eq_lem_10405 g2).1 (ga _)) ((aux_lem_12298 aux_sym_1524 aux_sym_4150 (ga _) t (aux_eq_lem_10405 g2).1).1 t'),
        hf.2 γ g1 _ t.1, (aux_sym_1371 _ (ex z hz ξ m)).2.1, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero _ n0)) fun ξ m => by
    have t1 : Tendsto (fun w => (c, w)) (𝓝 ξ) (𝓝 (c, ξ)) := Continuous.tendsto (by fun_prop) _
    obtain ⟨C, e, C0, hC⟩ := aux_sym_6938 aux_sym_1524 a cn hf.1 k (‖aux_sym_489 D.y₀ (G (c, ξ))‖ + 1)
    have aux_sym_3336 := norm_pos_iff.2 (aux_sym_1371 _ m).1
    refine ⟨C * (1 + ‖c‖) ^ e / (‖D.aux_sym_9256 (G (c, ξ)) D.y₀‖ / 2) ^ k, e, ?_⟩
    filter_upwards [h_step_54488.mem_nhds m, (((aux_sym_8472 aux_sym_1524 aux_sym_6407 aux_sym_4150 (aux_sym_5420 (c, ξ)) ga (aux_lem_340 m)).2.1.mono_right nhdsWithin_le_nhds).comp
      t1).norm.eventually_le_const (lt_add_one _), ((AnalyticAt.continuousAt (mem_of_subalgebra_complex_lem_2 (aux_sym_5420 (c, ξ)) D.y₀)).tendsto.comp
        t1).norm.eventually_const_le (half_lt_self aux_sym_3336)] with w m1 aux_sym_1112 aux_sym_9946 z hz
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + c := ⟨_, (sub_add_cancel z c).symm⟩
    have := hC _ (aux_lem_340 m1).1 aux_sym_1112 z' _ (by simpa only [add_sub_cancel_right] using ci _ hz)
      ((sp c w m1 z' _).2 (aux_lem_340 (ex _ hz w m1)))
    have n1 : 1 + ‖z'‖ ≤ (1 + ‖c‖) * (1 + ‖z' + c‖) := by
      nlinarith [norm_le_add_norm_add z' c, mul_nonneg (norm_nonneg c) (norm_nonneg (z' + c))]
    rw [show D.aux_sym_9256 (G (z' + c, w)) D.y₀ = _ by rw [ad, (aux_sym_1371 _ m1).2.1], mul_pow, ← div_div, norm_div, norm_pow,
      div_mul_eq_mul_div, mul_assoc, ← mul_pow]
    exact div_le_div₀ (by positivity) (this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n1 e) C0))
      (by positivity) (pow_le_pow_left₀ (by positivity) aux_sym_9946 k)
  refine ⟨Θ, aux_sym_8407, fun x hx m z y hz t => ?_, fun aux_sym_1945 => aux_sym_5404 fun z hz ξ m j => ?_⟩
  · have t' := (aux_sym_3262 x hx _ (c2 x hx).1.symm z y).1 t
    rw [aux_sym_6691 z hz _ m, aux_lem_30529 aux_sym_1524 aux_sym_4150 (ga _) t', eq_of_complex_lem_1033 _ x, show D.e2 (a.aux_sym_4347 z) * D.e2 (D.co D.y₀ x) =
      G (z, D.co D.y₀ x) by simp only [hG, (c2 x hx).1], div_mul_cancel₀ _ (pow_ne_zero _ (aux_sym_1371 _ ⟨y, t'⟩).1)]
  · have m1 := ex z hz ξ m
    have := (aux_sym_1945 a _ (aux_lem_340 m1).1 j (fun t => aux_sym_489 D.y₀ (G ((Pi.single j (I * t) : Fin a.m → ℂ) + z, ξ))) fun t ht => by
      obtain ⟨y, t'⟩ := a.pos (Pi.single j (I * t)) (fun i => by by_cases e : i = j <;> simp [e, ht]) _ (aux_lem_340 m1).1
      exact (sp z ξ m1 (Pi.single j (I * t)) _).2 (aux_lem_340 ⟨y, (sp z ξ m1 (Pi.single j (I * t)) y).1 t'⟩)).div_const
          (D.aux_sym_9256 (G (z, ξ)) D.y₀ ^ k)
    rw [zero_div] at this
    exact this.congr fun t => by rw [div_div, ← mul_pow, ← (aux_sym_1371 _ m1).2.1, ← ad]

theorem aux_lem_11424 (aux_sym_1524 : auxDef_11238) (cn : auxDef_10560) : auxDef_9742 := by
  intro D k f aux_sym_5270 ⟨C, hC⟩ a x hx j y hy
  obtain ⟨c1, -, -, c2, B, b, aux_sym_10146, -⟩ := cn D
  obtain ⟨p, hp⟩ := aux_decl_80 a (aux_sym_6806 D x) (Pi.single j 1) x
  have z0 : a.aux_sym_4347 0 = 0 := by simp [AuxStruct54.AuxNs3719.aux_sym_4347]
  have d : 0 < p.degree := not_le.1 fun h => by
    obtain ⟨v, aux_sym_6589⟩ : ∃ v : aux_sym_3583 D.n ℝ, v = fun i => (a.N j i : ℝ) := ⟨_, rfl⟩
    have fix : ∀ s : ℝ, x = (1 + s • ad D.L ℝ v + (2⁻¹ * s ^ 2) • ad D.L ℝ v ^ 2) *ᵥ x := fun s => by
      obtain ⟨y, t⟩ := a.pos ((s : ℂ) • Pi.single j 1) (fun i => by by_cases e : i = j <;> simp [e]) x hx
      have e1 := norm_eq_of_complex_lem_15 aux_sym_1524 a cn hx t
      have e2 : ‖p.eval (s : ℂ)‖ = ‖p.eval 0‖ := by rw [Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [show -star ((s : ℂ) • Pi.single j 1 : Fin a.m → ℂ) + (s : ℂ) • Pi.single j 1 = 0 by
        ext i; by_cases e : i = j <;> simp [e], z0, aux_eq_lem_1009, mul_one, ← aux_decl_156] at e1
      rw [hp, hp, zero_smul, z0, aux_eq_lem_1009, mul_one, ← aux_decl_156, (c1 _ (of_complex_lem_42 aux_sym_1524 a _) x hx y t).2.1, norm_mul] at e2
      obtain rfl : x = y := by_contra fun c => (c2 x hx y t.1 c).ne (mul_left_cancel₀ (aux_sym_10146 x hx).1.ne' (by
        linear_combination (‖D.aux_sym_9256 (aux_sym_6806 D x) y‖ ^ 2) * e1 - aux_decl_156 D y * (aux_decl_156 D x + ‖D.aux_sym_9256 (aux_sym_6806 D x) y‖ *
          ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 ((s : ℂ) • Pi.single j 1))) x‖) * e2))
      refine aux_eq_lem_5899 (show complexDef_122 D (ofRealHom.mapMatrix _) x x from ?_)
      convert (show complexDef_122 D (D.e2 (a.aux_sym_4347 ((s : ℂ) • Pi.single j 1))) x x from t) using 1
      rw [show a.aux_sym_4347 ((s : ℂ) • Pi.single j 1) = (s : ℂ) • aux_sym_135 v by
        rw [AuxStruct54.AuxNs3719.aux_sym_4347, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), aux_sym_6589]; ext i; simp [aux_sym_135], AuxStruct54.e2, L.aux_sym_8511, smul_pow,
        show ad D.L ℂ (aux_sym_135 v) = ofRealHom.mapMatrix (ad D.L ℝ v) from N.MatrixDetNs5.aux_eq_lem_5369 v, ← map_pow, map_add, map_add, map_one]
      congr 1
      · congr 1; ext; simp
      · ext; simp [mul_assoc]
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [add_mulVec, smul_mulVec, one_mulVec] at h1 h2
    have h3 : ad D.L ℝ x *ᵥ v = 0 := by
      rw [L.aux_eq_lem_10312, neg_eq_zero]; linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1
    have h4 := (P.aux_sym_283 hx).2.dotProduct_mulVec_pos (x := v) fun e => a.ind.ne_zero j (funext fun i =>
      Int.cast_eq_zero.1 (congrFun (aux_sym_6589.symm.trans e) i))
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.trace_eq_lem_82, (isNilpotent_trace_of_isNilpotent ⟨2, by
        rw [sq, ← mul_assoc, aux_sym_6589, aux_eq_lem_15097, ← map_mul, ← map_mul, (a.aux_sym_1126 j j j).2, map_zero, zero_mul]⟩).eq_zero,
      neg_zero] at h4
    exact lt_irrefl _ h4
  have t1 : Tendsto (fun t : ℝ => ‖p.eval (2 * I * t)‖ ^ k) atTop atTop := (tendsto_pow_atTop aux_sym_5270.ne').comp
    (p.tendsto_norm_atTop d (by
      simp only [norm_mul, norm_I, norm_real, mul_one]
      exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp)))
  refine squeeze_zero_norm' (a := fun t : ℝ => √(C / ‖p.eval (2 * I * t)‖ ^ k)) ?_ (by
    simpa only [Real.sqrt_zero] using ((tendsto_const_nhds (x := C)).div_atTop t1).sqrt)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e := norm_eq_of_complex_lem_15 aux_sym_1524 a cn hx (hy t ht)
  have aux_sym_6713 := (aux_sym_10146 _ (hy t ht).1).1
  rw [show -star (Pi.single j (I * t) : Fin a.m → ℂ) + Pi.single j (I * t) = (2 * I * t) • Pi.single j 1 by
    ext i; by_cases e : i = j <;> simp [e]; ring, ← hp] at e
  refine Real.le_sqrt_of_sq_le ?_
  rw [← e, norm_div, norm_pow, div_pow, mul_pow, pow_right_comm, ← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos aux_sym_6713 k)).2 (hC _ (hy t ht).1)) (pow_nonneg (sq_nonneg _) _)

end aux_sym_6671.aux_sym_10665.Y

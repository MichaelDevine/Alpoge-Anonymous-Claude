import Proofs.MvPolynomial.MvpolyPolyMatrix236
import Proofs.Convex.ConvexMvpolyMatrix3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.J
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.W (aux_decl_266 aux_decl_190 Int AuxNs292 auxDef_194 aux_sym_8415 auxDef_2239 AuxStruct50 AuxNs79 aux_sym_2804 AuxNs5263 aux_sym_995 aux_sym_4831 aux_sym_10481 aux_sym_3402 aux_sym_816 aux_sym_1372 matrixDef_334)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230 aux_sym_911)
open aux_sym_6671.N.MatrixDetNs5 (subalgebraComplexAnalyticDef_2)
open MvPolynomial (eval aeval IsHomogeneous)
open aux_sym_9078.aux_sym_3096
open aux_sym_9078 (ex)
variable {D : AuxStruct54} {M k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} {x y : aux_sym_3583 D.n ℝ}

theorem aux_eq_lem_835 {g g' J : ℝ} (p : 0 ≤ J) (e : g' * J ^ 2 = g) : √(g ^ k) = J ^ k * √(g' ^ k) := by
  rw [← e, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), mul_comm]
theorem aux_eq_lem_3502 (cn : auxDef_10560) (h : D.AuxStruct153 M k f) {γ} (i : γ ∈ D.aux_sym_5807 M) (m : y ∈ D.X) : aux_sym_2804 D k f (aux_sym_47 γ y) = aux_sym_2804 D k f y := by
  rw [W.aux_sym_2804, W.aux_sym_2804, h.2 γ i y m, aux_eq_lem_835 (norm_nonneg _) (aux_sym_8275 cn (aux_sym_298.aux_sym_9507.aux_lem_7335 i) m).2.2, norm_mul, norm_pow, mul_left_comm, mul_assoc]; rfl
theorem aux_lem_29221 {Z Z' : ℕ} (h : AuxNs5263 D Z y) (l : Z ≤ Z') : AuxNs5263 D Z' y := ⟨h.1, fun a n => (h.2 a n).trans
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) ((aux_sym_122.aux_lem_24295 h.1).posSemidef.dotProduct_mulVec_nonneg _))⟩
theorem norm_le_lem_124 (ch : N.aux_sym_8136) (cn : auxDef_10560) (aux_sym_6249 : aux_sym_4547) (h : D.AuxStruct153 3 k f) (u : aux_sym_9538 D k f) (a : D.AuxNs3719) : ∃ C : ℝ, ∀ y ∈ a.set, ‖f y‖ ≤ C := by
  obtain ⟨η, aux_sym_5940, O, -, o', -, H⟩ := aux_sym_6249 D 3 a a.K three_pos a.aux_sym_1588.1 a.aux_sym_1588.2
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  have cS := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).prod (a.aux_sym_1588.1.image_of_continuousOn (((ch D).1 _ aux_sym_4150).1.mono a.aux_sym_1588.2))
  have aux_sym_6682 := Set.prod_mono (AuxNs317.aux_sym_60 (m := a.m) three_pos aux_sym_5940) o'
  obtain ⟨C, hC⟩ := cS.exists_bound_of_continuousOn (a1.continuousOn.mono aux_sym_6682)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS (f := Θ) fun p hp =>
    let ⟨K, t, ht, l⟩ := (a1 p (aux_sym_6682 hp)).contDiffAt.exists_lipschitzOnWith
    ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, l⟩
  obtain ⟨C₂, p₂, g2⟩ := norm_le_lem_140 (D := D) cn
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j, ‖fun i => (a.N j i : ℂ)‖ := ⟨_, rfl⟩
  have aux_sym_2105 : 0 ≤ A := hA ▸ by positivity
  refine ⟨(|C| + K) * (C₂ * (1 + A) ^ (D.n * 2)) ^ k * ((D.n * 2 * k).factorial * Real.exp 1), fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.aux_sym_4347 fun j => I * t j‖ ≤ ‖t‖ * A := by
    rw [hA, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul, norm_mul, norm_I, one_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm t j) (norm_nonneg _)
  have aux_sym_6544 := (g2 _ x (a.aux_sym_1588.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.aux_sym_4347 fun j => I * t j‖ ≤ (1 + A) * (1 + ‖t‖) by nlinarith [norm_nonneg t]) _) p₂)
  have e := a2 x (a.aux_sym_1588.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 aux_sym_5940).trans_le (z j)) tr
  have m := AuxNs317.aux_lem_15541 three_pos z
  have aux_sym_1323 : ∀ j, ‖(fun j => ex (I * t j / (2 * (3 : ℕ)))) j‖ ≤ Real.exp (-t j) := fun j => by
    rw [show (fun j => ex (I * t j / (2 * (3 : ℕ)))) j = exp (-(Real.pi * t j / 3) : ℝ) from congrArg exp (by
      push_cast; linear_combination Real.pi * t j / 3 * I_mul_I), norm_exp_ofReal]
    exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (t0 j)])
  generalize (fun j => ex (I * t j / (2 * (3 : ℕ)))) = q at e m aux_sym_1323
  have n1 : ‖Θ (q, D.co D.y₀ x)‖ ≤ (|C| + K) * Real.exp (-‖t‖) := by
    rcases isEmpty_or_nonempty (Fin a.m) with _ | _
    · rw [Subsingleton.elim t 0, norm_zero, neg_zero, Real.exp_zero, mul_one]
      exact (hC _ ⟨m, x, hx, rfl⟩).trans ((le_abs_self C).trans (le_add_of_nonneg_right K.2))
    obtain ⟨j, hj⟩ := Finite.exists_max t
    have m' : (Function.update q j 0, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
      ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 (aux_sym_2698 (‖·‖ ≤ 1)
        (fun i => (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 m)) (by simp) j)), x, hx, rfl⟩
    have d : dist q (Function.update q j 0) ≤ ‖q j‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun i => by
      rcases eq_or_ne i j with rfl | n
      exacts [by simp, by simp [Function.update_of_ne n]]
    have := hK.dist_le_mul (q, D.co D.y₀ x) ⟨m, x, hx, rfl⟩ _ m'
    rw [a3 u _ (aux_sym_6682 m') ⟨j, Function.update_self ..⟩, dist_zero_right, dist_prod_same_right] at this
    exact this.trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg C)) (d.trans ((aux_sym_1323 j).trans (Real.exp_le_exp.2 (neg_le_neg
      ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (hj i)))))) dist_nonneg (by positivity))
  have aux_sym_1186 := mul_le_mul_of_nonneg_right ((div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (1 + ‖t‖) (by positivity)
    (D.n * 2 * k))) (Real.exp_pos (-‖t‖)).le
  rw [mul_assoc (_ : ℝ), ← Real.exp_add, add_neg_cancel_right] at aux_sym_1186
  rw [← e, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) aux_sym_6544 k) (by positivity) (by positivity)).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left aux_sym_1186 (by positivity)))
  generalize 1 + A = u, 1 + ‖t‖ = v, |C| + K = w
  ring
theorem aux_lem_18513 (ch : N.aux_sym_8136) (cn : auxDef_10560) (aux_sym_6249 : aux_sym_4547) (aux_sym_3836 : AuxNs317.auxDef_7998) (h : D.AuxStruct153 3 k f) (u : aux_sym_9538 D k f) :
    BddAbove (aux_sym_2804 D k f '' D.X) := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨𝒞, f1, f2, -⟩ := aux_sym_3836 D 3 three_pos dvd_rfl
  choose C hC using norm_le_lem_124 ch cn aux_sym_6249 h u
  obtain ⟨C', hC'⟩ := (f1.image C).bddAbove
  refine ⟨C', Set.forall_mem_image.2 fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  rw [← aux_eq_lem_3502 cn h i m]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (norm_nonneg _)
    (c0 _ (aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 i) m)).2.1))).trans ((hC a _ q).trans (hC' ⟨a, ha, rfl⟩))

theorem aux_lem_17079 (W : Submodule ℝ (aux_sym_3583 D.n ℝ)) (h : ∀ x ∈ W, x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, ad D.L ℝ v *ᵥ x ∈ W) : W = ⊥ := by
  let S : Submodule ℝ (aux_sym_3583 D.n ℝ) := ⨅ x ∈ W, W.comap (ad D.L ℝ x).mulVecLin
  have ms : ∀ v, v ∈ S ↔ ∀ x ∈ W, ad D.L ℝ v *ᵥ x ∈ W := fun v => by
    simp only [S, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, aux_eq_lem_10312 v, neg_mem_iff]
  have u : IsUnit (aux_sym_9261 D.L ℝ).det := (det_ne_zero_lem_7 D.mem).isUnit
  have aux_sym_3129 := (ms _).1 ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S D.y₀).1 fun φ q => by
    obtain ⟨z, hz⟩ : ∃ z, ∀ v, φ v = z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v := ⟨(fun i => φ (Pi.single i 1)) ᵥ* (aux_sym_9261 D.L ℝ)⁻¹, fun v => by
      rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ u, vecMul_one]
      conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (mul_comm _ _)⟩
    have sk : ∀ a b c, a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ ad D.L ℝ b *ᵥ c = -((ad D.L ℝ b *ᵥ a) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ c) := fun a b c => by
      rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right (aux_eq_zero_lem_1453 b), neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
    have aux_sym_4960 : ∀ a b, a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ b = b ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ a := fun a b => by rw [trace_eq_lem_82, trace_eq_lem_82, trace_mul_comm]
    have e : aux_sym_9261 D.L ℝ * (ad D.L ℝ D.y₀ * ad D.L ℝ z * ad D.L ℝ D.y₀) = 0 := aux_lem_10768 fun a b => by
      have := (Submodule.mem_dualAnnihilator φ).1 q _ ((ms (ad D.L ℝ (ad D.L ℝ D.y₀ *ᵥ b) *ᵥ ad D.L ℝ D.y₀ *ᵥ a)).2 fun x m => by
        rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        exact sub_mem ((h _ ((h x m).2 _ ⟨a, rfl⟩)).2 _ ⟨b, rfl⟩) ((h _ ((h x m).2 _ ⟨b, rfl⟩)).2 _ ⟨a, rfl⟩))
      rw [hz, sk, neg_eq_zero, aux_sym_4960] at this
      simp only [← mulVec_mulVec, zero_mulVec, dotProduct_zero]
      rw [sk, aux_eq_lem_10312 z, mulVec_neg, dotProduct_neg, this, neg_neg]
    rw [((isUnit_iff_isUnit_det _).2 u).mul_right_eq_zero] at e
    rw [hz, trace_eq_lem_82, ← neg_eq_zero, ← trace_neg, ← mul_neg, ← D.mem.1, pow_succ, ← mul_assoc, trace_mul_comm, pow_two, ← mul_assoc,
      ← mul_assoc, e, zero_mul, trace_zero])
  refine eq_bot_iff.2 fun x m => by_contra fun n => ((aux_sym_122.aux_lem_24295 (aux_sym_4150 (D := D))).dotProduct_mulVec_pos n).ne' ?_
  have m' : L.aux_sym_2332 D.L D.y₀ *ᵥ x ∈ W := by
    rw [L.aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem m (W.smul_mem _ (aux_sym_3129 _ (aux_sym_3129 x m)))
  have := (h _ (add_mem m m')).1
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, (h _ m).1, (h _ m').1, trace_eq_lem_82, trace_mul_comm, ← trace_eq_lem_82] at this
  rw [star_trivial, aux_sym_122.aux_lem_31129]
  linarith
theorem aux_lem_5152 (cn : auxDef_10560) (tr : aux_sym_10769) (aux_sym_4494 : auxDef_8510) (nd : aux_sym_3402) {D₀ : AuxStruct54} (s₀ : auxDef_194 D₀) (n : ℕ) : ∃ c : ℕ, ∀ (D : AuxStruct54) ι (X Z k : ℕ) f, auxDef_194 D →
    D.n ≤ n → aux_sym_8415 D₀ D ι X X → 0 < k → f ∈ D.aux_sym_4913 → (∀ y ∈ D.X, aux_sym_2804 D k f y ≤ 1) → ∀ x, AuxNs5263 D Z x →
      ∃ y, AuxNs5263 D ((X + 2) ^ c) y ∧ aux_sym_2804 D k f x ≤ (X + Z + 2) ^ (c * k) * aux_sym_2804 D k f y := by
  suffices H : ∀ m, ∃ c : ℕ, ∀ (D : AuxStruct54) ι (X Z k : ℕ) f, auxDef_194 D → D.n = m → aux_sym_8415 D₀ D ι X X → 0 < k → f ∈ D.aux_sym_4913 →
      (∀ y ∈ D.X, aux_sym_2804 D k f y ≤ 1) → ∀ x, AuxNs5263 D Z x →
        ∃ y, AuxNs5263 D ((X + 2) ^ c) y ∧ aux_sym_2804 D k f x ≤ (X + Z + 2) ^ (c * k) * aux_sym_2804 D k f y by
    choose c hc using H
    obtain ⟨e, he⟩ := Finite.exists_le fun m : Fin (n + 1) => c m
    refine ⟨e, fun D ι X Z k f a b d p q r x t => (hc _ D ι X Z k f a rfl d p q r x t).imp fun y o => ?_⟩
    have l : c D.n ≤ e := he ⟨_, Nat.lt_succ_of_le b⟩
    exact ⟨aux_lem_29221 o.1 (Nat.pow_le_pow_right (by omega) l), o.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_cast; omega) (Nat.mul_le_mul_right _ l)) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))⟩
  intro m
  by_cases q : ∃ (D₁ : AuxStruct54) (ι₁ : _) (X₁ : ℕ), auxDef_194 D₁ ∧ D₁.n = m ∧ aux_sym_8415 D₀ D₁ ι₁ X₁ X₁
  swap
  · exact ⟨0, fun D ι X _ _ _ a b d => (q ⟨D, ι, X, a, b, d⟩).elim⟩
  obtain ⟨D₁, ι₁, X₁, s₁, rfl, b₁⟩ := q
  have fx : aux_sym_4831 D₁ 1 = D₁.X := Set.ext fun y => and_iff_left (one_mulVec y)
  obtain ⟨c, hc⟩ := nd D₁ 1 1 ⟨⟨by simp, by simp⟩, by simp⟩ (mul_one _) (one_mulVec _) (fun W h => aux_lem_17079 W fun x m =>
    ⟨(h x m).2.1, fun v p => (h x m).2.2 v p (one_mulVec v)⟩) (fun z => s₁.1 (by rw [← one_mulVec D₁.y₀, z, zero_mulVec]))
    (mul_one _) (by simp)
  refine ⟨c, fun D ι X Z k f a b d p o r x t => ?_⟩
  obtain ⟨g, aux_sym_4077, -⟩ := aux_sym_4494 D₀ D₁ ι₁ D ι _ _ _ _ s₀ s₁ a b₁ d b.symm
  obtain ⟨t1, -, -, t2, j, aux_sym_7167, -, aux_sym_4350, -⟩ := tr D₁ D g aux_sym_4077
  obtain ⟨_, _, c0, -⟩ := (cn D₁).2.2.2.2
  have aux_sym_3336 : ∀ y ∈ D₁.X, j y ≠ 0 := fun y m z => (c0 y m).1.ne' (by rw [← (aux_sym_4350 y m).1, z]; simp)
  have e : ∀ y ∈ D₁.X, aux_sym_2804 D₁ k (fun y => f (g *ᵥ y) / j y ^ k) y = aux_sym_2804 D k f (g *ᵥ y) := fun y m => by
    rw [W.aux_sym_2804, W.aux_sym_2804, aux_eq_lem_835 (norm_nonneg _) ((mul_comm _ _).trans (aux_sym_4350 y m).1), norm_div, norm_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 (aux_sym_3336 y m)))]
  obtain ⟨x, m, rfl⟩ := t1.surjOn t.1
  rw [fx] at hc
  obtain ⟨y, m', aux_sym_1323, aux_sym_1492⟩ := hc D g X Z k _ a aux_sym_4077 (fun ω q => Submodule.subset_span ⟨1, by simp [auxDef_2239], ext_iff_mulVec.2 fun v => by
    obtain ⟨v, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (aux_sym_4077.1.trans (aux_sym_4077.2.1.trans (Module.finrank_fin_fun ℝ).symm))).ge (Submodule.mem_top (x := v))
    rw [aux_sym_1372, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec, mulVecLin_apply, mulVec_mulVec, q, Matrix.mul_one]⟩)
    d.2.2.2.2.1 p (aux_lem_2751 ((t2 f).1 o.1) aux_sym_7167.1 aux_sym_3336 k) (fun y m => (e y m).trans_le (r _ (t1.mapsTo m))) x m t
  exact ⟨_, aux_sym_1323, e x m ▸ e y m' ▸ aux_sym_1492⟩

theorem aux_sym_7090 (aux_sym_1912 : aux_sym_9078.aux_sym_5345) (n : ℕ) : ∃ C : ℕ, ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := by
  choose C hC using fun e => aux_sym_1912 e (ball 0 1) (closedBall 0 (1 / 2)) (fun x => max (1 / 2) (2 * ‖x‖)) isOpen_ball
    (isCompact_closedBall _ _) (closedBall_subset_ball one_half_lt_one) (by fun_prop) fun _ _ => lt_max_of_lt_left one_half_pos
  obtain ⟨c, hc⟩ := Finite.exists_le fun e : Fin (n + 1) => C e
  refine ⟨c, fun e l m => (hC e m).imp fun E ⟨a, b, h⟩ => ⟨a, b.trans (Nat.mul_le_mul_right _ (hc ⟨e, Nat.lt_succ_of_le l⟩)),
    fun f s d z q x p => ?_⟩⟩
  have s0 := (norm_nonneg _).trans (q 0 (mem_ball_self one_pos))
  have : ∀ j : ℕ, (∀ x ∈ ball 0 1, ‖f x‖ ≤ s * 2 ^ j * max (1 / 2) (2 * ‖x‖) ^ m) →
      ‖f x‖ ≤ s * 2 ^ 0 * max (1 / 2) (2 * ‖x‖) ^ m := fun j => by
    induction j with
    | zero => exact fun h => h x (mem_ball_zero_iff.2 (by linarith))
    | succ j ih => exact fun r => ih fun y o => (le_total ‖y‖ (1 / 2)).elim (fun l => (h f _ d z r y
        (mem_closedBall_zero_iff.2 l)).trans_eq (by ring)) fun l => (q y o).trans (by
          rw [mul_assoc]
          exact le_mul_of_one_le_right s0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
            (one_le_pow₀ (le_max_of_le_right (by linarith)))))
  have := this m fun y o => (q y o).trans (by
    rw [mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_right s0 (one_le_pow₀ (by linarith [le_max_left (1 / 2) (2 * ‖y‖)])))
  rwa [pow_zero, mul_one, max_eq_left (by linarith)] at this
theorem aux_sym_2354 (N l : ℕ) : l ^ N ≤ (N + 1) ^ N * 2 ^ l :=
  (Nat.pow_le_pow_left ((Nat.lt_mul_div_succ l N.succ_pos).le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) N).trans (by
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ N.le_succ).trans (Nat.div_mul_le_self _ _))))
theorem norm_eq_lem_113 (cn : auxDef_10560) (aux_sym_2468 : aux_sym_8323) (m : x ∈ D.X) (m' : y ∈ D.X) : aux_sym_2804 D k f x = ‖aux_sym_3836 D k f y x‖ * √(aux_sym_7793 D x y ^ k) := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have a := (c0 y m').1
  have b := norm_pos_iff.2 ((aux_sym_2468 D y m').2.2.1 x m).2.1
  have := aux_eq_lem_835 (k := k) b.le (div_mul_cancel₀ (aux_decl_156 D x * aux_decl_156 D y) (pow_pos b 2).ne')
  rw [mul_pow, Real.sqrt_mul' _ (by positivity)] at this
  rw [W.aux_sym_2804, aux_sym_3836, norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div, mul_assoc, aux_sym_7793,
    ← this, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
theorem aux_decl_367 (cn : auxDef_10560) (aux_sym_2468 : aux_sym_8323) {c c' m : ℕ} (nu : ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < aux_sym_7793 D x y ∧ aux_sym_7793 D x y * (1 + aux_decl_452 D y x / c) ≤ 1 ∧
    1 ≤ aux_sym_7793 D x y * (1 + aux_decl_452 D y x) ^ c) {β χ} (h : AuxStruct76 c' D 1 y (d := aux_decl_190 D) β χ) (o : f ∈ D.aux_sym_4913) (b : ∀ x ∈ D.X, aux_sym_2804 D k f x ≤ 1)
    (g : ∀ s : ℝ, DifferentiableOn ℂ (fun a => aux_sym_3836 D k f y (χ a)) (ball 0 1) → (∀ a ∈ ball 0 1, ‖aux_sym_3836 D k f y (χ a)‖ ≤ s) →
      ∀ a, ‖a‖ ≤ 1 / 4 → ‖aux_sym_3836 D k f y (χ a)‖ ≤ s * (1 / 2) ^ m) (hx : x ∈ D.X) (q : c' * aux_decl_452 D x y ≤ 1 / 16) :
    aux_sym_2804 D k f x ≤ (2 ^ c) ^ k * (1 / 2) ^ m := by
  have z := mem_ball_self (x := (0 : Fin (aux_decl_190 D) → ℂ)) one_pos
  have hy : y ∈ D.X := h.aux_sym_1139.1 ▸ (h.pt 0 z).1.1
  have d0 : ∀ x, 0 ≤ aux_decl_452 D y x := fun x => (aux_sym_122.aux_lem_24295 hy).posSemidef.dotProduct_mulVec_nonneg _
  have r1 : ∀ x ∈ D.X, aux_sym_7793 D x y ^ k ≤ 1 := fun x m => pow_le_one₀ (nu x m y hy).1.le ((le_mul_of_one_le_right (nu x m y hy).1.le
    (le_add_of_nonneg_right (div_nonneg (d0 x) c.cast_nonneg))).trans (nu x m y hy).2.1)
  obtain ⟨a, ha, rfl⟩ := h.aux_sym_1139.2 x ⟨hx, one_mulVec x⟩ (by rw [((aux_sym_2468 D y hy).2.2.1 x hx).2.2.1]; linarith)
  have n := ((h.pt a ha).2.2 0 z).1
  rw [sub_zero, h.aux_sym_1139.1] at n
  obtain ⟨φ, p1, p2⟩ := ((aux_sym_2468 D y hy).1 _).1 ((aux_sym_10006 D).mul_mem o ((aux_sym_10006 D).pow_mem (mem_of_complex_lem_2 cn (aux_sym_6806 D y)) k)).1
  rw [norm_eq_lem_113 cn aux_sym_2468 hx hy]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (r1 _ hx))).trans (g _ (((p1.comp β.differentiableOn fun a m =>
    ⟨_, (h.pt a m).1.1, (h.pt a m).2.1⟩).mul_const _).congr fun a m => (div_eq_mul_inv _ _).trans (congrArg (· * _)
      ((p2 _ (h.pt a m).1.1).trans (congrArg φ (h.pt a m).2.1)))) (fun a m => ?_) a (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2)
  have m' := (h.pt a m).1.1
  have d1 := ((h.pt 0 z).2.2 a m).2
  rw [h.aux_sym_1139.1, zero_sub, norm_neg] at d1
  have e := (norm_eq_lem_113 cn aux_sym_2468 m' hy).symm.trans_le (b _ m')
  have aux_sym_6612 := (nu _ m' y hy).1
  have r2 := one_le_pow₀ ((nu _ m' y hy).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (d0 _))
    (show _ ≤ (2 : ℝ) by nlinarith [mem_ball_zero_iff.1 m, norm_nonneg a]) c) aux_sym_6612.le)) (n := k)
  refine (le_mul_of_one_le_right (norm_nonneg _) r2).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (pow_le_of_le_one (by positivity) (r1 _ m') two_ne_zero)) (norm_nonneg _)).trans e)
theorem complex_le_lem_11 (cn : auxDef_10560) (h : D.AuxStruct153 3 k f) (b : BddAbove (aux_sym_2804 D k f '' D.X)) (m : x ∈ D.X) (n : f x ≠ 0) : ∃ a : ℂ,
    D.AuxStruct153 3 k (a • f) ∧ (∀ y ∈ D.X, aux_sym_2804 D k (a • f) y ≤ 1) ∧ ∃ y ∈ D.X, 1 / 2 < aux_sym_2804 D k (a • f) y := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have l := fun y m => le_csSup b ⟨y, m, rfl⟩
  have p := (mul_pos (norm_pos_iff.2 n) (Real.sqrt_pos.2 (pow_pos (c0 x m).1 k))).trans_le (l x m)
  obtain ⟨_, ⟨y, q, rfl⟩, r⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨x, m⟩) (half_lt_self p)
  generalize sSup (aux_sym_2804 D k f '' D.X) = S at l p r
  have e : ∀ y, aux_sym_2804 D k ((S : ℂ)⁻¹ • f) y = aux_sym_2804 D k f y / S := fun y => by
    rw [W.aux_sym_2804, W.aux_sym_2804, Pi.smul_apply, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg p.le, mul_assoc, div_eq_inv_mul]
  exact ⟨(S : ℂ)⁻¹, ⟨(aux_sym_10006 D).smul_mem h.1 _, fun γ i y m => by simp only [Pi.smul_apply, smul_eq_mul, h.2 γ i y m]; ring⟩,
    fun y m => (e y).trans_le ((div_le_one p).2 (l y m)), y, q, ((lt_div_iff₀ p).2 (by linarith)).trans_eq (e y).symm⟩
theorem aux_le_lem_4424 {A : ℝ} {a b c K : ℕ} (p : 0 ≤ A) (h : A ≤ 2 ^ a) (q : 0 < K) :
    A ^ (c * K) * ((2 ^ b) ^ K * (1 / 2) ^ ((a * c + b + 1) * K)) ≤ 1 / 2 := by
  have : A ^ c * (2 ^ b * (1 / 2) ^ (a * c + b + 1)) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h c)
    (by positivity)).trans_eq (by rw [← pow_mul, ← mul_assoc, ← pow_add, pow_succ, ← mul_assoc, ← mul_pow]; norm_num)
  rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  exact (pow_le_of_le_one (by positivity) (this.trans one_half_lt_one.le) q.ne').trans this
theorem aux_le_lem_6716 {j S c m e n l k V : ℕ} (a : e ≤ n) (b : j ≤ S * (m + 1) ^ e) (d : m + 1 ≤ c * l * (k + 1)) (h : 2 ^ l ≤ V * (k + 1)) :
    j ^ 2 ≤ S ^ 2 * (c * (2 * n + 1)) ^ (2 * n) * V * (k + 1) ^ (2 * e + 1) :=
  calc j ^ 2 ≤ (S * ((c * l) ^ n * (k + 1) ^ e)) ^ 2 := Nat.pow_le_pow_left (b.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left d e).trans
        ((mul_pow _ _ _).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun z => by simp [z] at d) a)))))) 2
    _ = S ^ 2 * c ^ (2 * n) * (k + 1) ^ (2 * e) * l ^ (2 * n) := by generalize k + 1 = u; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ ((aux_sym_2354 _ _).trans (Nat.mul_le_mul_left _ h))).trans_eq (by
      generalize k + 1 = u, 2 * n + 1 = v; ring)

theorem aux_lem_16068 (ch : N.aux_sym_8136) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (cn : auxDef_10560) (aux_sym_6249 : aux_sym_4547) (aux_sym_2926 : auxDef_9742) (co : AuxNs317.auxDef_7998) (aux_sym_1912 : aux_sym_9078.aux_sym_5345) : auxDef_7780 := by
  intro tr aux_sym_2468 _ nu hl aux_sym_4494 aux_sym_5344 aux_sym_7769 nd aux_sym_8905 aux_sym_1771 D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := aux_lem_5152 cn tr aux_sym_4494 nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := aux_sym_5344 n
  obtain ⟨h_step_17870, h_step_51510⟩ := aux_sym_7769 n
  obtain ⟨c₆, h_step_8006⟩ := aux_sym_8905 n
  obtain ⟨h_step_6337, h_step_40376⟩ := aux_sym_1771 n
  obtain ⟨h_step_28687, h_step_26739⟩ := aux_sym_7090 aux_sym_1912 n
  obtain ⟨h_step_15014, h_step_29318⟩ : aux_sym_5800 fun W => W + (W + 3) ^ h_step_17870 := by pb
  obtain ⟨e, he⟩ : aux_sym_5800 fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ h_step_6337 * h_step_28687) ^ 2 * ((h_step_15014 * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := by pb
  refine ⟨e, fun D ι X k j f aux_sym_2891 hn aux_sym_10091 a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := aux_sym_10091.2.2.2.2.1
  have aux_sym_7635 : D.AuxNs199 D 1 := (show aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (aux_sym_298.aux_sym_9507.aux_lem_7335 (D.aux_sym_5807 3).one_mem)
  have aux_sym_9054 : ∀ B, 0 < B → matrixDef_334 B (1 : aux_sym_5046 D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : AuxNs5727 D (D.aux_sym_5807 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn aux_sym_2891 dt 1 1 _ aux_sym_7635 (aux_sym_9054 1 one_pos) (aux_sym_773.ge aux_sym_4150)
  beta_reduce
  obtain ⟨u₀, u1, aux_sym_8753, aux_sym_10939⟩ := h_step_8006 D X hn aux_sym_2891 dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have aux_sym_5336 : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 aux_sym_8753 aux_sym_10939 aux_sym_5336 ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := aux_sym_10939 y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 aux_sym_5336) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have h_step_45198 := aux_sym_2926 D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ aux_decl_156 D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (aux_sym_8753 y m) 2⟩
  obtain ⟨s, s1, s2⟩ := h_step_40376 D X hn aux_sym_2891 dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, AuxStruct76 c₃ D 1 p (d := aux_decl_190 D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : aux_decl_190 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have aux_sym_3055 := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have aux_sym_2416 := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at aux_sym_3055 aux_sym_2416
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, aux_sym_7858⟩ := h_step_26739 _ en (((l + 1) * h_step_15014 * c₁ + c₂ + 1) * (k + k₀))
  refine aux_le_lem_6716 (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ h_step_6337) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (h_step_15014 * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.AuxStruct153 3 k fun x => ∑ i, u i * f i x := aux_iff_lem_1079.1 (sum_lem_197 (fun i => aux_lem_14809 le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (aux_sym_4779 aux_sym_10256 _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, aux_sym_2616⟩ := complex_le_lem_11 cn (aux_lem_6664 g u1) (aux_lem_18513 ch cn aux_sym_6249 co (aux_lem_6664 g u1) (AuxNs317.aux_lem_19330 aux_sym_6249 three_pos g h_step_45198)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 aux_sym_2616 v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F aux_sym_2891 hn aux_sym_10091 K0 f1.1 f2 x (by_contra fun aux_sym_4826 => (aux_sym_2616.trans_le (h_step_51510 D X hn aux_sym_2891 dt _ 1 1 1 _ 1 F l1 aux_sym_7635
    (mul_one _) (aux_sym_9054 1 one_pos) K0 (aux_lem_14809 le_rfl f1) (fun y m => f2 y m.1) x (aux_sym_773.ge m) aux_sym_4826)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y aux_sym_7635 (aux_sym_9054 _ (by omega)) (aux_sym_773.ge t.1).2 (aux_lem_29221 t (Nat.le_add_right _ _))
  have := aux_decl_367 cn aux_sym_2468 (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => aux_sym_7858 _ r d
    fun a o => by rw [aux_sym_3836, v0 p hp a o, zero_mul, zero_div]) (aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [aux_eq_lem_3502 cn f1 i t.1] at this
  refine (aux_sym_2616.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (aux_le_lem_4424 (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((h_step_29318 (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left aux_sym_3055.le _))

end aux_sym_6671.aux_sym_10278.J

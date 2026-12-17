import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix81
import Proofs.MvPolynomial.MvpolyMatrixDetEq76

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9728
open Matrix MvPolynomial Filter Topology Asymptotics

section h_step_7773
open Complex Metric
open aux_sym_7836 (aux_sym_83)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem sum_of_filter_lem {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def AuxNs5414 (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem AuxNs5414.mul (h : AuxNs5414 φ v m) (c : ContinuousAt ψ v) : AuxNs5414 (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem AuxNs5414.aux_decl_448 (h : AuxNs5414 (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : AuxNs5414 φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem AuxNs5414.aux_lem_478 (h : AuxNs5414 φ v (m + 1)) : AuxNs5414 φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem complex_deriv_le_of_analytic_lem_3 (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, aux_sym_6612, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, aux_sym_6612, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem complex_deriv_iff_of_analytic_lem_2 (a : AnalyticAt ℂ φ v) :
    AuxNs5414 φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, AuxNs5414 (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, aux_sym_6612, C0, b⟩ := complex_deriv_le_of_analytic_lem_3 a h
    refine .of_bound (2 * C * 2 ^ (m + 1)) (mem_of_superset (ball_mem_nhds v (half_pos aux_sym_6612)) fun w q => ?_)
    refine ((fderiv ℂ φ w).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one, norm_pow, norm_norm]
    refine ge_of_tendsto (((by fun_prop : Continuous fun ρ : ℝ => 2 * C * 2 ^ (m + 1) * ρ ^ m).tendsto ‖w - v‖).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi ‖w - v‖))) (mem_of_superset (Ioo_mem_nhdsGT (mem_ball_iff_norm.1 q)) fun ρ l => ?_)
    have aux_sym_9724 := (norm_nonneg _).trans_lt l.1
    have s : ∀ u ∈ ball w ρ, ‖u - v‖ ≤ 2 * ρ := fun u e => by
      linarith [norm_sub_le_norm_sub_add_norm_sub u w v, mem_ball_iff_norm.1 e, l.1]
    have t := fun u e => b u (mem_ball_iff_norm.2 ((s u e).trans_lt (by linarith [l.2])))
    refine (norm_fderiv_le_div_of_mapsTo_ball (fun u e => (t u e).1.differentiableWithinAt) (fun u e =>
      mem_closedBall_iff_norm.2 (norm_sub_le_of_le ((t u e).2 _ (s u e)) ((t w (mem_ball_self aux_sym_9724)).2 _
        (s w (mem_ball_self aux_sym_9724))))) aux_sym_9724).trans_eq ?_
    field_simp
    ring
  · have : fderiv ℂ φ =O[𝓝 v] fun w => ‖w - v‖ ^ m := (IsBigO.of_norm_le (g := fun w => ∑ i, ‖fderiv ℂ φ w (Pi.single i 1)‖)
      fun w => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => by
        conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
        rw [Finset.sum_mul]
        exact norm_sum_le_of_le _ fun i _ => by
          rw [map_smul, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)).trans
      (sum_of_filter_lem fun i => (h i).norm_left)
    obtain ⟨r, C, aux_sym_6612, C0, b⟩ := complex_deriv_le_of_analytic_lem_3 a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v aux_sym_6612) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : AuxStruct54} (c : AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) {f : aux_sym_3583 D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem aux_iff_lem_695 (h : v ∈ c.Ω) : aux_sym_83 D f (c.pt v) m ↔ AuxNs5414 (fun w => f (c.pt w)) v m := by
  obtain ⟨x, e⟩ := c.bij.1 v h
  refine ⟨fun o => (o.comp_tendsto (tendsto_nhdsWithin_iff.2 ⟨(c.aux_sym_5420.1 v h).continuousAt, (c.op.1.eventually_mem h).mono
    fun w q => (c.bij.1 w q).1⟩)).trans ((c.aux_sym_5420.1 v h).differentiableAt.isBigO_sub.norm_norm.pow m), fun o => ?_⟩
  obtain ⟨F, -, hF⟩ := aux_sym_298.aux_sym_3719.left c
  have d := ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 (F.restrictScalars ℝ) _).comp (aux_sym_298.MvpolyMatrixNs34.analytic_lem hc ce (mem_connectedComponentIn D.mem)
    x)).differentiableAt.isBigO_sub.norm_norm.pow m
  have t := (c.aux_sym_5420.2 _ x).tendsto
  rw [e] at t
  exact ((o.comp_tendsto t).congr' (eventually_mem_nhdsWithin.mono fun y q => congrArg f (c.bij.2 y q).2.1)
    (eventually_mem_nhdsWithin.mono fun y q => congrArg₂ (‖· - ·‖ ^ m) (hF y q).symm ((hF _ x).trans e).symm)).trans
      (d.mono nhdsWithin_le_nhds)
end h_step_7773

section h_step_38596
variable {D : AuxStruct54}

theorem aux_eq_lem_12445 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := by
  unfold aux_sym_47
  rw [mulVec_mulVec]
  have e : (γ⁻¹).1.map (Int.cast : ℤ → ℝ) * γ.1.map (Int.cast : ℤ → ℝ) = 1 := by
    have := (Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℝ)).symm
    rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  rw [e, one_mulVec]

theorem complex_sum_eq_lem_30 (ch : aux_sym_298.AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) {β : Fin (W.aux_decl_190 D) → aux_sym_3583 D.n ℂ} (hβ : W.AuxStruct50 D β)
    {ω : Fin (W.aux_decl_190 D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) (z : Fin ch.N → ℂ) :
    ∃ c : Fin (W.aux_decl_190 D) → ℂ, z = ∑ b, c b • ω b := by
  obtain ⟨li, hN⟩ := lin_indep_complex_eq_lem_2 ch hc ce hβ hω
  let h_step_29220 : (Fin (W.aux_decl_190 D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective h_step_29220 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  obtain ⟨c, hc'⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj z
  exact ⟨c, by rw [← hc']; exact Fintype.linearCombination_apply ℂ ω c⟩

theorem sum_eq_of_complex_lem_48 {N : ℕ} (L : (Fin N → ℂ) →L[ℂ] ℂ) (x : Fin N → ℂ) : L x = ∑ i, x i * L (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

theorem iff_of_complex_lem_76 (ch : aux_sym_298.AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (aux_sym_1335 : aux_sym_2832.aux_sym_5475.complexDef_17) {β : Fin (W.aux_decl_190 D) → aux_sym_3583 D.n ℂ}
    (hβ : W.AuxStruct50 D β) {f : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) :
    aux_sym_7836.aux_sym_83 D f y 0 ∧ ∀ j, aux_sym_7836.aux_sym_83 D f y (j + 1) ↔ f y = 0 ∧ ∀ a, aux_sym_7836.aux_sym_83 D (W.aux_decl_266 D (β a) f) y j := by
  obtain ⟨ω, hω⟩ := complex_eq_lem_663 ch hc ce hβ
  have aux_sym_6589 := (ch.bij.2 y hy).1
  have aux_sym_5223 := (ch.bij.2 y hy).2.1
  have aux_sym_10778 := (aux_sym_298.aux_sym_3719.aux_sym_5811 ch aux_sym_1335 f).1 hf
  have ord : ∀ (g : aux_sym_3583 D.n ℝ → ℂ) m, aux_sym_7836.aux_sym_83 D g y m ↔ AuxNs5414 (fun w => g (ch.pt w)) (ch.cd y) m := fun g m => by
    rw [← aux_iff_lem_695 ch hc ce aux_sym_6589 (f := g) (m := m), aux_sym_5223]
  have h_step_19406 : ∀ a, (fun w => W.aux_decl_266 D (β a) f (ch.pt w)) =ᶠ[𝓝 (ch.cd y)]
      fun w => fderiv ℂ (fun w => f (ch.pt w)) w (ω a) := fun a => by
    filter_upwards [ch.op.1.mem_nhds aux_sym_6589] with w hw
    have hw' := ch.bij.1 w hw
    rw [← hω a, complex_deriv_eq_lem_68 ch hw'.1 _ (by rw [hw'.2]; exact (aux_sym_10778 w hw).differentiableAt), hw'.2]
  refine ⟨?_, fun j => ?_⟩
  · rw [ord]
    exact ((aux_sym_10778 _ aux_sym_6589).continuousAt.tendsto.isBigO_one ℝ).congr_right fun w => (pow_zero _).symm
  · rw [ord, complex_deriv_iff_of_analytic_lem_2 (aux_sym_10778 _ aux_sym_6589)]
    simp only [ord, aux_sym_5223]
    refine and_congr Iff.rfl ⟨fun h a => ?_, fun h i => ?_⟩
    · refine (isBigO_congr (h_step_19406 a) EventuallyEq.rfl).2 ?_
      have e : (fun w => fderiv ℂ (fun w => f (ch.pt w)) w (ω a)) =
          fun w => ∑ i, ω a i * fderiv ℂ (fun w => f (ch.pt w)) w (Pi.single i 1) :=
        funext fun w => sum_eq_of_complex_lem_48 _ _
      rw [e]
      exact sum_of_filter_lem fun i => (h i).mul continuousAt_const
    · obtain ⟨c, hc'⟩ := complex_sum_eq_lem_30 ch hc ce hβ hω (Pi.single i 1)
      have e : (fun w => fderiv ℂ (fun w => f (ch.pt w)) w (Pi.single i 1)) =
          fun w => ∑ b, c b * fderiv ℂ (fun w => f (ch.pt w)) w (ω b) := funext fun w => by
        rw [hc', map_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
      rw [e]
      exact sum_of_filter_lem fun b => AuxNs5414.mul ((isBigO_congr (h_step_19406 b) EventuallyEq.rfl).1 (h b)) continuousAt_const

theorem eq_zero_of_complex_lem_125 (ch : aux_sym_298.AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (aux_sym_1335 : aux_sym_2832.aux_sym_5475.complexDef_17) {f : aux_sym_3583 D.n ℝ → ℂ}
    (hf : D.aux_sym_8435 f) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (h : ∀ j, aux_sym_7836.aux_sym_83 D f y j) : ∀ x ∈ D.X, f x = 0 := by
  have aux_sym_6589 := (ch.bij.2 y hy).1
  have aux_sym_10778 := (aux_sym_298.aux_sym_3719.aux_sym_5811 ch aux_sym_1335 f).1 hf
  have h_step_46450 : ∀ j, AuxNs5414 (fun w => f (ch.pt w)) (ch.cd y) j := fun j => by
    have := (aux_iff_lem_695 ch hc ce aux_sym_6589 (f := f) (m := j)).1
    rw [(ch.bij.2 y hy).2.1] at this
    exact this (h j)
  obtain ⟨p, hp⟩ := aux_sym_10778 _ aux_sym_6589
  have aux_sym_874 : ∀ n (z : Fin ch.N → ℂ), (p n fun _ => z) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ k hk =>
      have h_step_21438 : p.partialSum (k + 1) = fun z => p k fun _ => z := by
        funext z
        refine Finset.sum_eq_single _ (fun b hb hnb => ?_) fun hn => ?_
        · have := Finset.mem_range_succ_iff.mp hb
          simp only [hk b (this.lt_of_ne hnb)]
        · exact False.elim (hn (Finset.mem_range.mpr (lt_add_one k)))
      have h1 := hp.isBigO_sub_partialSum_pow (k + 1)
      rw [h_step_21438] at h1
      have t : Tendsto (fun z : Fin ch.N → ℂ => ch.cd y + z) (𝓝 0) (𝓝 (ch.cd y)) := by
        have := (tendsto_const_nhds (x := ch.cd y)).add (tendsto_id (x := 𝓝 (0 : Fin ch.N → ℂ)))
        rw [add_zero] at this
        exact this
      have h2 : (fun z => f (ch.pt (ch.cd y + z))) =O[𝓝 0] fun z => ‖z‖ ^ (k + 1) := by
        exact ((h_step_46450 (k + 1)).comp_tendsto t).congr (fun _ => rfl) fun z => by simp
      have h3 := h2.sub h1
      simp only [sub_sub_cancel] at h3
      exact h3.continuousMultilinearMap_apply_eq_zero
  have ev : (fun w => f (ch.pt w)) =ᶠ[𝓝 (ch.cd y)] 0 := by
    filter_upwards [hp.eventually_hasSum_sub] with w hw
    have : HasSum (fun n => p n fun _ => w - ch.cd y) 0 := by simp only [aux_sym_874]; exact hasSum_zero
    exact hw.unique this
  have eq := aux_sym_10778.eqOn_zero_of_preconnected_of_eventuallyEq_zero ch.op.2.1.isPreconnected aux_sym_6589 ev
  intro x hx
  have := eq (ch.bij.2 x hx).1
  simpa [(ch.bij.2 x hx).2.1] using this

theorem of_subgroup_complex_lem_11 (ch : aux_sym_298.AuxStruct68 D) {Γ : Subgroup (aux_sym_5527 D.n)} (hΓ : Γ ≤ D.aux_sym_5807 3) {k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ}
    (hf : aux_sym_2639.complexDef_150 D Γ k f) {γ : aux_sym_5527 D.n} (hγ : γ ∈ Γ) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {j : ℕ} (h : aux_sym_7836.aux_sym_83 D f y j) :
    aux_sym_7836.aux_sym_83 D f (aux_sym_47 γ y) j := by
  have gi := aux_sym_298.aux_sym_9507.aux_lem_7335 (hΓ (inv_mem hγ))
  have g := aux_sym_298.aux_sym_9507.aux_lem_7335 (hΓ hγ)
  have back := aux_eq_lem_12445 γ y
  have cont : Continuous (aux_sym_47 γ⁻¹) := by
    unfold aux_sym_47; exact continuous_const.matrix_mulVec continuous_id
  have aux_sym_6638 : Tendsto (aux_sym_47 γ⁻¹) (𝓝[D.X] (aux_sym_47 γ y)) (𝓝[D.X] y) := by
    have := tendsto_nhdsWithin_iff.2 ⟨(cont.continuousAt (x := aux_sym_47 γ y)).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => aux_sym_298.aux_sym_9507.aux_sym_9938 gi hz⟩
    rwa [back] at this
  have aux_sym_1681 : ContinuousWithinAt (fun x => D.aux_sym_9256 (γ.1.map (Int.cast : ℤ → ℂ)) x) D.X y := by
    have aux_sym_5420 := complex_analytic_lem_73 ch γ (ch.bij.2 y hy).1
    refine (aux_sym_5420.continuousAt.comp_continuousWithinAt (ch.aux_sym_5420.2 y hy)).congr (fun x hx => ?_) ?_
    · simp only [Function.comp_apply, (ch.bij.2 x hx).2.1, complex_eq_lem_237]
    · simp only [Function.comp_apply, (ch.bij.2 y hy).2.1, complex_eq_lem_237]
  have aux_sym_403 : ∀ z ∈ D.X, f z = D.aux_sym_9256 (γ.1.map (Int.cast : ℤ → ℂ)) (aux_sym_47 γ⁻¹ z) ^ k * f (aux_sym_47 γ⁻¹ z) := fun z hz => by
    have := hf.2 γ hγ _ (aux_sym_298.aux_sym_9507.aux_sym_9938 gi hz)
    rw [show aux_sym_47 γ (aux_sym_47 γ⁻¹ z) = z by simpa using aux_eq_lem_12445 γ⁻¹ z] at this
    exact this
  let M := (γ⁻¹).1.map (Int.cast : ℤ → ℝ)
  have lin : (fun z => aux_sym_47 γ⁻¹ z - y) =O[𝓝[D.X] (aux_sym_47 γ y)] fun z => z - aux_sym_47 γ y := by
    have := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).isBigO_comp (fun z => z - aux_sym_47 γ y) (𝓝[D.X] (aux_sym_47 γ y))
    refine this.congr_left fun z => ?_
    conv_rhs => rw [← back]
    simp [M, aux_sym_47, mulVec_sub]
  have aux_sym_8407 := ((aux_sym_1681.tendsto.comp aux_sym_6638).pow k).isBigO_one ℝ
  have aux_sym_6691 := (h.comp_tendsto aux_sym_6638).trans (lin.norm_norm.pow j)
  refine ((aux_sym_8407.mul aux_sym_6691).congr' ?_ (Eventually.of_forall fun z => one_mul _)).trans (isBigO_refl _ _)
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  rw [aux_sym_403 z hz]; rfl

end h_step_38596

theorem aux_lem_30022 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (aux_sym_1335 : aux_sym_2832.aux_sym_5475.complexDef_17) : auxDef_1462 := fun D => by
  obtain ⟨ch⟩ := aux_sym_298.MvpolyMatrixNs34.ex hc ce aux_sym_1335 D
  refine ⟨fun β f hβ hf y hy => iff_of_complex_lem_76 ch hc ce aux_sym_1335 hβ hf hy, fun f hf y hy h => eq_zero_of_complex_lem_125 ch hc ce aux_sym_1335 hf hy h,
    fun Γ hΓ k f hf γ hγ y hy j => ⟨fun h => ?_, fun h => of_subgroup_complex_lem_11 ch hΓ hf hγ hy h⟩⟩
  have := of_subgroup_complex_lem_11 ch hΓ hf (inv_mem hγ) (aux_sym_298.aux_sym_9507.aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 (hΓ hγ)) hy) h
  rwa [aux_eq_lem_12445] at this

theorem aux_lem_16644 : auxDef_1462 := aux_lem_30022 aux_sym_6671.L.aux_lem_25823 aux_sym_6671.L.aux_lem_31058 aux_sym_2832.aux_sym_5475.Q.aux_sym_1335

end aux_sym_6671.aux_sym_9728

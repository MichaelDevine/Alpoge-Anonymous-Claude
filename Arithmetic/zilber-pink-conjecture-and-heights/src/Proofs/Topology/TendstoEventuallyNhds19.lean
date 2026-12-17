module
public import Proofs.Matrix.MatrixTendstoEventuallyLe15

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
namespace AuxNs2304
variable {R : AuxNs6363} {S : AuxStruct10 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def AuxNs4035 (R : AuxNs6363) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem AuxNs4035.aux_sym_7415 {w w' : ℕ → ℝ} (h : AuxNs4035 R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, (R.aux_sym_5952.mono_left R.hU).eventually_ge_atTop 1] with i hi hui aux_sym_5952
  have e := Real.exp_pos (w' i)
  have p : (0 : ℝ) ≤ R.P₀ i := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hui (by linarith : (0 : ℝ) ≤ R.J i), mul_nonneg (mul_nonneg p e.le)
    (by nlinarith : (0 : ℝ) ≤ R.J i * (R.J i - 1))]

theorem AuxNs4035.eventually_filter_le_lem_39 {w w' : ℕ → ℝ} (h : AuxNs4035 R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  filter_upwards [h, (R.aux_sym_5952.mono_left R.hU).eventually_ge_atTop 1] with i hi aux_sym_5952
  have p : (1 : ℝ) ≤ R.P₀ i := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have e := Real.exp_pos (w' i)
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i) e.le]

omit [DecidableEq σ] in
theorem AuxNs4035.aux_sym_10048 (h : AuxNs4035 R (z α) (z γ)) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) : R.AuxNs131 (Z α + aux_sym_2745 P • Z γ) (z α) := by
  refine aux_sym_5944.of_eventually_filter_lem_47 aux_sym_8036 ((h.aux_sym_7415 (u := fun i => (P i : ℝ)) (hP.mono fun i hi => ?_)).mono fun i hi => by simpa)
  simp only [AuxNs6363.aux_sym_3054, Finset.mem_filter, Finset.mem_Icc] at hi
  have : P i ≤ 2 * R.P₀ i := hi.1.2.trans (Nat.floor_le_of_le (by
    push_cast [AuxNs6363.P₀]; linarith [Nat.le_ceil (R.J i ^ 10)]))
  exact_mod_cast this

def aux_decl_302 (S : AuxStruct10 R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.aux_decl_133 a z₀) + √(2 * m / k)

theorem tendsto_nhds_lem_63 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => aux_decl_302 S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have clip := tendsto_iff_dist_tendsto_zero.1 ((S.aux_sym_5583 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  simpa [aux_decl_302, dist_comm z₀, Function.comp_def] using clip.add root

theorem le_of_nnreal_lem_195 (hn : 0 < R.n) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) (aux_sym_10411 : AuxNs4035 R (z α) (z γ))
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.AuxNs4317 fun P =>
    aux_sym_2804 (S.K Z w) ^ 2 - 6 * aux_decl_302 S (S.K Z w) (aux_sym_127 R.n S.κ (fun j => w (α, j)) - aux_sym_127 R.n S.κ fun j => w (γ, j)) k a *
      aux_sym_2804 (S.K Z w) ≤
    S.aux_decl_135.aux_sym_5047 (.fin P) (S.K (Function.update Z α (Z α + aux_sym_2745 P • Z γ)) w) (S.aux_decl_135.ν (.fin P) (S.K Z w)) := by
  have hN : Function.Injective fun v : Fin k => -((v : ℕ) + 1 : ℤ) := fun v v' e => Fin.ext (by simpa using e)
  have neg : ∀ v : Fin k, -((v : ℕ) + 1 : ℤ) < 0 := fun v => by omega
  obtain ⟨F⟩ := S.nonempty_of_eventually_filter_lem aux_sym_5944 aux_sym_8036 aux_sym_10411.eventually_filter_le_lem_39 w hN a
  have aux_sym_4048 : R.AuxNs408 1 := ⟨0, .of_forall fun i => by simp⟩
  have aux_sym_425 := AuxStruct239.AuxStruct302.aux_lem_28384 aux_sym_5944
  have e0 : (1 : auxDef_283) • Z α + (0 : auxDef_283) • Z γ = Z α := by rw [one_smul, zero_smul, add_zero]
  obtain ⟨x₀, y₀, aux_sym_4390, h_step_9131, -, h_step_14975, aux_sym_8290⟩ := S.of_eventually_filter_lem_19 hn F aux_sym_5944 aux_sym_8036 (by omega) hN hw 0 1
    ⟨0, .of_forall fun i => by simp⟩ aux_sym_4048
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    (by rw [e0]; exact ⟨_, aux_sym_5944.aux_sym_10048 α⟩)
  rw [e0, Function.update_eq_self] at aux_sym_8290
  have con := eventually_filter_le_lem_103 F hk neg aux_sym_4390 (h_step_9131.mono fun i hi => hi.1)
  refine ((con.aux_decl_400 AuxNs6363.eventually_filter_mem_lem_3).aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P ⟨⟨hc, h_step_3053⟩, h_step_6258⟩ => ?_
  have aux_sym_2418 : (1 : auxDef_283) • Z α + aux_sym_2745 P • Z γ = Z α + aux_sym_2745 P • Z γ := by rw [one_smul]
  obtain ⟨x, y, rep, fib, -, -, aux_sym_3679⟩ := S.of_eventually_filter_lem_19 hn F aux_sym_5944 aux_sym_8036 (by omega) hN hw (aux_sym_2745 P) 1 h_step_6258.2.1 aux_sym_4048
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by have := neg v; simp only [Pi.one_apply, mul_one, aux_sym_2745]; omega⟩)
    (by rw [aux_sym_2418]; exact ⟨_, aux_sym_10411.aux_sym_10048 aux_sym_5944 aux_sym_8036 h_step_3053⟩)
  rw [aux_sym_2418] at aux_sym_3679
  have hx : aux_sym_2804 ((k : ℝ≥0)⁻¹ • x₀) ≤ aux_sym_2804 (S.K Z w) := by
    rw [AuxNs4291.aux_eq_lem_14871, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact h_step_14975
  refine S.aux_decl_135.le_of_dist_lem_13 h_step_6258 (S.aux_decl_135.aux_eq_lem_11502 aux_sym_425 (aux_sym_425.aux_lem_487 aux_sym_8036 ⟨_, aux_sym_10411.aux_sym_10048 aux_sym_5944 aux_sym_8036 h_step_3053⟩) w) hx aux_sym_8290
    aux_sym_3679 (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.aux_sym_5230 a _) ?_
  have h := mul_le_mul_of_nonneg_left (hc x y rep (fib.mono fun i hi => hi.1)) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) k))
  rw [S.aux_decl_135.aux_sym_1544 _ _ _ _ h_step_6258, AuxNs4291.aux_eq_lem_14871, NNReal.coe_inv, NNReal.coe_natCast]
  refine le_of_eq_of_le ?_ h
  ring

theorem aux_lem_30901 (hn : 0 < R.n) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) (aux_sym_10411 : AuxNs4035 R (z α) (z γ)) :
    R.AuxNs4317 fun P => S.aux_decl_135.auxDef_6066 (.fin P) (aux_sym_2745 P) Z α γ := by
  obtain ⟨T, hTs, h_step_13241, h_step_19373⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {a : σ × Fin R.n → ℝ≥0 | aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)}).exists_countable_dense_subset
  have aux_sym_805 := AuxNs6363.AuxNs4317.aux_decl_65 h_step_13241 fun a ha => AuxNs6363.AuxNs4317.all fun j : ℕ =>
    le_of_nnreal_lem_195 (S := S) (w := a) hn aux_sym_5944 aux_sym_8036 aux_sym_10411 (hTs ha) (k := j + 2) (by omega) j
  refine ((aux_sym_805.aux_decl_400 AuxNs6363.eventually_filter_mem_lem_3).aux_decl_400 AuxNs6363.aux_lem_22127).mono fun P ⟨⟨hb, h_step_3053⟩, h_step_6258⟩ => ?_
  have aux_sym_425 := AuxStruct239.AuxStruct302.aux_lem_28384 aux_sym_5944
  have hs : ∃ y, R.AuxNs131 (Z α + aux_sym_2745 P • Z γ) y := ⟨_, aux_sym_10411.aux_sym_10048 aux_sym_5944 aux_sym_8036 h_step_3053⟩
  refine S.aux_decl_135.of_nnreal_lem_460 h_step_6258 aux_sym_425 aux_sym_8036 hs h_step_19373 fun a ha => ?_
  have lim := tendsto_const_nhds (x := aux_sym_2804 (S.K Z a) ^ 2).sub
    (((tendsto_nhds_lem_63 (S := S) (S.K Z a)
      (aux_sym_127 R.n S.κ (fun j => a (α, j)) - aux_sym_127 R.n S.κ fun j => a (γ, j))).const_mul 6).mul_const (aux_sym_2804 (S.K Z a)))
  rw [mul_zero, zero_mul, sub_zero] at lim
  have le := le_of_tendsto' lim fun j => hb a ha j
  have d := S.aux_decl_135.dist_fld_8 (.fin P) (S.K (Function.update Z α (Z α + aux_sym_2745 P • Z γ)) a) (S.aux_decl_135.ν (.fin P) (S.K Z a)) h_step_6258
  rw [S.aux_decl_135.dist_fld_11 _ _ h_step_6258, S.aux_decl_135.aux_eq_lem_11502 aux_sym_425 (aux_sym_425.aux_lem_487 aux_sym_8036 hs) a] at d
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end AuxNs2304
end aux_sym_4249.AuxNs1028

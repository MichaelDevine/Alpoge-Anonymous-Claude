module

public import Proofs.Matrix.MatrixTendstoEventuallyLe7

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
  filter_upwards [h, hu, AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi hu aux_sym_5952
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ aux_sym_5952 two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem AuxNs4035.eventually_filter_le_lem_39 {w w' : ℕ → ℝ} (h : AuxNs4035 R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have aux_sym_5952 := AuxNs6363.tendsto_filter_lem_9 (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := aux_sym_5952.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.aux_sym_7415 one, aux_sym_5952] with i hi aux_sym_5952
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]

omit [DecidableEq σ] in
theorem AuxNs4035.aux_sym_10048 (h : AuxNs4035 R (z α) (z γ)) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) : R.AuxNs131 (Z α + aux_sym_2745 P • Z γ) (z α) := by
  refine aux_sym_5944.of_eventually_filter_lem_47 aux_sym_8036 (h.aux_sym_7415 ?_)
  filter_upwards [hP, AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.aux_lem_5941 hi aux_sym_5952).2.2.2

def aux_decl_302 (S : AuxStruct10 R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.aux_decl_133 a z₀) + √(2 * m / k)

theorem tendsto_nhds_lem_63 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => aux_decl_302 S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.aux_sym_5583 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [aux_decl_302, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root

theorem le_of_nnreal_lem_195 (hn : 0 < R.n) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) (aux_sym_10411 : AuxNs4035 R (z α) (z γ))
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.AuxNs4317 fun P =>
    aux_sym_2804 (S.K Z w) ^ 2 - 6 * aux_decl_302 S (S.K Z w) (aux_sym_127 R.n S.κ (fun j => w (α, j)) - aux_sym_127 R.n S.κ fun j => w (γ, j)) k a *
      aux_sym_2804 (S.K Z w) ≤
    S.aux_decl_135.aux_sym_5047 (.fin P) (S.K (Function.update Z α (Z α + aux_sym_2745 P • Z γ)) w) (S.aux_decl_135.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.nonempty_of_eventually_filter_lem aux_sym_5944 aux_sym_8036 aux_sym_10411.eventually_filter_le_lem_39 w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, aux_sym_8290⟩ := S.of_eventually_filter_lem_19 hn F aux_sym_5944 aux_sym_8036 pos inj hw 0 1 (AuxNs6363.aux_lem_2524 0)
    (AuxNs6363.aux_lem_2524 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using aux_sym_5944.aux_sym_10048 α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at aux_sym_8290
  refine ((eventually_filter_le_lem_103 F hk neg hy₀ (e₀.mono fun _ => And.left)).aux_decl_400 AuxNs6363.eventually_filter_mem_lem_3).mono
    fun P ⟨aux_sym_2126, aux_sym_3054⟩ => ?_
  have hP := AuxNs6363.of_eventually_filter_lem_12 aux_sym_3054
  have size := aux_sym_10411.aux_sym_10048 aux_sym_5944 aux_sym_8036 aux_sym_3054
  obtain ⟨x, y, hy, e, -, -, aux_sym_3679⟩ := S.of_eventually_filter_lem_19 hn F aux_sym_5944 aux_sym_8036 pos inj hw (aux_sym_2745 P) 1 hP.2.1 (AuxNs6363.aux_lem_2524 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at aux_sym_3679
  have aux_sym_425 := AuxStruct239.AuxStruct302.aux_lem_28384 aux_sym_5944
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.aux_decl_135.le_of_dist_lem_13 hP (S.aux_decl_135.aux_eq_lem_11502 aux_sym_425 (aux_sym_425.aux_lem_487 aux_sym_8036 ⟨_, size⟩) w) ?_ aux_sym_8290 aux_sym_3679
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.aux_sym_5230 a _) ?_
  · rw [AuxNs4291.aux_eq_lem_14871, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.aux_decl_135.aux_sym_1544 _ _ _ _ hP, AuxNs4291.aux_eq_lem_14871, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (aux_sym_2126 x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring

theorem aux_lem_30901 (hn : 0 < R.n) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) (aux_sym_10411 : AuxNs4035 R (z α) (z γ)) :
    R.AuxNs4317 fun P => S.aux_decl_135.auxDef_6066 (.fin P) (aux_sym_2745 P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)}
  have aux_sym_10824 := AuxNs6363.AuxNs4317.aux_decl_65 count fun w hw => AuxNs6363.AuxNs4317.all fun j : ℕ =>
    le_of_nnreal_lem_195 (S := S) hn aux_sym_5944 aux_sym_8036 aux_sym_10411 (sub hw) (Nat.le_add_left 2 j) j
  refine (aux_sym_10824.aux_decl_400 AuxNs6363.eventually_filter_mem_lem_3).mono fun P ⟨h, aux_sym_3054⟩ => ?_
  have hP := AuxNs6363.of_eventually_filter_lem_12 aux_sym_3054
  have size := aux_sym_10411.aux_sym_10048 aux_sym_5944 aux_sym_8036 aux_sym_3054
  have aux_sym_425 := AuxStruct239.AuxStruct302.aux_lem_28384 aux_sym_5944
  refine S.aux_decl_135.of_nnreal_lem_460 hP aux_sym_425 aux_sym_8036 ⟨_, size⟩ dense fun w hw => ?_
  refine S.aux_decl_135.aux_eq_lem_4009 hP (S.aux_decl_135.aux_eq_lem_11502 aux_sym_425 (aux_sym_425.aux_lem_487 aux_sym_8036 ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((tendsto_nhds_lem_63 (S.K Z w) _).const_mul 6).mul_const (aux_sym_2804 (S.K Z w))).const_sub (aux_sym_2804 (S.K Z w) ^ 2)

end AuxNs2304
end aux_sym_4249.AuxNs1028

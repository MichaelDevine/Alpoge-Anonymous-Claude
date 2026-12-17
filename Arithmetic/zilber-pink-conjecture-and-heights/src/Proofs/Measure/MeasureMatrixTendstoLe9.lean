module
public import Proofs.Measure.MeasureMatrixDetDefs7
import Proofs.Topology.EventuallyFilterDistLe7

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
theorem aux_sym_3201 (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_6683) z (α γ : σ) w (𝔭 : aux_sym_360), α ≠ γ →
    R.AuxNs212 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.AuxNs149 R →
    aux_sym_437 (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ aux_sym_10856, R.AuxNs131 (𝔭.aux_sym_198 (Z α) (Z γ)) aux_sym_10856) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.aux_sym_198 (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (aux_sym_2804 (S.K Z w) ^ 2 - (aux_sym_127 R.n S.κ (fun j => w (α, j)) -
          aux_sym_127 R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.aux_decl_135.aux_sym_5047 𝔭 x (S.aux_decl_135.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 aux_sym_8036 aux_sym_5944 hz h_step_13091 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952
    linarith [Real.log_nonneg aux_sym_5952]
  have e2 : (0 : ℝ) < ε / 2 := half_pos hε
  have inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
  have sq : Tendsto (fun k : ℕ => √(2 * (aux_sym_127 R.n S.κ (fun j => w (α, j)) -
      aux_sym_127 R.n S.κ fun j => w (γ, j))
      / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (2 * (aux_sym_127 R.n S.κ (fun j => w (α, j)) -
      aux_sym_127 R.n S.κ fun j => w (γ, j)))).sqrt
  have aux_sym_3558 : Tendsto (fun k : ℕ => 𝔭.depth R * ((aux_sym_127 R.n S.κ (fun j => w (α, j)) -
      aux_sym_127 R.n S.κ fun j => w (γ, j)) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (aux_sym_127 R.n S.κ (fun j => w (α, j)) -
      aux_sym_127 R.n S.κ fun j => w (γ, j))).const_mul (𝔭.depth R)
  obtain ⟨k, hk₁, hk₂⟩ := ((sq.eventually (gt_mem_nhds e2)).and (aux_sym_3558.eventually (gt_mem_nhds
      e2))).exists
  have aux_sym_4070 : Tendsto (fun a => dist (S.K Z w) (S.aux_decl_133 a (S.K Z w))) atTop (𝓝 0) := by
    simpa [dist_comm] using (S.aux_sym_5583 (S.K Z w)).dist (tendsto_const_nhds (x := S.K Z w))
  have tl' : Tendsto (fun a => 𝔭.depth R * (((k : ℝ) + 3) * dist (S.K Z w) (S.aux_decl_133 a (S.K Z w)) *
      aux_sym_2804 (S.K Z w))) atTop (𝓝 0) := by
    simpa using ((aux_sym_4070.const_mul ((k : ℝ) + 3)).mul_const (aux_sym_2804 (S.K Z w))).const_mul (𝔭.depth R)
  obtain ⟨a, ha₁, ha₂⟩ := ((aux_sym_4070.eventually (gt_mem_nhds e2)).and (tl'.eventually (gt_mem_nhds
      e2))).exists
  obtain ⟨x, hx, hb⟩ := AuxNs4958.aux_sym_302 (S := S) hn aux_sym_8036 aux_sym_5944 hz' h_step_13091 hw hL k a
  refine ⟨x, by linarith, ?_⟩
  show _ ≤ 𝔭.depth R * (S.aux_sym_195 𝔭).aux_sym_5047 x ((S.aux_sym_195 𝔭).ν (S.K Z w))
  nlinarith [hb, hk₂, ha₂]

private theorem aux_exists_lem_48 {x : S.auxDef_11078} {y : ℕ → S.A.M.F} (h : S.aux_sym_96 y x) (i : ℕ) : ∃ ρ,
    aux_sym_10033.AuxNs2652 (y i) ρ :=
  let ⟨ρ, hρ, _⟩ := h.1.range
  ⟨ρ i, hρ i⟩

private theorem dist_le_lem_207 {a b c a' b' c' : S.A.M.F} (ha : ∃ ρ, aux_sym_10033.AuxNs2652 a ρ) (hb : ∃ ρ,
    aux_sym_10033.AuxNs2652 b ρ)
    (hc : ∃ ρ, aux_sym_10033.AuxNs2652 c ρ) (ha' : ∃ ρ, aux_sym_10033.AuxNs2652 a' ρ) (hb' : ∃ ρ, aux_sym_10033.AuxNs2652 b' ρ)
    (hc' : ∃ ρ, aux_sym_10033.AuxNs2652 c' ρ) {l : ℝ} (hl : 0 ≤ l) :
    aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 a b c) / l - aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 a' b' c') / l ≤ dist a a' / l + dist b b' / l +
        dist c c' / l ∧
    aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 a b c) / l ≤ aux_sym_10020.aux_sym_2804 a / l + aux_sym_10020.aux_sym_2804 b / l + aux_sym_10020.aux_sym_2804 c / l := by
  have h_step_17686 : ∀ {u v t : S.A.M.F}, (∃ ρ, aux_sym_10033.AuxNs2652 u ρ) → (∃ ρ, aux_sym_10033.AuxNs2652 v ρ) → (∃ ρ,
      aux_sym_10033.AuxNs2652 t ρ) →
      ∀ e : Fin 3, ∃ ρ, aux_sym_10033.AuxNs2652 (![u, v, t] e) ρ := fun hu aux_sym_6589 ht e => by
    fin_cases e
    exacts [hu, aux_sym_6589, ht]
  have s0 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  obtain ⟨h₁, h₂⟩ := dist_sum_le_lem_25 S.A.mass aux_injective_lem_281 (h_step_17686 ha hb hc) (h_step_17686 ha' hb' hc') s0
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h₁ h₂
  rw [← sub_div, ← add_div, ← add_div, ← add_div, ← add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ hl, div_le_div_of_nonneg_right h₂ hl⟩
  have aux_sym_9805 := dist_triangle (auxDef_205 S.A.mass (aux_sym_5246 ℚ) ![a, b, c] (0, 1)) (auxDef_205 S.A.mass (aux_sym_5246 ℚ) ![a', b',
      c'] (0, 1)) 0
  simp only [aux_sym_10020.aux_sym_2804, AuxStruct10.aux_sym_9805]
  linarith

theorem tendsto_nhds_lem_225 {x y z : S.X} {x' y' z'} (hx : S.aux_sym_96 x' x.1) (hy : S.aux_sym_96 y' y.1) (hz : S.aux_sym_96 z'
    z.1) :
    Tendsto (fun i => aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (x' i) (y' i) (z' i)) /
        S.lam i) (R.U : Filter ℕ) (𝓝 (S.aux_sym_8373 x y z)) := by
  set f := fun i => aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
  have aux_sym_1964 : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have aux_sym_8942 := fun (u : S.X) i => S.aux_exists_lem_48 (S.aux_lem_28598 u) i
  have aux_sym_7269 : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ (aux_sym_10020.aux_sym_2804 x.1 + 1) + (aux_sym_10020.aux_sym_2804 y.1 + 1) +
      (aux_sym_10020.aux_sym_2804 z.1 + 1) := by
    filter_upwards [(aux_sym_96.tendsto_nhds_lem_254 (S.aux_lem_28598 x)).1.eventually_le_const (lt_add_one _),
      (aux_sym_96.tendsto_nhds_lem_254 (S.aux_lem_28598 y)).1.eventually_le_const (lt_add_one _),
      (aux_sym_96.tendsto_nhds_lem_254 (S.aux_lem_28598 z)).1.eventually_le_const (lt_add_one _)] with i h₁ h₂ h₃
    rw [abs_of_nonneg (div_nonneg (aux_sym_6881 _) (aux_sym_1964 i))]
    have := (S.dist_le_lem_207 (aux_sym_8942 x i) (aux_sym_8942 y i) (aux_sym_8942 z i) (aux_sym_8942 x i) (aux_sym_8942 y i) (aux_sym_8942 z i) (aux_sym_1964 i)).2
    linarith
  have lim : Tendsto f (R.U : Filter ℕ) (𝓝 (S.aux_sym_8373 x y z)) := tendsto_nhds_lem_109 R.U aux_sym_7269
  have aux_sym_10411 : Tendsto (fun i => dist (x' i) (S.rep x i) / S.lam i + dist (y' i) (S.rep y i) /
      S.lam i +
      dist (z' i) (S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using ((aux_sym_96.tendsto_nhds_lem_268 hx (S.aux_lem_28598 x)).add (aux_sym_96.tendsto_nhds_lem_268 hy (S.aux_lem_28598 y))).add
      (aux_sym_96.tendsto_nhds_lem_268 hz (S.aux_lem_28598 z))
  have aux_sym_3679 : Tendsto (fun i => aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (x' i) (y' i) (z' i)) / S.lam i -
      f i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) aux_sym_10411
    have up := (S.dist_le_lem_207 (S.aux_exists_lem_48 hx i) (S.aux_exists_lem_48 hy i) (S.aux_exists_lem_48 hz i) (aux_sym_8942 x i) (aux_sym_8942 y
        i) (aux_sym_8942 z i)
      (aux_sym_1964 i)).1
    have down := (S.dist_le_lem_207 (aux_sym_8942 x i) (aux_sym_8942 y i) (aux_sym_8942 z i) (S.aux_exists_lem_48 hx i) (S.aux_exists_lem_48 hy i)
        (S.aux_exists_lem_48 hz i)
      (aux_sym_1964 i)).1
    rw [dist_comm (S.rep x i), dist_comm (S.rep y i), dist_comm (S.rep z i)] at down
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨up, by linarith⟩
  simpa using aux_sym_3679.add lim
theorem dist_le_lem_323 (x y z x' y' z' : S.X) : S.aux_sym_8373 x y z - S.aux_sym_8373 x' y' z' ≤ dist x x' + dist y y' +
    dist z z' := by
  have aux_sym_1964 : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have aux_sym_8942 := fun (u : S.X) i => S.aux_exists_lem_48 (S.aux_lem_28598 u) i
  have aux_sym_10411 := ((aux_sym_96.tendsto_nhds_lem_268 (S.aux_lem_28598 x) (S.aux_lem_28598 x')).add (aux_sym_96.tendsto_nhds_lem_268 (S.aux_lem_28598 y)
    (S.aux_lem_28598 y'))).add (aux_sym_96.tendsto_nhds_lem_268 (S.aux_lem_28598 z) (S.aux_lem_28598 z'))
  exact le_of_tendsto_of_tendsto' ((S.tendsto_nhds_lem_225 (S.aux_lem_28598 x) (S.aux_lem_28598 y) (S.aux_lem_28598 z)).sub
    (S.tendsto_nhds_lem_225 (S.aux_lem_28598 x') (S.aux_lem_28598 y') (S.aux_lem_28598 z'))) aux_sym_10411 fun i =>
    (S.dist_le_lem_207 (aux_sym_8942 x i) (aux_sym_8942 y i) (aux_sym_8942 z i) (aux_sym_8942 x' i) (aux_sym_8942 y' i) (aux_sym_8942 z' i) (aux_sym_1964 i)).1
end AuxStruct10

end aux_sym_4249.AuxNs1028

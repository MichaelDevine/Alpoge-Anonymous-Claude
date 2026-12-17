module

public import Proofs.Measure.MeasureMatrixDetDefs
import Proofs.Topology.EventuallyFilterDistLe3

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
      𝔭.depth R * (aux_sym_2804 (S.K Z w) ^ 2 - (aux_sym_127 R.n S.κ (fun j => w (α, j)) - aux_sym_127 R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.aux_decl_135.aux_sym_5047 𝔭 x (S.aux_decl_135.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 aux_sym_8036 aux_sym_5944 hz h_step_13091 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952
    linarith [Real.log_nonneg aux_sym_5952]
  set m := aux_sym_127 R.n S.κ (fun j => w (α, j)) - aux_sym_127 R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.aux_decl_133 a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.aux_sym_5583 (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * aux_sym_2804 (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, aux_sym_3679, aux_sym_527⟩ := AuxNs4958.aux_sym_302 (S := S) hn aux_sym_8036 aux_sym_5944 hz' h_step_13091 hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) aux_sym_527⟩

private theorem aux_lem_22414 {x y z : S.A.M.F} (hx : ∃ ρ, aux_sym_10033.AuxNs2652 x ρ) (hy : ∃ ρ, aux_sym_10033.AuxNs2652 y ρ)
    (hz : ∃ ρ, aux_sym_10033.AuxNs2652 z ρ) (v : Fin 3) : ∃ ρ, aux_sym_10033.AuxNs2652 (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]

private theorem aux_sym_96.aux_sym_5829 {x : S.auxDef_11078} {y} (h : S.aux_sym_96 y x) (i : ℕ) : ∃ ρ, aux_sym_10033.AuxNs2652 (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩

variable {S} in
private theorem dist_le_lem_55 {x y z u v w : S.auxDef_11078} {x' y' z' u' v' w'} (hx : S.aux_sym_96 x' x) (hy : S.aux_sym_96 y' y)
    (hz : S.aux_sym_96 z' z) (hu : S.aux_sym_96 u' u) (aux_sym_6589 : S.aux_sym_96 v' v) (hw : S.aux_sym_96 w' w) (i : ℕ) :
    aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (x' i) (y' i) (z' i)) / S.lam i - aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (x' i) (y' i) (z' i)) / S.lam i ≤
      aux_sym_10020.aux_sym_2804 (x' i) / S.lam i + aux_sym_10020.aux_sym_2804 (y' i) / S.lam i + aux_sym_10020.aux_sym_2804 (z' i) / S.lam i := by
  have aux_sym_10973 := dist_sum_le_lem_25 S.A.mass aux_injective_lem_281 (S.aux_lem_22414 (aux_sym_96.aux_sym_5829 S hx i) (aux_sym_96.aux_sym_5829 S hy i) (aux_sym_96.aux_sym_5829 S hz i))
    (S.aux_lem_22414 (aux_sym_96.aux_sym_5829 S hu i) (aux_sym_96.aux_sym_5829 S aux_sym_6589 i) (aux_sym_96.aux_sym_5829 S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at aux_sym_10973
  have aux_sym_9805 := dist_triangle (S.aux_sym_9805 (x' i) (y' i) (z' i)) (S.aux_sym_9805 (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 aux_sym_9805).trans aux_sym_10973.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right aux_sym_10973.2 (Nat.cast_nonneg _)⟩

variable {S} in
private theorem tendsto_nhds_lem_125 {x y z : S.auxDef_11078} {x' y' z'} (hx : S.aux_sym_96 x' x) (hy : S.aux_sym_96 y' y) (hz : S.aux_sym_96 z' z) :
    Tendsto (fun i => aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (aux_sym_10758 R.U fun i => aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((aux_sym_96.tendsto_nhds_lem_254 hx).1.add (aux_sym_96.tendsto_nhds_lem_254 hy).1).add (aux_sym_96.tendsto_nhds_lem_254 hz).1
  refine tendsto_nhds_lem_109 R.U (C := aux_sym_10020.aux_sym_2804 x + aux_sym_10020.aux_sym_2804 y + aux_sym_10020.aux_sym_2804 z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (aux_sym_10020.aux_sym_6881 _) (Nat.cast_nonneg _))]
  exact (dist_le_lem_55 hx hy hz hx hy hz i).2.trans hi

variable {S} in
private theorem dist_le_lem_330 {x y z u v w : S.auxDef_11078} {x' y' z' u' v' w'} (hx : S.aux_sym_96 x' x) (hy : S.aux_sym_96 y' y)
    (hz : S.aux_sym_96 z' z) (hu : S.aux_sym_96 u' u) (aux_sym_6589 : S.aux_sym_96 v' v) (hw : S.aux_sym_96 w' w) :
    (aux_sym_10758 R.U fun i => aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (x' i) (y' i) (z' i)) / S.lam i) -
      (aux_sym_10758 R.U fun i => aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_125 hx hy hz).sub (tendsto_nhds_lem_125 hu aux_sym_6589 hw))
    (((aux_sym_96.tendsto_nhds_lem_268 hx hu).add (aux_sym_96.tendsto_nhds_lem_268 hy aux_sym_6589)).add (aux_sym_96.tendsto_nhds_lem_268 hz hw))
    fun i => (dist_le_lem_55 hx hy hz hu aux_sym_6589 hw i).1

theorem tendsto_nhds_lem_225 {x y z : S.X} {x' y' z'} (hx : S.aux_sym_96 x' x.1) (hy : S.aux_sym_96 y' y.1) (hz : S.aux_sym_96 z' z.1) :
    Tendsto (fun i => aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.aux_sym_8373 x y z)) := by
  have le := dist_le_lem_330 hx hy hz (S.aux_lem_28598 x) (S.aux_lem_28598 y) (S.aux_lem_28598 z)
  have ge := dist_le_lem_330 (S.aux_lem_28598 x) (S.aux_lem_28598 y) (S.aux_lem_28598 z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [aux_sym_8373, le_antisymm ge le]
  exact tendsto_nhds_lem_125 hx hy hz
theorem dist_le_lem_323 (x y z x' y' z' : S.X) : S.aux_sym_8373 x y z - S.aux_sym_8373 x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  dist_le_lem_330 (S.aux_lem_28598 x) (S.aux_lem_28598 y) (S.aux_lem_28598 z) (S.aux_lem_28598 x') (S.aux_lem_28598 y') (S.aux_lem_28598 z')
end AuxStruct10

end aux_sym_4249.AuxNs1028

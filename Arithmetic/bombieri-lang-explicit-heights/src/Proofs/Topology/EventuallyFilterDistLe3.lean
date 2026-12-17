module

public import Proofs.Topology.TendstoEventuallyNhds9

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4958
variable {R : AuxNs6363} {S : AuxStruct10 R}

theorem aux_le_lem_4973 {n X m aux_sym_4070 k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * aux_sym_4070 * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * aux_sym_4070 * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * aux_sym_4070 * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * aux_sym_4070 * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]

theorem dist_le_lem_24 {v : S.AuxNs3926} (h : v.AuxNs263) (x z z' : S.X) :
    v.aux_sym_5047 x (v.ν z) - v.aux_sym_5047 x (v.ν z') ≤ aux_sym_2804 x * dist z z' := by
  have zero : ∀ p, v.aux_sym_5047 0 p = 0 := fun p => by simpa [AuxNs4291.zero_smul'] using h.aux_sym_1544 0 x p
  have := h.aux_sym_2541 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.dist_fld_9 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem aux_sym_302 (hn : 0 < R.n) {𝔭 : aux_sym_360} (aux_sym_8036 : α ≠ γ) (aux_sym_5944 : R.AuxNs212 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (h_step_13091 : 𝔭.AuxNs149 R)
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ aux_sym_10856, R.AuxNs131 (𝔭.aux_sym_198 (Z α) (Z γ)) aux_sym_10856)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let aux_sym_4070 := dist z₀ (S.aux_decl_133 a z₀)
    let m := aux_sym_127 R.n S.κ (fun j => w (α, j)) - aux_sym_127 R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.aux_sym_198 (Z α) (Z γ))) w) ≤ aux_sym_4070 + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (aux_sym_2804 z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * aux_sym_4070 * aux_sym_2804 z₀) ≤
        𝔭.depth R * (S.aux_sym_195 𝔭).aux_sym_5047 x ((S.aux_sym_195 𝔭).ν z₀) := by
  intro z₀ aux_sym_4070 m
  obtain ⟨F⟩ := S.nonempty_of_eventually_filter_lem aux_sym_5944 aux_sym_8036 hz w (aux_injective_lem_356 k) a
  rw [aux_lem_11449] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, aux_sym_3679⟩ := S.of_eventually_filter_lem_19 hn F aux_sym_5944 aux_sym_8036 k.succ_pos (aux_injective_lem_356 k) hw 𝔭.aux_sym_199 (den 𝔭)
    (aux_lem_7197 h_step_13091).1 (aux_lem_7197 h_step_13091).2 (eventually_filter_ne_zero_lem h_step_13091 k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (tendsto_nhds_lem_22 h_step_13091).2
  have aux_sym_8186 := S.aux_sym_8186 h_step_13091
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast aux_sym_3679, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (le_of_eventually_filter_lem_11 F h_step_13091 hy e) pos.le
  have aux_sym_1413 := mul_le_mul_of_nonneg_left (aux_le_lem_4973 k.cast_nonneg lower) depth
  have move : (S.aux_sym_195 𝔭).aux_sym_5047 x ((S.aux_sym_195 𝔭).ν (S.aux_decl_133 a z₀)) / (k + 1) ≤
      (S.aux_sym_195 𝔭).aux_sym_5047 x ((S.aux_sym_195 𝔭).ν z₀) / (k + 1) + aux_sym_4070 * aux_sym_2804 z₀ := by
    have aux_sym_10973 := dist_le_lem_24 aux_sym_8186 x (S.aux_decl_133 a z₀) z₀
    rw [dist_comm] at aux_sym_10973
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ aux_sym_4070)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have aux_sym_7184 := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * aux_sym_2804 x ^ 2 - k * (𝔭.depth R * aux_sym_2804 z₀ * aux_sym_2804 x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((aux_sym_2804 x ^ 2 - k * (aux_sym_2804 z₀ * aux_sym_2804 x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.aux_sym_2338, aux_sym_8186.aux_sym_1544]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith

end aux_sym_4249.AuxNs1028.AuxNs4958

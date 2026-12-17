module
public import Proofs.Topology.TendstoEventuallyNhds23

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4958
variable {R : AuxNs6363} {S : AuxStruct10 R}

theorem aux_le_lem_4973 {n X m aux_sym_4070 k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * aux_sym_4070 * n ≤ X *
    n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * aux_sym_4070 * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have hK : 0 < k + 1 := by linarith
  rw [le_div_iff₀ hK, sub_mul, sub_mul, add_mul, div_mul_cancel₀ m hK.ne']
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ k + 2), sq_nonneg ((k + 1) * n -
      X)]

theorem dist_le_lem_24 {v : S.AuxNs3926} (h : v.AuxNs263) (x z z' : S.X) :
    v.aux_sym_5047 x (v.ν z) - v.aux_sym_5047 x (v.ν z') ≤ aux_sym_2804 x * dist z z' := by
  have zero : ∀ p, v.aux_sym_5047 0 p = 0 := fun p => by
    simpa [AuxNs4291.zero_smul'] using h.aux_sym_1544 0 x p
  have aux_sym_10973 := h.aux_sym_2541 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at aux_sym_10973
  exact aux_sym_10973.trans (mul_le_mul_of_nonneg_left (h.dist_fld_9 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ →
    ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem aux_sym_302 (hn : 0 < R.n) {𝔭 : aux_sym_360} (aux_sym_8036 : α ≠ γ) (aux_sym_5944 : R.AuxNs212 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (h_step_13091 : 𝔭.AuxNs149 R)
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ aux_sym_10856,
        R.AuxNs131 (𝔭.aux_sym_198 (Z α) (Z γ)) aux_sym_10856)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let aux_sym_4070 := dist z₀ (S.aux_decl_133 a z₀)
    let m := aux_sym_127 R.n S.κ (fun j => w (α, j)) - aux_sym_127 R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.aux_sym_198 (Z α) (Z γ))) w) ≤ aux_sym_4070 + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (aux_sym_2804 z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * aux_sym_4070 *
          aux_sym_2804 z₀) ≤
        𝔭.depth R * (S.aux_sym_195 𝔭).aux_sym_5047 x ((S.aux_sym_195 𝔭).ν z₀) := by
  dsimp only
  obtain ⟨F⟩ := S.nonempty_of_eventually_filter_lem aux_sym_5944 aux_sym_8036 hz w (aux_injective_lem_356 k) a
  have hL' : ∃ aux_sym_10856, R.AuxNs131 (den 𝔭 • Z α + 𝔭.aux_sym_199 • Z γ) aux_sym_10856 := by simpa only [aux_lem_11449] using hL
  obtain ⟨x, y, rep, fibre, lower, upper, aux_sym_3679⟩ :=
      S.of_eventually_filter_lem_19 hn F aux_sym_5944 aux_sym_8036 k.succ_pos (aux_injective_lem_356 k) hw
    𝔭.aux_sym_199 (den 𝔭) (aux_lem_7197 h_step_13091).1 (aux_lem_7197 h_step_13091).2 (eventually_filter_ne_zero_lem h_step_13091 k) hL'
  have node := le_of_eventually_filter_lem_11 F h_step_13091 rep fibre
  have aux_sym_10973 := dist_le_lem_24 (S.aux_sym_8186 h_step_13091) x (S.aux_decl_133 a (S.K Z w)) (S.K Z w)
  rw [dist_comm] at aux_sym_10973
  have hd : 0 ≤ 𝔭.depth R := (tendsto_nhds_lem_22 h_step_13091).2
  push_cast at lower upper
  have aux_sym_1413 := mul_le_mul_of_nonneg_left (aux_le_lem_4973 (Nat.cast_nonneg k) lower) hd
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by rw [aux_lem_11449]; simpa only [Nat.cast_add,
      Nat.cast_one] using aux_sym_3679, ?_⟩
  rw [S.aux_sym_2338, (S.aux_sym_8186 h_step_13091).aux_sym_1544]
  push_cast
  simp only [div_eq_mul_inv] at aux_sym_1413 ⊢
  have h_step_8677 : (0 : ℝ) < k + 1 := by positivity
  set c : ℝ := ((k : ℝ) + 1)⁻¹
  have c0 : 0 ≤ c := inv_nonneg.2 h_step_8677.le
  have one : ∀ t : ℝ, c * ((k + 1) * t) = t := fun t => by
    rw [← mul_assoc, inv_mul_cancel₀ h_step_8677.ne', one_mul]
  have short : c * (aux_sym_2804 x * dist (S.K Z w) (S.aux_decl_133 a (S.K Z w))) ≤ aux_sym_2804 (S.K Z w) *
      dist (S.K Z w) (S.aux_decl_133 a (S.K Z w)) := by
    calc _ ≤ c * ((k + 1) * (aux_sym_2804 (S.K Z w) * dist (S.K Z w) (S.aux_decl_133 a (S.K Z w)))) := by
          exact mul_le_mul_of_nonneg_left
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right upper dist_nonneg) c0
      _ = _ := one _
  have e := one (S.D (S.K Z w))
  linarith [mul_le_mul_of_nonneg_left node c0, mul_le_mul_of_nonneg_left aux_sym_10973 (mul_nonneg hd c0),
    mul_le_mul_of_nonneg_left short hd]

end aux_sym_4249.AuxNs1028.AuxNs4958

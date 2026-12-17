import Proofs.Galois.GaloisNumberFieldMatrix2

set_option autoImplicit false

noncomputable section

namespace aux_sym_2832.aux_sym_7888.LinearMapTendstoNs

open Filter Topology

variable {A : Type} [AddCommGroup A] [Module ℚ A]

def aux_sym_5171 (f : A → ℝ) (x y : A) : ℝ := (f (x + y) - f (x - y)) / 4

theorem aux_eq_zero_lem_776 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) :
    f 0 = 0 ∧ ∀ y, f (-y) = f y := by
  have h0 : f 0 = 0 := by
    have := hf 0 0
    rw [add_zero, sub_zero] at this
    linarith
  refine ⟨h0, fun y => ?_⟩
  have := hf 0 y
  rw [zero_add, zero_sub] at this
  linarith

theorem aux_eq_lem_14897 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (u v y : A) :
    aux_sym_5171 f (u + v) y = aux_sym_5171 f u y + aux_sym_5171 f v y := by
  obtain ⟨h0, hneg⟩ := aux_eq_zero_lem_776 f hf
  obtain ⟨x, x', hu, aux_sym_6589⟩ : ∃ x x' : A, x + x' = u ∧ x - x' = v :=
    ⟨(1 / 2 : ℚ) • (u + v), (1 / 2 : ℚ) • (u - v), by module, by module⟩
  subst hu aux_sym_6589
  have e0 : x + x' + (x - x') = x + x := by abel
  rw [e0]
  have aux_sym_5336 : f (x + x' + y) + f (x - x' + y) = 2 * f (x + y) + 2 * f x' := by
    have := hf (x + y) x'
    rwa [show x + y + x' = x + x' + y by abel, show x + y - x' = x - x' + y by abel] at this
  have aux_sym_5555 : f (x + x' - y) + f (x - x' - y) = 2 * f (x - y) + 2 * f x' := by
    have := hf (x - y) x'
    rwa [show x - y + x' = x + x' - y by abel, show x - y - x' = x - x' - y by abel] at this
  have aux_sym_3657 : f (x + x + y) + f y = 2 * f (x + y) + 2 * f x := by
    have := hf (x + y) x
    rwa [show x + y + x = x + x + y by abel, show x + y - x = y by abel] at this
  have aux_sym_9236 : f (x + x - y) + f (-y) = 2 * f (x - y) + 2 * f x := by
    have := hf (x - y) x
    rwa [show x - y + x = x + x - y by abel, show x - y - x = -y by abel] at this
  rw [hneg] at aux_sym_9236
  unfold aux_sym_5171
  linarith

theorem aux_eq_lem_11210 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : A) :
    aux_sym_5171 f x x = f x := by
  obtain ⟨h0, -⟩ := aux_eq_zero_lem_776 f hf
  have := hf x x
  rw [sub_self, h0] at this
  unfold aux_sym_5171
  rw [sub_self, h0]
  linarith

theorem aux_lem_7253 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    aux_sym_5171 f x y = aux_sym_5171 f y x := by
  obtain ⟨-, hneg⟩ := aux_eq_zero_lem_776 f hf
  unfold aux_sym_5171
  rw [add_comm y x, show y - x = -(x - y) by abel, hneg]

def auxDef_10481 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun u => aux_sym_5171 f u y) (fun u v => aux_eq_lem_14897 f hf u v y)

def aux_sym_9652 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) : A →ₗ[ℚ] A →ₗ[ℚ] ℝ :=
  LinearMap.mk₂ ℚ (aux_sym_5171 f) (fun u v y => aux_eq_lem_14897 f hf u v y)
    (fun c u y => map_rat_smul (auxDef_10481 f hf y) c u)
    (fun u y z => by rw [aux_lem_7253 f hf, aux_eq_lem_14897 f hf, aux_lem_7253 f hf y, aux_lem_7253 f hf z])
    (fun c u y => by
      rw [aux_lem_7253 f hf, aux_lem_7253 f hf u]
      exact map_rat_smul (auxDef_10481 f hf u) c y)

theorem aux_eq_lem_14861 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    aux_sym_9652 f hf x y = aux_sym_5171 f x y := rfl

end aux_sym_2832.aux_sym_7888.LinearMapTendstoNs

namespace aux_sym_2832.aux_sym_7888

open Filter Topology aux_sym_2832.aux_sym_7888.LinearMapTendstoNs

theorem aux_lem_15501 : aux_sym_2832.aux_sym_7288.AuxNs197 := by
  intro A _ _ h C hpos hC
  have aux_sym_9176 : 2 * h 0 ≤ C := by
    have h_step_44196 := hC 0 0
    rw [add_zero, sub_zero] at h_step_44196
    have := (abs_le.mp h_step_44196).1
    linarith
  have h_step_43891 : 0 ≤ C := by linarith [hpos 0]
  have h_step_3655 : ∀ x, |h (x + x) - 4 * h x| ≤ 3 * C / 2 := by
    intro x
    have h1 := hC x x
    rw [sub_self] at h1
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    have := hpos 0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let g : ℕ → A → ℝ := fun n x => h ((2 ^ n : ℕ) • x) / 4 ^ n
  have hX : ∀ (n : ℕ) (x : A), (2 ^ (n + 1) : ℕ) • x = (2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x := by
    intro n x
    rw [pow_succ, mul_two, add_nsmul]
  have aux_sym_5024 : ∀ x n, dist (g n x) (g (n + 1) x) ≤ 3 * C / 8 * (1 / 4) ^ n := by
    intro x n
    have e : g n x - g (n + 1) x = -(h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x) - 4 * h ((2 ^ n : ℕ) • x)) / 4 ^ (n + 1) := by
      simp only [g]
      rw [hX, pow_succ]
      field_simp
      ring
    rw [Real.dist_eq, e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
    have := h_step_3655 ((2 ^ n : ℕ) • x)
    rw [div_le_iff₀ (by positivity)]
    have e2 : 3 * C / 8 * (1 / 4 : ℝ) ^ n * 4 ^ (n + 1) = 3 * C / 2 := by
      rw [pow_succ, one_div, inv_pow]
      field_simp
      ring
    rw [e2]
    exact this
  have hcs : ∀ x, CauchySeq (fun n => g n x) := fun x =>
    cauchySeq_of_le_geometric (1 / 4) (3 * C / 8) (by norm_num) (aux_sym_5024 x)
  let f : A → ℝ := fun x => limUnder atTop (fun n => g n x)
  have ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := fun x => (hcs x).tendsto_limUnder
  have hnn : ∀ x, 0 ≤ f x := fun x =>
    ge_of_tendsto' (ht x) (fun n => div_nonneg (hpos _) (by positivity))
  have h_step_18966 : ∀ x, |f x - h x| ≤ C := by
    intro x
    have := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (3 * C / 8) (by norm_num) (aux_sym_5024 x) (ht x)
    have aux_sym_6713 : g 0 x = h x := by simp [g]
    rw [aux_sym_6713, Real.dist_eq, abs_sub_comm] at this
    have aux_sym_7858 : 3 * C / 8 / (1 - 1 / 4 : ℝ) = C / 2 := by ring
    rw [aux_sym_7858] at this
    linarith
  have aux_sym_5649 : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y := by
    intro x y
    have aux_sym_4070 : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop
        (𝓝 (f (x + y) + f (x - y) - 2 * f x - 2 * f y)) :=
      ((((ht _).add (ht _)).sub ((ht x).const_mul 2)).sub ((ht y).const_mul 2))
    have t0 : Tendsto (fun n : ℕ => C * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C
      rwa [mul_zero] at this
    have aux_sym_3795 : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) t0
      have e : g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y =
          (h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • y) + h ((2 ^ n : ℕ) • x - (2 ^ n : ℕ) • y)
            - 2 * h ((2 ^ n : ℕ) • x) - 2 * h ((2 ^ n : ℕ) • y)) / 4 ^ n := by
        simp only [g]
        rw [smul_add, smul_sub]
        field_simp
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n),
        div_le_iff₀ (by positivity)]
      have e2 : C * (1 / 4 : ℝ) ^ n * 4 ^ n = C := by
        rw [one_div, inv_pow]
        field_simp
      rw [e2]
      exact hC _ _
    have := tendsto_nhds_unique aux_sym_4070 aux_sym_3795
    linarith
  refine ⟨aux_sym_9652 f aux_sym_5649, fun x y => ?_, fun x => ?_⟩
  · rw [aux_eq_lem_14861, aux_eq_lem_14861, aux_lem_7253 f aux_sym_5649]
  · rw [aux_eq_lem_14861, aux_eq_lem_11210 f aux_sym_5649]
    exact ⟨hnn x, h_step_18966 x⟩

end aux_sym_2832.aux_sym_7888

end

import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix44
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open scoped Classical

namespace AuxNs3192
variable {P : Type} [AuxNs32 P] {V : P → Type}

theorem i_sup_lt_lem_6 {K k : Type} [Finite K] [Field k] (v : AbsoluteValue k ℝ) (T : K → k) (h : T ≠ 0) :
    0 < ⨆ j, v (T j) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact lt_of_lt_of_le (v.pos_iff.2 hj) (le_ciSup (Set.finite_range fun j => v (T j)).bddAbove j)

theorem aux_lem_6282 {f g : ∀ π, AuxNs147 (V π) → ℝ} (h : AuxNs3956 V f) (e : ∀ π τ, g π τ = f π τ) : AuxNs3956 V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem aux_lem_16172 {f g : ∀ π, AuxNs147 (V π) → ℝ} (h : aux_sym_87 V f) (e : ∀ π τ, g π τ = f π τ) : aux_sym_87 V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem aux_le_lem_7938 {f : ∀ π, AuxNs147 (V π) → ℝ} (h : aux_sym_87 V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := h
  rw [(e π τ).2]
  exact div_nonneg (Real.iSup_nonneg fun _ => τ.v.nonneg _) (Real.iSup_nonneg fun _ => τ.v.nonneg _)

theorem log_lt_lem_28 {f : ∀ π, AuxNs147 (V π) → ℝ} (h : AuxNs3956 V f) : ∃ (n : P → ℕ) (g : ∀ π, AuxNs147 (V π) → ℝ), AuxNs5212 n ∧
    aux_sym_87 V g ∧ (∀ π τ, 0 < g π τ) ∧ ∀ π τ, ((n π : ℝ) + 1) * f π τ = Real.log (g π τ) := by
  obtain ⟨I, J, S, T, n, hn, hS, hT, e⟩ := h
  refine ⟨n, fun π τ => (⨆ i, τ.v (S π τ i)) / ⨆ j, τ.v (T π τ j), hn,
    ⟨I, J, S, T, hS, hT, fun π τ => ⟨(e π τ).2.1, rfl⟩⟩, fun π τ => ?_, fun π τ => ?_⟩
  · have := hS.1.1 π
    have := hT.1.1 π
    exact div_pos (i_sup_lt_lem_6 τ.v _ (e π τ).1) (i_sup_lt_lem_6 τ.v _ (e π τ).2.1)
  · have := hS.1.1 π
    have := hT.1.1 π
    rw [(e π τ).2.2, Real.log_div (i_sup_lt_lem_6 τ.v _ (e π τ).1).ne' (i_sup_lt_lem_6 τ.v _ (e π τ).2.1).ne']

theorem of_log_lem_6 {f g : ∀ π, AuxNs147 (V π) → ℝ} {n : P → ℕ} (hn : AuxNs5212 n) (hg : aux_sym_87 V g) (hp : ∀ π τ, 0 < g π τ)
    (e : ∀ π τ, ((n π : ℝ) + 1) * f π τ = Real.log (g π τ)) : AuxNs3956 V f := by
  obtain ⟨I, J, S, T, hS, hT, eg⟩ := hg
  refine ⟨I, J, S, T, n, hn, hS, hT, fun π τ => ?_⟩
  have := hS.1.1 π
  have := hT.1.1 π
  have aux_sym_4786 := i_sup_lt_lem_6 τ.v _ (eg π τ).1
  have hS0 : 0 < ⨆ i, τ.v (S π τ i) := by
    have h := hp π τ
    rw [(eg π τ).2] at h
    exact (div_pos_iff_of_pos_right aux_sym_4786).1 h
  refine ⟨fun h0 => ?_, (eg π τ).1, ?_⟩
  · rw [h0] at hS0
    simp at hS0
  · rw [e, (eg π τ).2, Real.log_div hS0.ne' aux_sym_4786.ne']

theorem log_eq_lem_52 (x : ℝ) (hx : 0 ≤ x) : Real.log (max x 1 * (max x⁻¹ 1)⁻¹) = Real.log x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp
  rcases le_total x 1 with h1 | h1
  · rw [max_eq_right h1, max_eq_left (one_le_inv₀ h |>.2 h1), inv_inv, one_mul]
  · rw [max_eq_left h1, max_eq_right (inv_le_one_of_one_le₀ h1), inv_one, mul_one]

theorem aux_lt_lem_1106 (x : ℝ) : 0 < max x 1 * (max x⁻¹ 1)⁻¹ :=
  mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _)))

theorem log_eq_lem_27 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_i_inf_eq_lem_2 {ι : Type} [Finite ι] [Nonempty ι] (G : ι → ℝ) (hG : ∀ i, 0 < G i) :
    ⨅ i, Real.log (G i) = Real.log (⨅ i, G i) := by
  obtain ⟨i₀, e⟩ := exists_eq_ciInf_of_finite (f := G)
  rw [← e]
  refine le_antisymm (ciInf_le (Set.finite_range _).bddBelow i₀) (le_ciInf fun i => ?_)
  exact Real.log_le_log (hG i₀) (e ▸ ciInf_le (Set.finite_range G).bddBelow i)

end AuxNs3192
end aux_sym_5167.aux_sym_7037

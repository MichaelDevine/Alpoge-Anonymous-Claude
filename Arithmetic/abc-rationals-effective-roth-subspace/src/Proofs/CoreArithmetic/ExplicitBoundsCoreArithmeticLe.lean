import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs2062

namespace ExplicitBounds

private theorem core_arithmetic_le_of_abs_lem_44 {α : Type} (pl : List α) (c a b a' b' : α → ℝ)
    (t δ : ℝ) (hc : ∀ f ∈ pl, 0 ≤ c f)
    (hab : ∀ f ∈ pl, |a f - t * a' f| ≤ δ ∧ |b f - t * b' f| ≤ δ) :
    (pl.map fun f => c f * (a f + b f)).sum ≤
      t * (pl.map fun f => c f * (a' f + b' f)).sum + 2 * δ * (pl.map c).sum := by
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine List.sum_le_sum fun f hf => ?_
  obtain ⟨ha, hb⟩ := hab f hf
  have h : a f + b f ≤ t * (a' f + b' f) + 2 * δ := by
    linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]
  linarith [mul_le_mul_of_nonneg_left h (hc f hf)]

theorem abs_le_lem_978 {L₁ L₂ : Type} [Lattice L₁] [PlacedTensorLiouville.ConvexMeasureNs2062 L₁] [Lattice L₂] [PlacedTensorLiouville.ConvexMeasureNs2062 L₂]
    (a b : L₁) (a' b' : L₂) (α β : ℝ)
    (ha : |PlacedTensorLiouville.ConvexMeasureNs2062.val a - PlacedTensorLiouville.ConvexMeasureNs2062.val a'| ≤ α)
    (hab : |PlacedTensorLiouville.ConvexMeasureNs2062.val (a ⊓ b) - PlacedTensorLiouville.ConvexMeasureNs2062.val (a' ⊓ b')| ≤ β) :
    |PlacedTensorLiouville.ConvexMeasureNs2062.rel a b - PlacedTensorLiouville.ConvexMeasureNs2062.rel a' b'| ≤ α + β := by
  rw [abs_le] at ha hab ⊢
  unfold PlacedTensorLiouville.ConvexMeasureNs2062.rel
  constructor <;> linarith [ha.1, ha.2, hab.1, hab.2]

theorem abs_le_lem_2186 {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ)
    (hδ : 0 ≤ δ) (hc : ∀ f ∈ pl, 0 ≤ c f) (hR : |R - R'| ≤ δ)
    (hab : ∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ)
    (h : ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e) :
    ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
      (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ) := by
  have hs := core_arithmetic_le_of_abs_lem_44 pl c a b a' b' 1 δ hc (by simpa using hab)
  have hD : ((pl.map c).sum - γ) * (R' - R) ≤ |(pl.map c).sum - γ| * δ := by
    rw [abs_sub_comm] at hR
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  linarith

theorem abs_le_lem_1960 {α : Type} (pl : List α) (c a b a' b' : α → ℝ)
    (γ R D l₀ η e : ℝ) (hl₀ : 0 < l₀) (hη : 0 ≤ η) (hc : ∀ f ∈ pl, 0 ≤ c f)
    (hR : |R - l₀ * D| ≤ η * l₀)
    (hab : ∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀)
    (h : ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e) :
    ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
      ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀) := by
  have hs := core_arithmetic_le_of_abs_lem_44 pl c a b a' b' l₀ (η * l₀) hc hab
  have hD : ((pl.map c).sum - γ) * (l₀ * D - R) ≤ |(pl.map c).sum - γ| * (η * l₀) := by
    rw [abs_sub_comm] at hR
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  refine le_of_mul_le_mul_left ?_ hl₀
  rw [mul_add, mul_add, mul_div_cancel₀ e hl₀.ne']
  linarith

theorem core_arithmetic_le_lem_272 {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ)
    (hk : pl.length ≤ k) (hb : 0 ≤ b) (hc : ∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) :
    0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b := by
  have h := List.sum_le_length_nsmul (pl.map c) b (by simpa using fun f hf => (hc f hf).2)
  rw [List.length_map, nsmul_eq_mul] at h
  exact ⟨List.sum_nonneg (by simpa using fun f hf => (hc f hf).1),
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hb)⟩

theorem core_arithmetic_lt_of_prime_lem_2 {q : ℕ} {J : ℝ} (hq : q.Prime) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (h_le_hyp_12064 : (q : ℝ) ≤ 2 * J ^ 10) : 0 < J := by
  refine matrix_eq_zero_lem_168.lt_of_ne' fun h0 => ?_
  subst h0
  norm_num at h_le_hyp_12064
  exact Nat.not_prime_zero (h_le_hyp_12064 ▸ hq)

end ExplicitBounds

import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334DerivExists
import Proofs.CoreArithmetic.CombinatoricsGraphNs334CombinatoricsGraphNs98

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.ArtinGaloisNs2118
open CombinatoricsGraphNs334

variable {σ α δ S γ : Type} [Fintype σ] [Fintype α] [Fintype δ] [Fintype S] [Fintype γ] {K : ℕ}
  (X : CombinatoricsGraphNs98 σ α Unit δ S K 0)

def mvpoly_poly_eq_lem_28 (hf : ∀ s ξ, X.fibre s ξ = 1) : AbelianHeightsNs104 σ α δ S K where
  domain := X.domain
  reduced := X.reduced
  null := X.base
  form := X.form
  size := X.size
  isOpen := X.isOpen
  isPreconnected := X.isPreconnected
  val_fld_4358 := X.val_fld_4358
  abelian_heights_mem_lem_42 := X.abelian_heights_mem_lem_42
  abs_exists_lem_484 := X.prop_fld_250
  card_abs_exists_lem_10 s j := by simpa only [pow_zero, one_mul] using X.card_abs_exists_lem_10 s j
  conjugate s s' ξ hξ := by
    obtain ⟨val_fld_48, h_step_hyp_30254, c, d, hc, -, h₁, -, h₃⟩ := X.conjugate s s' ξ hξ
    exact ⟨val_fld_48, h_step_hyp_30254, c, hc, h₁, by rwa [pow_zero, mul_one] at h₃⟩
  reduce s ξ hξ := by
    obtain ⟨s', val_fld_48, h_step_hyp_30254, c, d, hc, -, h₁, -, h₃⟩ := X.reduce s ξ hξ
    exact ⟨s', val_fld_48, h_step_hyp_30254, c, hc, h₁, by rwa [pow_zero, mul_one] at h₃⟩
  upper := by
    obtain ⟨R, C, U, h₁, h₂, h₃, h₄⟩ := X.upper
    exact ⟨R, C, U, h₁, h₂, h₃, fun s ξ hξ => ⟨(h₄ s ξ hξ).1, (h₄ s ξ hξ).2.2⟩⟩
  lower s ξ hξ := (X.lower s ξ hξ).1
  compact := X.compact
  prop_fld_526 s ξ hξ c v h := X.prop_fld_526 s ξ hξ c 0 v h fun b => by
    simp only [hf, zero_mul]
    exact hasDerivAt_const _ _

def prodDef_32 (χ : γ → α) (e N : ℕ) (s : S) (ξ : σ → ℂ) : δ ⊕ α × α → ℂ :=
  Sum.elim (fun j => (∏ c, X.base s ξ (χ c)) * X.form s ξ j ^ e) fun q => X.base s ξ q.1 ^ N * X.base s ξ q.2

def abelianHeightsDef (A N : ℕ) : ℕ := (A + 2) ^ (2 * (N + 1) + 2)

theorem combinatorics_graph_le_lem_1866 (A N : ℕ) : A * A ≤ abelianHeightsDef A N ∧ (N + 2) * (2 * A + 1) ≤ abelianHeightsDef A N ∧
    (2 * (A + 1)) ^ (N + 1) ≤ abelianHeightsDef A N := by
  have sq : (A + 2) ^ 2 ≤ abelianHeightsDef A N := Nat.pow_le_pow_right (by omega) (by omega)
  have two : N + 2 ≤ (A + 2) ^ (2 * (N + 1)) :=
    calc N + 2 ≤ 2 ^ (N + 1) := Nat.lt_two_pow_self
      _ ≤ (A + 2) ^ (N + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans (by nlinarith) sq, ?_, ?_⟩
  · calc (N + 2) * (2 * A + 1) ≤ (A + 2) ^ (2 * (N + 1)) * (A + 2) ^ 2 :=
          Nat.mul_le_mul two (by nlinarith)
      _ = _ := by rw [abelianHeightsDef, pow_add]
  · calc (2 * (A + 1)) ^ (N + 1) ≤ ((A + 2) ^ 2) ^ (N + 1) := Nat.pow_le_pow_left (by nlinarith) _
      _ = (A + 2) ^ (2 * (N + 1)) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem combinatorics_graph_eq_of_card_lem_18 {χ : γ → α} {e N : ℕ} (hN : Fintype.card γ + K * e = N + 1) {s s' : S}
    {ξ val_fld_48 : σ → ℂ} {c : ℂ} (h₁ : X.base s ξ = c • X.base s' val_fld_48) (h₃ : X.form s ξ = c ^ K • X.form s' val_fld_48) :
    prodDef_32 X χ e N s ξ = c ^ (N + 1) • prodDef_32 X χ e N s' val_fld_48 := by
  funext o
  rcases o with j | ⟨a, b⟩
  · simp only [prodDef_32, Sum.elim_inl, h₁, h₃, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, mul_pow, ← pow_mul, ← hN, pow_add]
    ring
  · simp only [prodDef_32, Sum.elim_inr, h₁, Pi.smul_apply, smul_eq_mul, mul_pow, pow_succ]
    ring

theorem norm_le_of_card_lem_2 {χ : γ → α} {e N : ℕ} (he : Fintype.card γ + e ≤ N + 1) (s : S) {ξ : σ → ℂ} {C : ℝ}
    (hC : 1 ≤ C) (h₁ : ∀ a, ‖X.base s ξ a‖ ≤ C) (h₃ : ∀ j, ‖X.form s ξ j‖ ≤ C) :
    ‖prodDef_32 X χ e N s ξ‖ ≤ C ^ (N + 1) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => ?_
  rcases o with j | ⟨a, b⟩
  · simp only [prodDef_32, Sum.elim_inl, norm_mul, norm_pow, norm_prod]
    calc _ ≤ (∏ _c : γ, C) * C ^ e := by
          gcongr with c
          · exact h₁ _
          · exact h₃ j
      _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_add]
        exact pow_le_pow_right₀ hC he
  · simp only [prodDef_32, Sum.elim_inr, norm_mul, norm_pow]
    calc _ ≤ C ^ N * C := by gcongr <;> exact h₁ _
      _ = _ := (pow_succ C N).symm

theorem norm_exists_lem_90 (χ : γ → α) (e N : ℕ) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    ∃ a, (1 / 2 : ℝ) ^ (N + 1) ≤ ‖prodDef_32 X χ e N s ξ (.inr (a, a))‖ := by
  obtain ⟨⟨a, ha⟩, -⟩ := X.lower s ξ hξ
  refine ⟨a, ?_⟩
  simp only [prodDef_32, Sum.elim_inr, norm_mul, norm_pow, ← pow_succ]
  gcongr

theorem combinatorics_graph_eq_of_card_lem_4 {A : ℕ} (hA : X.Sized2 A) (hK : 0 < K) (χ : γ → α) {e N : ℕ}
    (hN : Fintype.card γ + K * e = N + 1) :
    ∃ Y : System σ (δ ⊕ α × α) S (abelianHeightsDef A N),
      Y.domain = X.domain ∧ Y.reduced = X.reduced ∧ Y.value = prodDef_32 X χ e N := by
  obtain ⟨hσ, -, -, -, hS⟩ := hA.card
  have he : Fintype.card γ + e ≤ N + 1 := by nlinarith
  obtain ⟨b₁, b₂, b₃⟩ := combinatorics_graph_le_lem_1866 A N
  have hAB : A ≤ abelianHeightsDef A N := by nlinarith
  refine ⟨
    { domain := X.domain
      reduced := X.reduced
      value := prodDef_32 X χ e N
      pos := by unfold abelianHeightsDef; positivity
      card_abs_ne_zero_lem_2 := by omega
      card_le_lem_416 := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      val_fld_4358 := X.val_fld_4358
      abelian_heights_mem_lem_42 := X.abelian_heights_mem_lem_42
      combinatorics_graph_exists_lem_66 := fun s o => ?_
      conjugate := fun s s' ξ hξ => ?_
      reduce := fun s ξ hξ => ?_
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, rfl⟩
  · have hF (j) : CombinatoricsGraphNs868 X.domain A fun ξ => X.form s ξ j :=
      (hA.form s j).congr fun ξ _ => by rw [pow_zero, one_mul]
    rcases o with j | ⟨a, b⟩
    · have h₃ := CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.univ) fun c _ => hA.base s (χ c)
      refine ((h₃.mul ((hF j).pow e)).congr fun ξ _ => rfl).mono ?_
      rw [Finset.card_univ]
      have := Nat.mul_le_mul he (show A + Fintype.card σ ≤ 2 * A + 1 by omega)
      nlinarith
    · refine ((((hA.base s a).pow N).mul (hA.base s b)).congr fun ξ _ => rfl).mono ?_
      have := Nat.mul_le_mul_left N (show A + Fintype.card σ ≤ 2 * A + 1 by omega)
      nlinarith
  · obtain ⟨val_fld_48, h_step_hyp_30254, c, d, hc, -, h₁, -, h₃⟩ := X.conjugate s s' ξ hξ
    rw [pow_zero, mul_one] at h₃
    exact ⟨val_fld_48, h_step_hyp_30254, c ^ (N + 1), pow_ne_zero _ hc, combinatorics_graph_eq_of_card_lem_18 X hN h₁ h₃⟩
  · obtain ⟨s', val_fld_48, h_step_hyp_30254, c, d, hc, -, h₁, -, h₃⟩ := X.reduce s ξ hξ
    rw [pow_zero, mul_one] at h₃
    exact ⟨s', val_fld_48, h_step_hyp_30254, c ^ (N + 1), pow_ne_zero _ hc, combinatorics_graph_eq_of_card_lem_18 X hN h₁ h₃⟩
  obtain ⟨mem, hC⟩ := hA.upper ξ hξ _ hAB t ht
  refine ⟨mem, fun s => ?_⟩
  obtain ⟨h₁, -, h₃⟩ := hC s
  have succ : (A : ℝ) ≤ A + 1 := by linarith
  have up := norm_le_of_card_lem_2 X (χ := χ) he s (C := A + 1) (by linarith [A.cast_nonneg (α := ℝ)])
    (fun a => (h₁ a).trans succ) fun j => (h₃ j).trans succ
  obtain ⟨a, low⟩ := norm_exists_lem_90 X χ e N s hξ
  have coeff_exists_of_mvpoly_poly_lem_32 := low.trans (norm_le_pi_norm (prodDef_32 X χ e N s ξ) (.inr (a, a)))
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ((2 * (A + 1)) ^ (N + 1) : ℝ) ≤ abelianHeightsDef A N := by exact_mod_cast b₃
  calc _ ≤ ((A : ℝ) + 1) ^ (N + 1) := up
    _ = (2 * (A + 1)) ^ (N + 1) * (1 / 2) ^ (N + 1) := by rw [← mul_pow]; congr 1; ring
    _ ≤ _ := by gcongr

theorem combinatorics_graph_prop_lem_108 (hf : ∀ s ξ, X.fibre s ξ = 1) {χ : γ → α} {e N B : ℕ} {Y : System σ (δ ⊕ α × α) S B}
    (hr : Y.reduced = X.reduced) (core_arithmetic_eq_lem_15176 : Y.value = prodDef_32 X χ e N) : Y.IsHasDerivEqZeroPred Sum.inr := by
  intro s ξ hξ c v h
  rw [hr] at hξ
  obtain ⟨⟨a₀, ha⟩, -⟩ := X.lower s ξ hξ
  have a0 : X.base s ξ a₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le ha)
  refine (mvpoly_poly_eq_lem_28 X hf).combinatorics_graph_eq_zero_of_has_deriv_lem (CombinatoricsGraphNs832.combinatorics_graph_eq_lem_3800 (k := K) (β := δ) a₀ N) hξ (pow_ne_zero N a0) (e := c)
    fun a => ?_
  have := h (a₀, a)
  rw [core_arithmetic_eq_lem_15176] at this
  exact this

theorem combinatorics_graph_prop_lem_604 (hf : ∀ s ξ, X.fibre s ξ = 1) {χ : γ → α} {t : ℝ} (hχ : X.IsExpNormExistsPred4 χ t) (ht : 0 < t)
    {e N B : ℕ} {Y : System σ (δ ⊕ α × α) S B} (hd : Y.domain = X.domain) (hr : Y.reduced = X.reduced)
    (core_arithmetic_eq_lem_15176 : Y.value = prodDef_32 X χ e N) (j : δ) : Y.Dominates Sum.inr (.inl j) := by
  intro s ε hε
  obtain ⟨E, up⟩ := (mvpoly_poly_eq_lem_28 X hf).exp_norm_prod_le_lem hχ ((CombinatoricsGraphNs832.right (k := K) (α := α) j).pow e)
  have low : ∀ s, ∀ ξ ∈ X.reduced, (1 / 2 : ℝ) ^ (N + 1) ≤ ‖Y.value s ξ ∘ Sum.inr‖ := by
    intro s ξ hξ
    obtain ⟨a, ha⟩ := norm_exists_lem_90 X χ e N s hξ
    rw [core_arithmetic_eq_lem_15176]
    exact ha.trans (norm_le_pi_norm (prodDef_32 X χ e N s ξ ∘ Sum.inr) (a, a))
  have c0 : (0 : ℝ) < (1 / 2) ^ (N + 1) := by positivity
  obtain ⟨K₀, hK, sub, mem⟩ := X.compact (E / (ε * (1 / 2) ^ (N + 1)) / t)
  refine ⟨K₀, hK, hd ▸ sub, fun ξ hξ h0 => ?_, fun ξ hξ h => ?_⟩
  · obtain ⟨s', val_fld_48, h_step_hyp_30254, a, ha, h⟩ := Y.reduce s ξ (hd ▸ sub hξ)
    have h1 := low s' val_fld_48 (hr ▸ h_step_hyp_30254)
    have h2 : Y.value s' val_fld_48 ∘ Sum.inr = 0 := by
      rw [h] at h0
      exact (smul_eq_zero_iff_right ha).1 h0
    rw [h2, norm_zero] at h1
    exact absurd h1 (not_le.2 c0)
  · rw [hr] at hξ
    have h1 : ε * (1 / 2) ^ (N + 1) ≤ E * Real.exp (-(t * X.size ξ)) := by
      refine ((mul_le_mul_of_nonneg_left (low s ξ hξ) hε.le).trans h).trans ?_
      rw [core_arithmetic_eq_lem_15176]
      exact up s ξ hξ
    refine mem ξ hξ ?_
    have h2 : ε * (1 / 2) ^ (N + 1) * Real.exp (t * X.size ξ) ≤ E := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (t * X.size ξ)).le
      rwa [mul_assoc E, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
    have h3 := Real.add_one_le_exp (t * X.size ξ)
    rw [le_div_iff₀ ht, le_div_iff₀ (mul_pos hε c0)]
    nlinarith [mul_pos hε c0]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.ArtinGaloisNs2118

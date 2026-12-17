module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField19

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

private lemma aux_lt_lem_202 {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (aux_sym_6589 : IsNonarchimedean v) {a b c d : L} (ha : v a ≤ 1) (hd : v d ≤ 1)
    (hab : v (a - b) < 1) (hcd : v (c - d) < 1) : v (a * c - b * d) < 1 := by
  have h1 : v (a * (c - d)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) ha) hcd
  have h2 : v ((a - b) * d) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) hd) hab
  have h : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [h]
  exact lt_of_le_of_lt (aux_sym_6589 _ _) (max_lt h1 h2)

private lemma aux_le_lem_6569 {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (aux_sym_6589 : IsNonarchimedean v) {a b : L} (hb : v b ≤ 1) (hab : v (a - b) < 1) : v a ≤ 1 := by
  have h : a = (a - b) + b := by ring
  rw [h]
  exact (aux_sym_6589 _ _).trans (max_le hab.le hb)

private lemma aux_sym_6926 {F L : Type} [Field F] [Field L] [Algebra F L]
    {v : AbsoluteValue L ℝ} (aux_sym_6589 : IsNonarchimedean v) {σ : L ≃ₐ[F] L}
    (hσ : ∀ x, v x ≤ 1 → v (σ x - x) < 1) (n : ℕ) :
    ∀ x, v x ≤ 1 → v ((σ ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := hσ x hx
    have h2 : v (σ x) ≤ 1 := aux_le_lem_6569 aux_sym_6589 hx h1
    rw [pow_succ, AlgEquiv.mul_apply]
    have h : (σ ^ n) (σ x) - x = ((σ ^ n) (σ x) - σ x) + (σ x - x) := by ring
    rw [h]
    exact lt_of_le_of_lt (aux_sym_6589 _ _) (max_lt (ih _ h2) h1)

private lemma finset_prod_lt_lem_2 {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (aux_sym_6589 : IsNonarchimedean v) {f : ℕ → L} {b : L} (hb : v b ≤ 1)
    (hf : ∀ j, v (f j - b) < 1) (n : ℕ) :
    v (∏ j ∈ Finset.range n, f j - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have aux_sym_9715 : v (b ^ n) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ (v.nonneg _) hb
    exact aux_lt_lem_202 aux_sym_6589 (aux_le_lem_6569 aux_sym_6589 aux_sym_9715 ih) hb ih (hf n)

open scoped Classical in
private lemma eq_of_weierstrass_alg_hom_lem {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) :
    (aux_sym_5431 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some x y h => rfl

open scoped Classical in
private lemma eq_of_weierstrass_alg_hom_lem_7 {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) (c : ℤ)
    (hP : aux_sym_5431 W σ P = c • P) (n : ℕ) :
    ((c ^ n) • P).xRep 0 = (σ ^ n) (P.xRep 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (c ^ (n + 1)) • P = aux_sym_5431 W σ ((c ^ n) • P) := by
      rw [map_zsmul, hP, smul_smul, ← pow_succ]
    rw [h, eq_of_weierstrass_alg_hom_lem, ih, pow_succ', AlgEquiv.mul_apply]

open scoped Classical in
theorem aux_lem_30538 : weierstrassNumberFieldAlgHomDef_11 := by
  intro F _ _ W v δ p σ P c aux_sym_6589 hΔ _ _ _ hδ hσ hP hX
  set W' := W.baseChange (AlgebraicClosure F) with hW'
  have h_step_49070 : W'.Δ = algebraMap F _ W.Δ := by simp [W', WeierstrassCurve.baseChange]
  have hb₂ : W'.b₂ = algebraMap F _ W.b₂ := by simp [W', WeierstrassCurve.baseChange]
  have h_step_8880 : δ ^ 12 ≠ 0 := by
    rw [hδ, h_step_49070]
    exact (map_ne_zero _).mpr hΔ
  have aux_sym_6035 : δ ^ 2 ≠ 0 := by
    intro h0
    apply h_step_8880
    rw [show 12 = 2 * 6 by norm_num, pow_mul, h0, zero_pow (by norm_num)]
  set η := σ (δ ^ 2) / δ ^ 2 with h_step_4823
  have h_step_2237 : ∀ n : ℕ, (σ ^ n) (δ ^ 2) = (∏ j ∈ Finset.range n, (σ ^ j) η) * δ ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, show σ (δ ^ 2) = η * δ ^ 2 from
        (div_mul_cancel₀ _ aux_sym_6035).symm, map_mul, ih, Finset.prod_range_succ]
      ring
  have hfix : σ (δ ^ 12) = δ ^ 12 := by rw [hδ, h_step_49070, AlgEquiv.commutes]
  have h_step_933 : η ^ 6 = 1 := by
    rw [h_step_4823, div_pow, ← map_pow, ← pow_mul, show 2 * 6 = 12 from rfl, hfix, div_self h_step_8880]
  have hη : v η ≤ 1 := by
    have h : v η ^ 6 = 1 := by rw [← map_pow, h_step_933, map_one]
    exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) (by norm_num)).mp h).le
  have hu : v (∏ j ∈ Finset.range 6, (σ ^ j) η - 1) < 1 := by
    have h := finset_prod_lt_lem_2 aux_sym_6589 hη (fun j ↦ aux_sym_6926 aux_sym_6589 hσ j η hη) 6
    rwa [h_step_933] at h
  have hN : (σ ^ 6) (36 * P.xRep 0 + 3 * W'.b₂) =
      36 * ((c ^ 6) • P).xRep 0 + 3 * W'.b₂ := by
    rw [eq_of_weierstrass_alg_hom_lem_7 W σ P c hP 6, hb₂, map_add, map_mul, map_mul, AlgEquiv.commutes,
      map_ofNat, map_ofNat]
  have h_step_495 : (σ ^ 6) (δ ^ 2) ≠ 0 := (map_ne_zero _).mpr aux_sym_6035
  have h_step_40211 : weierstrassDef_48 W' δ ((c ^ 6) • P) =
      (σ ^ 6) (weierstrassDef_48 W' δ P) * ∏ j ∈ Finset.range 6, (σ ^ j) η := by
    rw [show ∏ j ∈ Finset.range 6, (σ ^ j) η = (σ ^ 6) (δ ^ 2) / δ ^ 2 by
      rw [h_step_2237, mul_div_cancel_right₀ _ aux_sym_6035]]
    simp only [weierstrassDef_48]
    rw [map_div₀, hN]
    field_simp
  rw [h_step_40211]
  have h_step_52860 := aux_sym_6926 aux_sym_6589 hσ 6 _ hX
  have h := aux_lt_lem_202 aux_sym_6589 (aux_le_lem_6569 aux_sym_6589 hX h_step_52860) (by simp) h_step_52860 hu
  simpa using h

end AuxNs3019

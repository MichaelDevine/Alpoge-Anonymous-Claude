module
public import Proofs.AbelianHeights.LangLogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Lang
open AbcStatement NumberField Height MvPolynomial Module

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {P : MvPolynomial σ ℤ} {a b : ℕ} (h : Bounded2 a P)
    (hab : a ≤ b) : Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {t : σ → F} {a b : ℕ}
    (h : Exceptional a t) (hab : a ≤ b) : Exceptional b t :=
  let ⟨H, hH, hb, ht⟩ := h
  ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hab, ht⟩

private theorem artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {a b : ℕ}
    (h : QuotOfSize a w x) (hab : a ≤ b) : QuotOfSize b w x :=
  let ⟨u, v, hu, core_arithmetic_eq_lem_15176, coeff_ne_zero_of_val_lem, he⟩ := h
  ⟨u, v, witt_subspace_prop_of_mvpoly_poly_lem_190 hu hab, witt_subspace_prop_of_mvpoly_poly_lem_190 core_arithmetic_eq_lem_15176 hab, coeff_ne_zero_of_val_lem, he⟩

private theorem abelian_heights_prop_lem_648 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {a b : ℕ}
    (h : IsWittSubspaceLePred70 a P T) (hab : a ≤ b) : IsWittSubspaceLePred70 b P T :=
  ⟨h.1.trans hab, h.2.1, fun i => abelian_heights_prop_lem_178 (h.2.2.1 i) hab,
    fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2.2 j) hab⟩

private theorem abelian_heights_prop_lem_116 {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f} {a b : ℕ} (h : IsWittSubspaceLePred178 a 𝒞) (hab : a ≤ b) : IsWittSubspaceLePred178 b 𝒞 :=
  ⟨h.1.trans hab, fun t => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.1 t).1 hab, witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.1 t).2 hab⟩,
    fun t i c => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2.1 t i c) hab,
    fun t c l i => artin_galois_prop_lem_1126 (h.2.2.2 t c l i) hab⟩

private theorem abelian_heights_le_lem_446 (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.IsPrimeSpectrumIdealNormIdealLtPred4 y := by
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_)
    (Nat.cast_nonneg _)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem abelian_heights_eq_lem_2516 : IsCoreArithmeticEqPred2392 := by
  intro G G' hGG' hS hV g P T m f 𝒞 hP h𝒞 hf hq F _ _ y hy
  have hG := hGG'.1
  obtain ⟨p, q, hp, hH⟩ := hS g P T f hP hf hq
  have hgg : g ≤ 2 * G g + g := Nat.le_add_left g _
  have hV' := hV (2 * G g + g) P T m 0 (P.n + 1) f 𝒞 p q (abelian_heights_prop_lem_648 hP hgg)
    (abelian_heights_prop_lem_116 h𝒞 hgg) (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (hp i).1 (by omega)) (fun i => (hp i).2)
    F y hy
  have h2 : G g + G g ≤ G^[2] g := hG.log_le_lem_14 (i := 1) le_rfl le_rfl
  have h3 : 2 * G g + g ≤ G^[3] g := by
    rw [two_mul]; exact hG.log_le_lem_14 h2 (hG.core_arithmetic_le_lem_262 2 g)
  rcases hH F y hy with hE | h_step_hyp_7254
  · exact Or.inl (abelian_heights_prop_lem_178 hE (hGG'.le (i := 1) le_rfl (by norm_num)))
  rcases hV' with hE | h_step_hyp_43296
  · exact Or.inl (abelian_heights_prop_lem_178 hE (hGG'.le (hG.abelian_heights_le_lem_2 h3) (by norm_num)))
  right
  set d := finrank ℚ F
  set b := g + d
  have hm : m ≤ G^[2] g := hG.up ((h𝒞.1.trans' (by omega)).trans (hG.core_arithmetic_le_lem_262 0 g)) (by norm_num)
  have hA : 2 * G g * m ≤ G' g := hGG'.le (hG.tensor_liouville_le_lem_8 (by omega) hm) (by norm_num)
  have hb2 : G g + G g ≤ G^[2] b := h2.trans (hG.core_arithmetic_le_lem_2330 le_rfl (by omega))
  have hR : G (2 * G g + g + d) ≤ G^[4] b := by
    refine hG.abelian_heights_le_lem_2 ?_
    rw [two_mul, add_assoc]; exact hG.log_le_lem_14 hb2 (hG.core_arithmetic_le_lem_262 2 b)
  have hB : 2 * G g + 2 * G g * G (2 * G g + g + d) ≤ G' b := by
    have h4 : 2 * G g ≤ G^[4] b := hG.up (i := 2) (by omega) (by norm_num)
    have := hG.log_le_lem_14 (hG.up h4 (by norm_num : 4 ≤ 5)) (hG.tensor_liouville_le_lem_8 h4 hR)
    exact hGG'.le this (by norm_num)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have htc := abelian_heights_le_lem_446 P y
  have hA' : (2 * G g * m : ℝ) ≤ G' g := by exact_mod_cast hA
  have hB' : (2 * G g + 2 * G g * G (2 * G g + g + d) : ℝ) ≤ G' b := by exact_mod_cast hB
  simp only [wittSubspaceDef_390, Nat.cast_zero, zero_add] at h_step_hyp_43296 ⊢
  push_cast at h_step_hyp_43296 ⊢
  set h := logHeight y / d
  set L := logHeight (fun i => aeval y (p i)) / d
  set R : ℝ := ↑(G (2 * G g + g + d))
  set D := 1 + Real.log |(discr F : ℝ)|
  have h0 : 0 ≤ h := div_nonneg (logHeight_nonneg _) hd.le
  have h_le_hyp_14732 : h ≤ G g * (1 + L) := by
    rw [div_le_iff₀ hd]
    calc logHeight y ≤ G g * (d + logHeight fun i => aeval y (p i)) := h_step_hyp_7254
      _ = G g * (1 + L) * d := by simp only [L]; field_simp
  have hε : (G g : ℝ) * (1 / (2 * G g + g + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_le_hyp_724 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hl : h ≤ 2 * G g + 2 * G g * m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + 2 * G g * R * D := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_43296 h_le_hyp_724, mul_le_mul_of_nonneg_right hε h0]
  nlinarith [mul_le_mul_of_nonneg_right hA' htc,
    mul_le_mul_of_nonneg_right hB' (by linarith : (0 : ℝ) ≤ D),
    mul_nonneg h_le_hyp_724 (by linarith : (0 : ℝ) ≤ D - 1)]

end Arithmetic2.V.EffectiveForm.Lang

module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656

public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848

open AbcStatement NumberField Height Module Arithmetic2.V.EffectiveForm MvPolynomial

namespace AbelianHeightsNs238

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem abelian_heights_prop_lem_178 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem artin_galois_prop_lem_1126 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, coeff_ne_zero_of_val_lem, heq⟩ := hx
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, coeff_ne_zero_of_val_lem, heq⟩

theorem abelian_heights_prop_lem_648 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : IsWittSubspaceLePred70 g P T) : IsWittSubspaceLePred70 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => abelian_heights_prop_lem_178 h (hP.2.2.1 b), fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hP.2.2.2 j)⟩

theorem abelian_heights_prop_lem_116 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : Arithmetic2.V.WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f} (h𝒞 : IsWittSubspaceLePred178 g 𝒞) : IsWittSubspaceLePred178 g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h (h𝒞.2.1 t).1, witt_subspace_prop_of_mvpoly_poly_lem_190 h (h𝒞.2.1 t).2⟩,
    fun t i a => witt_subspace_prop_of_mvpoly_poly_lem_190 h (h𝒞.2.2.1 t i a), fun t a l i => artin_galois_prop_lem_1126 h (h𝒞.2.2.2 t a l i)⟩

theorem abelian_heights_le_lem_486 {X Y A t ε m B E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (h_sum_le_hyp_16 : 2 * A * ε ≤ 1)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + ε * X + B) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C := by
  have h_step_hyp_4904 : 0 ≤ E := le_trans (by positivity) hE
  have val_fld_5594 : 0 ≤ C := le_trans (by positivity) hC
  rcases lt_or_ge X 0 with hX | hX
  · have : 0 ≤ E * t := mul_nonneg h_step_hyp_4904 ht
    linarith
  have h3 : A * Y ≤ A * (m * t) + (A * ε) * X + A * B := by nlinarith
  have h4 : (2 * A * ε) * X ≤ X := by nlinarith
  have h5 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem abelian_heights_le_lem_446 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.IsPrimeSpectrumIdealNormIdealLtPred4 y := by
  unfold Pair.IsPrimeSpectrumIdealNormIdealLtPred4
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

end AbelianHeightsNs238

open AbelianHeightsNs238 in
theorem abelian_heights_eq_lem_656 : AbelianHeightsNs238 := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  set d := finrank ℚ F
  set c := g + d
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  have polyCoeffSumDef_2 : c ≤ G c := hG.core_arithmetic_le_lem_262 1 c
  have matrix_linear_mem_lem_2216 : G g ≤ G c := hG.1 (by omega)
  have val_fld_2938 : G g ≤ G^[1] c := matrix_linear_mem_lem_2216
  have h_eq_hyp_6190 : 2 * G c ≤ G^[2] c := hG.tensor_liouville_le_lem_8 (i := 1) (by have := hG.witt_subspace_le_lem_236 c; simp; omega) le_rfl
  have h_le_hyp_10862 : G (2 * G c) ≤ G^[3] c := hG.abelian_heights_le_lem_2 h_eq_hyp_6190
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (abelian_heights_prop_lem_178 (hL.le val_fld_2938 (by norm_num)) hE)
  rcases hV (2 * G c) P T m 0 (P.n + 1) f 𝒞 p q (abelian_heights_prop_lem_648 (by omega) hP)
      (abelian_heights_prop_lem_116 (by omega) h𝒞) (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hpq i).1) (fun i => (hpq i).2)
      F (by omega) y hy with hE | hV1
  · exact Or.inl (abelian_heights_prop_lem_178 (hL.le h_le_hyp_10862 (by norm_num)) hE)
  right
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := hG.witt_subspace_le_lem_236 g; exact_mod_cast (show 0 < G g by omega)
  simp only [Nat.cast_zero, zero_add] at hV1
  refine abelian_heights_le_lem_486 hA (by have := abelian_heights_le_lem_446 P y; have := discr_log_abs_le_lem_36 F; positivity)
    ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ hV1 ?_ ?_
  · rw [mul_one_div, div_le_one (by positivity)]
    have : (G g : ℝ) ≤ G c := by exact_mod_cast matrix_linear_mem_lem_2216
    push_cast
    linarith
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((d : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / d) * d := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.tensor_liouville_le_lem_8 (i := 1) (by have := hG.witt_subspace_le_lem_236 g; simp; omega) le_rfl
    have matrix_linear_eq_zero_lem_508 : m ≤ G^[2] g := by have := hG.core_arithmetic_le_lem_262 2 g; omega
    have h3 : 2 * G g * m ≤ G' g := hL.le (hG.tensor_liouville_le_lem_8 h2 matrix_linear_eq_zero_lem_508) (by norm_num)
    exact_mod_cast h3
  · have h4 : 1 + G (2 * G c) ≤ G^[4] c := hG.log_le_lem_14 (hG.up (show 1 ≤ G^[3] c by
      have := hG.core_arithmetic_le_lem_262 3 c; have := hG.witt_subspace_le_lem_236 c; have := hG.core_arithmetic_le_lem_2330 (i := 1) (j := 3) (b := c) (by norm_num) le_rfl; simp at *; omega) le_rfl) h_le_hyp_10862
    have h5 : 2 * G g ≤ G^[5] c := hG.tensor_liouville_le_lem_8 (hG.up (show 2 ≤ G^[1] c by have := hG.witt_subspace_le_lem_236 c; simp; omega)
      (by norm_num)) (hG.up val_fld_2938 (by norm_num))
    have core_arithmetic_eq_lem_23628 : 2 * G g * (1 + G (2 * G c)) ≤ G' c := hL.le (hG.tensor_liouville_le_lem_8 h5 (hG.up h4 (by norm_num))) (by norm_num)
    exact_mod_cast core_arithmetic_eq_lem_23628

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848

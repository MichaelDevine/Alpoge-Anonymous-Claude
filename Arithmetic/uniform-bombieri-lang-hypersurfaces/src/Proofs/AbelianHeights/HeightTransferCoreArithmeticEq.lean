import Proofs.AbelianHeights.HeightTransferPolynomialRingsNs966
import Proofs.AbelianHeights.HeightTransferWittSubspaceMvpoly

namespace Arithmetic2.HeightTransfer

open MvPolynomial NumberField Height Module V.EffectiveForm

variable {M r N : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ}

theorem ConvexMeasureIncNs.AbelianHeightsNs520.core_arithmetic_eq_lem_238 {X : ConvexMeasureIncNs M} {m k : ℕ} {f : X.K} (h : X.AbelianHeightsNs520 B m k f) (l : ℕ) :
    X.AbelianHeightsNs520 B m (k + l) f := fun O b a c d => (h O b a c d).imp fun u hu => ⟨hu.1, by
  convert mul_mem (pow_mem (d 0) l) hu.2.1 using 1
  rw [X.one, pow_add, one_div, inv_pow]
  field_simp, hu.2.2⟩

theorem ConvexMeasureIncNs.PolynomialRingsNs966.abelian_heights_eq_lem_580 {X : ConvexMeasureIncNs M} {a b : ℕ} {v : Fin N → X.K} (h : X.PolynomialRingsNs966 B a b v) : X.IsMvpolyPolyEqPred128 B a b v := by
  obtain ⟨s, q, hs, hq, h⟩ := h
  refine fun t => ⟨s, q ^ t, hs, pow_ne_zero t hq, fun i => ?_⟩
  convert ((h i).pow t).core_arithmetic_eq_lem_238 s using 1 <;> ring

theorem abs_exists_lem_238 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) : ∃ t, 0 < t ∧ t * g + t + g + 4 ≤ G^[6] g ∧
    2 * g + 1 ≤ G^[6] g ∧ (t : ℝ) * (1 / (g + 1)) = 2 * (g + 3) := by
  have two : g + 2 ≤ G^[1] g := hG.witt_subspace_le_lem_236 g
  have four : g + 4 ≤ G^[2] g := le_trans (by omega) (hG.log_le_lem_14 two two)
  have h : 2 * (g + 1) * (g + 3) ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (le_trans (by omega) (hG.log_le_lem_14 two two)) (by omega)
  have h' := hG.log_le_lem_14 (hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 h (hG.core_arithmetic_le_lem_262 3 g)) (hG.up h (by norm_num))) (hG.up four (by norm_num))
  refine ⟨2 * (g + 1) * (g + 3), by positivity, h', hG.up (le_trans (by omega) (hG.log_le_lem_14 two two)) (by norm_num), ?_⟩
  push_cast
  field_simp

variable {G G' : ℕ → ℕ}

theorem inj_iff_lem (hL : Lift G G') (g d : ℕ) : G (G^[6] g + d) ≤ G' (g + d) := hL.le (hL.1.abelian_heights_le_lem_2 (hL.1.log_le_lem_14
  (hL.1.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hL.1.core_arithmetic_le_lem_262 6 _)))) (by norm_num)

theorem abelian_heights_eq_lem_2508 (adj : IsContExistsPred2) (hL : Lift G G') (core_arithmetic_eq_of_log_lem_2 : IsMvpolyPolyLogHeightExistsPred2 G) : IsMvpolyPolyLogHeightExistsPred4 G' := by
  intro g M r N a b B e p X hd hX hab ne abelian_heights_eq_lem_580 F _ _ y hy
  obtain ⟨t, t₀, ht, -, hε⟩ := abs_exists_lem_238 hL.1 g
  obtain ⟨q, hq, sec⟩ := adj M r N _ _ B e X _ (fun j => (hd.2.1 j).1) ne (abelian_heights_eq_lem_580 t)
  have hn : X.n ≤ g + 1 := by have := X.abs_le_lem_20; have := hd.1; omega
  refine (core_arithmetic_eq_of_log_lem_2 (G^[6] g) M r N (a * t + 1) (b * t + 1 + (X.n + 1)) B e _ X q (hd.pow t (by omega) (by omega))
    (hX.mono (by omega)) (by nlinarith) ne hq (fun i => by simpa only [map_pow] using sec i) F y hy).imp
    (abelian_heights_prop_lem_178 (inj_iff_lem hL g _)) fun h => ?_
  rw [log_height_eq_lem_60] at h
  have t₁ : (1 : ℝ) ≤ t := Nat.one_le_cast.2 t₀
  have hb : (G (G^[6] g + finrank ℚ F) : ℝ) ≤ t * G' (g + finrank ℚ F) :=
    (Nat.cast_le.2 (inj_iff_lem hL g _)).trans (le_mul_of_one_le_left (by positivity) t₁)
  have one : (1 / ((G^[6] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have hn' : (X.n : ℝ) ≤ g + 1 := by exact_mod_cast hn
  have g₀ : (0 : ℝ) ≤ g := g.cast_nonneg
  refine le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le t₁)
  rw [mul_add (t : ℝ), mul_add (t : ℝ), ← mul_assoc, ← mul_assoc, mul_add (t : ℝ), mul_add (t : ℝ), hε]
  push_cast
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (discr_log_abs_le_lem_14 y))
    (mul_le_mul_of_nonneg_right (by linarith) (logHeight_nonneg y))) hb

theorem abelian_heights_eq_lem_1356 (adj : IsContExistsPred2) (hL : Lift G G') (transfer : IsMvpolyPolyExistsPred86 G) : IsMvpolyPolyLogHeightExistsPred50 G' := by
  intro g M r N a b B e p hd hab F _ _ y hy ne abelian_heights_eq_lem_580
  obtain ⟨t, t₀, ht, matrix_linear_mem_of_mvpoly_poly_lem_134, hε⟩ := abs_exists_lem_238 hL.1 g
  have g₀ : (0 : ℝ) ≤ g := g.cast_nonneg
  refine (transfer (G^[6] g) M r N B e p (a + 1 / (g + 1)) (b + 1 / (g + 1) / 2)
    (by simpa using hd.pow 1 (g' := G^[6] g) (by omega) (by omega)) (by positivity) (by positivity) F y hy ne
    fun X pos sp rel => ?_).trans ?_
  · obtain ⟨q, hq, sec⟩ := adj M r N _ _ B e X _ (fun j => (hd.2.1 j).1) (ne.imp fun l hl h => hl (sp _ h))
      (abelian_heights_eq_lem_580 X pos sp (fun ρ h => rel ρ (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) h)) t)
    have hn : X.n ≤ g + 1 := by have := X.abs_le_lem_20; have := hd.1; omega
    have hn' : (X.n : ℝ) ≤ g + 1 := by exact_mod_cast hn
    refine ⟨t, _, _, q, t₀, by nlinarith, ?_, ?_, hq, sec⟩ <;> push_cast <;> linarith
  · have : (1 / ((G^[6] g : ℕ) + 1) : ℝ) ≤ 1 / (g + 1) / 2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : (g + 1) * 2 ≤ G^[6] g + 1))
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (logHeight_nonneg y)))
      (Nat.cast_le.2 (inj_iff_lem hL g _))

end Arithmetic2.HeightTransfer

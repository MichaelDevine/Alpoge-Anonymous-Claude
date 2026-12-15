import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.ArtinGalois.ArtinGaloisNs238ArtinGaloisExists
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs100.W
open IntermediateField GT MatrixLinearNs2160.MatrixLinearNs718.J Set Module UniformBounds UniformBounds.ArtinGaloisNs476
open UniformPoints2.ArtinGaloisNs238 (artin_galois_exists_lem_804 artin_galois_eq_lem_2576 artin_galois_exists_lem_806 low matrix_linear_mem_of_mvpoly_poly_lem_134)
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
theorem card_prod_le_lem_38 {j x c n : ℕ} (hc : UniformPoints2.W.AbelianHeightsNs314 7 j x c) (hn : n ≤ x) : UniformPoints2.W.AbelianHeightsNs314 7 (j + 8) x ((n + 1) * (2 * (c + 1) * (n + 3) * (n + 1)) ^ n + 2 * (c + 1) * (n + 3) + n) := by
  have t : UniformPoints2.W.AbelianHeightsNs314 7 (j + 1 + 1 + 1) x (2 * (c + 1) * (n + 3)) := .mul (.mul .abelian_heights_le_lem_14 (.computable_eq_lem_30 hc)) (.computable_eq_lem_30 (.coreArithmeticDef_56 hn))
  exact UniformPoints2.W.AbelianHeightsNs314.add (.add (.mul (.computable_eq_lem_30 (.coreArithmeticDef_56 hn)) (.pow (.mul t (.computable_eq_lem_30 (.coreArithmeticDef_56 hn))) (.coreArithmeticDef_56 hn))) (t.mono (by omega))) (.coreArithmeticDef_56 hn)
theorem artin_galois_exists_lem_912 {C : ℕ → ℕ → ℕ} (mvpoly_poly_coeff_le_lem_92 : ∀ n m, C n m ≤ UniformPoints2.W.E 100 (n + m)) {B : ℕ → ℕ} (artinGaloisDef_92 : ∀ s, B s ≤ UniformPoints2.W.E (100 ^ 7) s) : ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ UniformPoints2.W.E (100 ^ 8) (n + m)) ∧
    ∀ n m, 0 < f n m ∧ ∃ s, n ≤ s ∧ 2 * (C n m + 1) * (n + 3) ≤ s ∧ (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n ≤ s ∧ ∀ l > 0, l ≤ 2 * C n m ∨ l ≤ B s → l ∣ f n m := by
  refine ⟨fun n m => (C n m + C n m + B ((n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n)).factorial, fun n m => UniformPoints2.W.AbelianHeightsNs314.mono (UniformPoints2.W.AbelianHeightsNs314.computable_abs_exists_lem (UniformPoints2.W.AbelianHeightsNs314.add ((UniformPoints2.W.AbelianHeightsNs314.add (mvpoly_poly_coeff_le_lem_92 n m) (mvpoly_poly_coeff_le_lem_92 n m)).mono (by norm_num))
    (UniformPoints2.W.AbelianHeightsNs314.matrix_linear_exists_lem_20 (artinGaloisDef_92 _) (card_prod_le_lem_38 (mvpoly_poly_coeff_le_lem_92 n m) (Nat.le_add_right n m))))) (by norm_num), fun n m => ⟨Nat.factorial_pos _, (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n, Nat.le_add_left _ _, (Nat.le_add_left _ _).trans (Nat.le_add_right _ _),
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), fun l convexMeasureDef_642 h => Nat.dvd_factorial convexMeasureDef_642 (h.elim (fun a => (a.trans_eq (two_mul _)).trans (Nat.le_add_right _ _)) fun a => a.trans (Nat.le_add_left _ _))⟩⟩
theorem abs_sum_eq_lem_10 (artin_galois_prop_lem_924 : UniformPoints2.W.IsFinrankComputableExistsPred2) (matrix_linear_eq_lem_3632 : UniformPoints2.W.IsArtinGaloisIffPred76) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (artin_galois_prop_of_mvpoly_poly_lem_186 : UniformBounds.IsPolynomialRingsNeZeroPred12) : UniformPoints2.W.AnalyticZeroFree := by
  obtain ⟨C, mvpoly_poly_coeff_le_lem_92, hC⟩ := artin_galois_prop_lem_924
  obtain ⟨B, artinGaloisDef_92, hB⟩ := matrix_linear_eq_lem_3632
  obtain ⟨F, cF, hF⟩ := artin_galois_exists_lem_912 mvpoly_poly_coeff_le_lem_92 artinGaloisDef_92
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, deriv_norm_integral_le_lem, core_arithmetic_eq_lem_17954, core_arithmetic_eq_lem_10620, val_iff_lem_160⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ ConvexMeasureSitesNs k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (matrixLinearDef_1116 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (matrix_linear_eq_lem_10882 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (matrix_linear_eq_lem_10882 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨convexMeasureDef_642, lv⟩, mvpolyPolySumDef_62⟩ : ∃ l, (0 < l ∧ ConvexMeasureSitesNs k K l) ∧ ∀ l', 0 < l' ∧ ConvexMeasureSitesNs k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := artin_galois_exists_lem_804 lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : IsDerivExistsPred14 D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine matrix_linear_eq_lem_8472 matrix_linear_eq_lem_10882 lv (val_iff_lem_160 l convexMeasureDef_642 ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := artin_galois_exists_lem_806 artin_galois_prop_of_mvpoly_poly_lem_186 q convexMeasureDef_642 lv e
  obtain ⟨μ, core_arithmetic_ne_zero_lem_264, m1, log_sum_prod_exists_lem⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at core_arithmetic_eq_lem_17954 core_arithmetic_eq_lem_10620 m1 t0
  by_cases v : ∀ b > 0, finrank k (CombinatoricsGraphNs470 D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n deriv_norm_integral_le_lem x D L c n0 f top ?_ ⟨convexMeasureDef_642.trans_le lL, c0, artin_galois_eq_lem_2576 hc hx, fun b matrix_linear_eq_lem_4104 => ?_⟩ False.elim))
    · rcases card_le_of_mvpoly_poly_lem_20 x _ _ (matrix_linear_eq_lem_10882 k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (matrix_linear_le_lem_2440 _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (matrix_linear_mem_of_mvpoly_poly_lem_134 t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans core_arithmetic_eq_lem_10620, p⟩
    · rw [Fintype.card_fin]
      exact (v b matrix_linear_eq_lem_4104).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b core_arithmetic_eq_lem_17954) n)
  · push Not at v
    obtain ⟨b, matrix_linear_eq_lem_4104, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ core_arithmetic_ne_zero_lem_264 _ _ (Nat.mul_pos t0 matrix_linear_eq_lem_4104) (m1 b) v
    exact .inl (log_sum_prod_exists_lem ((mvpolyPolySumDef_62 l' ⟨p0, p2⟩).trans p1))
end UniformPoints2.ArtinGaloisNs100.W

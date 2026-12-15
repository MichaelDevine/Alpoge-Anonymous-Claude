import Proofs.ArtinGalois.FArtinGalois1410
import Proofs.MatrixLinear.ArtinGaloisNs2422CoreArithmeticLe

set_option autoImplicit false
noncomputable section
open PureShimuraBounds.F
namespace PureShimura.ArtinGaloisNs2422.M
open Matrix Complex PureShimura.PolynomialRingsNs280 Metric Filter
open MatrixLinearNs2372 (IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ConvexMeasureNs1122)

theorem abelian_heights_le_lem_14 {s b C n T : ℕ} (matrix_linear_eq_lem_4104 : 0 < b) (n0 : 0 < n) (h : (b * C * b) ^ n * T < s ^ n) :
    (b : ℝ) * (C * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ))) < s := by
  refine lt_of_pow_lt_pow_left₀ (2 * n) s.cast_nonneg ?_
  rw [← mul_assoc, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have : (b * C) ^ (2 * n) * (b * T ^ 2) ≤ ((b * C * b) ^ n * T) ^ 2 := by
    rw [mul_pow _ T, ← pow_mul', mul_pow _ b, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) b))
  exact_mod_cast this.trans_lt ((Nat.pow_lt_pow_left h two_ne_zero).trans_eq (pow_mul' _ _ _).symm)
theorem combinatorics_graph_eq_lem_5002 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_5530 : F.ArtinGaloisNs2432) (al : ArtinGaloisStruct436) (t0 : IsAbsIffPred22) (t2 : IsArtinGaloisMemPred16) : IsArtinGaloisLtPred54 := by
  rintro D M κ _ θ 𝒯 M0 LinearRecurrenceNs110 B b C δ n ⟨matrix_linear_eq_lem_4104, PP, c, pb, re, h⟩ n0 V cut r T S T1 hS hp hj
  classical
  have hV : MatrixLinearNs2372.F.Closed2 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) V := cut.submodule_mem_lem_6 subset_rfl
  replace t0 := t0 D M κ θ 𝒯 M0 LinearRecurrenceNs110 B
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, ConvexMeasureNs1122 (θ p) (θ q) → artinGaloisDef_1410 D M q ⊆ artinGaloisDef_1410 D M p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, witt_subspace_mem_lem_272 (d ▸ (al D M κ θ 𝒯 M0 LinearRecurrenceNs110 B U x (matrix_linear_exists_lem_634 c)).1.1) w b e⟩
  by_contra! hc
  have MatrixLinearNs352 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  have mvpoly_poly_eq_lem_1986 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 matrix_linear_eq_lem_4104
  choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun p (u : p ∈ S) => show ∃ q, ConvexMeasureNs1122 (θ p) (θ q) ∧ artinGaloisDef_1410 D M q = artinGaloisDef_1410 D M p ∧
      ∃ P ∈ PP, D.PolynomialRingsNs6 P c q by
    have a := polynomial_rings_subset_lem_70 hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (matrix_linear_eq_lem_3008 f)), P, d, e⟩
  choose! v core_arithmetic_eq_lem_15176 using fun x (u : x ∈ S.image q) => show ∃ v : CoreArithmeticNs1920 D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ P ∈ PP, D.PolynomialRingsNs6 P c x) ∧
      (∀ i j, |(v i j : ℝ)| ≤ b * T ^ 2) ∧ ∃ U N, D.ConvexMeasureNs1540 U x ∧ D.finrankDef_12 U x = D.sd x ∧ D.MatrixLinearNs80 U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, polynomial_rings_le_lem_1128⟩ := hS p u
    obtain ⟨P, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_ne_zero_lem_334 p u
    rw [← core_arithmetic_exists_lem_182 p u] at a2 polynomial_rings_le_lem_1128
    obtain ⟨U, c1, c2, matrix_linear_eq_lem_12938⟩ := ((t0.2 _ polynomial_rings_eq_lem_4406.1).2.2 N).1 polynomial_rings_le_lem_1128
    obtain ⟨v, d1, d2⟩ := (h P mvpoly_poly_eq_lem_1986).1 U _ N polynomial_rings_eq_lem_4406 (matrix_linear_exists_lem_634 c1) matrix_linear_eq_lem_12938
    exact ⟨v, ⟨witt_subspace_mem_lem_272 hV a1 polynomial_rings_eq_lem_4406.1 (witt_subspace_eq_lem_336 p u), (t0.2 _ polynomial_rings_eq_lem_4406.1).2.1.symm.trans a2, P, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩,
      fun i j => (d1 i j).trans (by gcongr), U, N, c1, c2, matrix_linear_eq_lem_12938.1, d2⟩
  obtain ⟨P, hP, ha⟩ := Finset.exists_lt_of_sum_lt (s := PP) (f := fun _ => C δ (2 * n) * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ)))
    (g := fun P => (((S.image q).filter (D.PolynomialRingsNs6 P c)).card : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 pb) (by positivity)).trans_lt (abelian_heights_le_lem_14 matrix_linear_eq_lem_4104 n0 hc)).trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := witt_subspace_eq_lem_336 p u
        obtain ⟨s', a', b'⟩ := matrix_linear_eq_lem_3008 (witt_subspace_eq_lem_336 p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((core_arithmetic_eq_lem_15176 x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', core_arithmetic_le_lem_5742, y, w, core_arithmetic_le_lem_1694, y2, rfl, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := (h P hP).2 δ (2 * n) V (by omega) cut _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, polynomial_rings_le_lem_1128⟩ := core_arithmetic_eq_lem_15176 x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((core_arithmetic_le_lem_6338 D U x (matrix_linear_exists_lem_634 a3)).2.2.2.2.2.2.2.2 N _ polynomial_rings_le_lem_1128 x a3.1).2 (matrix_linear_exists_lem_634 a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := core_arithmetic_eq_lem_15176 x' (Finset.mem_filter.1 core_arithmetic_le_lem_5742).1
  have matrix_linear_eq_lem_4104 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have mvpoly_poly_eq_lem_1986 := artin_galois_iff_lem_678 core_arithmetic_le_lem_6338 val_fld_3436 a3 (((core_arithmetic_le_lem_6338 D U _ (matrix_linear_exists_lem_634 a3)).2.2.2.2.2.2.2.2 N _ polynomial_rings_le_lem_1056 _ (core_arithmetic_le_lem_1694.2.1 0 matrix_linear_eq_lem_4104)).1 (h_val_hyp_172 ▸ (h_eventually_hyp_96 0 matrix_linear_eq_lem_4104).2))
  obtain ⟨W, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := t2 D M κ θ 𝒯 M0 LinearRecurrenceNs110 B V U N _ y w hV core_arithmetic_le_lem_1694 y2 IsWittSubspaceLtPred50 h_val_hyp_172 polynomial_rings_le_lem_1056 (((val_fld_5530 D U _).1 a3).1 _ mvpoly_poly_eq_lem_1986)
    (((val_fld_3436 D U _ (matrix_linear_exists_lem_634 a3)).1 _ mvpoly_poly_eq_lem_1986).2.trans (polynomial_rings_le_lem_1128.trans (a1.2.1.trans (core_arithmetic_eq_lem_15176 _ x1).1.2.1.symm))) h_eventually_hyp_96
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at core_arithmetic_eq_lem_9840 prop_fld_68
  exact hj p u ⟨W, mvpolyPolyDef_950, witt_subspace_mem_lem_272 mvpolyPolyDef_950.1 core_arithmetic_eq_lem_9840 (polynomial_rings_subset_lem_70 hV (hS p u).1) (matrix_linear_eq_lem_3008 (witt_subspace_eq_lem_336 p u)), core_arithmetic_exists_lem_182 p u ▸ prop_fld_68⟩

end PureShimura.ArtinGaloisNs2422.M

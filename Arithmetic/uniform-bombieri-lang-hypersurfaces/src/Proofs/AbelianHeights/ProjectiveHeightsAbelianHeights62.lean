import Proofs.ArtinGalois.ProjectiveHeightsMvpolyPolyLt
import Proofs.AbelianHeights.BrodyContainsSpecialLinear
import Proofs.MatrixLinear.AbelianHeightsNs264PolynomialRingsLe

namespace Arithmetic2.ProjectiveHeights

open MvPolynomial NumberField Height Module V.EffectiveForm HeightTransfer Brody AbelianHeightsNs264

variable {K G G₁ G' : ℕ → ℕ}

theorem abelian_heights_prop_lem_62 (mono : IsMvpolyPolyLtPred30) (norm_abs_exists_of_card_lem : IsMvpolyPolyEqPred) (adj : IsContExistsPred2) (lift : Lift K G) (abs_sum_le_of_matrix_det_lem : IsMvpolyPolyExistsPred124 K)
    (hL : Lift G G') (core_arithmetic_eq_of_log_lem_2 : IsMvpolyPolyLogHeightExistsPred10 G) : LevelWith G' := by
  intro g M r m B e X f hd hX m₀ hm ne sec ind F _ _ y hy
  have hG := hL.1
  have hM := hd.1
  have hn := X.abs_le_lem_20
  obtain ⟨a, ha, s, q, s₀, q₀, artin_galois_eq_lem_2630⟩ : ∃ a ≤ G g, X.PolynomialRingsNs966 B a 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.convex_measure_eq_lem_86 n₀ O hO.1) hO.2.1⟩
    have two : g + 2 ≤ K^[1] g := lift.1.witt_subspace_le_lem_236 g
    exact matrix_linear_eq_lem_2356 (Q := fun g X B => ∃ v ≤ K^[4] g, IsClosedSchemeExistsPred X B v) lift norm_abs_exists_of_card_lem abs_sum_le_of_matrix_det_lem
      (fun _ _ _ _ _ _ _ subsetLogPrice _ _ _ _ ⟨v, core_arithmetic_eq_lem_15176, h⟩ => ⟨v, core_arithmetic_eq_lem_15176.trans (lift.1.core_arithmetic_le_lem_2330 le_rfl subsetLogPrice), h⟩) g g M r B e X le_rfl
      hd hX ne n₀ ⟨_, lift.1.up (lift.1.artin_galois_le_of_nat_deg_lem (lift.1.tensor_liouville_le_lem_8 (show X.n ≤ K^[1] g by omega) (hm.trans (by omega)))
        (lift.1.up (show X.n ≤ K^[1] g by omega) (by norm_num))) (by norm_num), mono M r m B X f n₀ m₀ sec ind⟩
  obtain ⟨t, ht⟩ : ∃ t, t = X.n + 3 := ⟨_, rfl⟩
  obtain ⟨w, w₀, hw⟩ := adj M r (M + 1) (a * t) 0 B e X (fun i => X.x i ^ t) (fun j => (hd.2.1 j).1) ne
    ⟨s, q ^ t, s₀, pow_ne_zero _ q₀, fun i => by
      have := (artin_galois_eq_lem_2630 i).pow t
      rwa [mul_pow, ← pow_mul, mul_comm s t, pow_mul, mul_right_comm, zero_mul, zero_mul, ← zero_mul s] at this⟩
  have two : g + 2 ≤ G^[1] g := hG.witt_subspace_le_lem_236 g
  have four : 2 * g + 4 ≤ G^[2] g := le_trans (by omega) (hG.log_le_lem_14 two two)
  have wt : a * t ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (hG.up (i := 1) ha (by norm_num)) (by omega)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : a * t + (2 * g + 4) ≤ G^[4] g := hG.log_le_lem_14 wt (hG.up four (by norm_num))
  have hb : G (G^[4] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14
    (hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.core_arithmetic_le_lem_262 4 _)))) (by norm_num)
  have ha' : G^[4] g ≤ G' g := hL.le le_rfl (by norm_num)
  have he : G (G^[4] g) ≤ G' g := hL.le (hG.abelian_heights_le_lem_2 le_rfl) (by norm_num)
  generalize G^[4] g = u at *
  refine (core_arithmetic_eq_of_log_lem_2 u M r (M + 1) (a * t + 1) (0 + (X.n + 1)) B e (fun i => MvPolynomial.X i ^ t) X w
    ⟨by omega, fun j => ⟨(hd.2.1 j).1, witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hd.2.1 j).2⟩,
      fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 i) t)⟩ (hX.mono (by omega)) (by omega) ne w₀
    (fun i => by simpa only [map_pow, aeval_X] using hw i) F y hy).imp (abelian_heights_prop_lem_178 he) fun h => ?_
  rw [log_height_eq_lem_60] at h
  simp only [aeval_X] at h
  have hc : 0 ≤ count_2 B e y := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have one : (1 / ((u : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have r₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show a * t + 1 ≤ G' g by omega)) hc
  have r₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hb) (zero_le_one.trans (polynomial_rings_le_lem_1688 F))
  have r₃ := mul_le_mul_of_nonneg_right one (logHeight_nonneg y)
  have r₄ : (t : ℝ) = X.n + 3 := by exact_mod_cast ht
  rw [r₄, show ((0 + (X.n + 1) : ℕ) : ℝ) = X.n + 1 by simp] at h
  change _ * logHeight y ≤ _ at h
  linarith

def IsMvpolyPolyLogHeightExistsPred60 (G : ℕ → ℕ) : Prop := ∀ (g M : ℕ) (X : ConvexMeasureIncNs M), M ≤ g → X.PolynomialRingsNs10 g → (0 < X.n → SearchHeights.General X.K) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem WittSubspaceStruct202 {m₀ : ℕ → ℕ} (levels : WittSubspaceNs138 m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : LevelWith G) : IsMvpolyPolyLogHeightExistsPred60 G' := by
  intro g M X hM hX gen F _ _ y hy
  have hG := hL.1
  have hn := X.abs_le_lem_20
  have two : g + 2 ≤ G^[1] g := hG.witt_subspace_le_lem_236 g
  have core_arithmetic_eq_lem_9458 : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.AbelianHeightsNs520 (fun _ : Fin 1 => 1) m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.convex_measure_eq_lem_86 n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M X n₀ (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.abelian_heights_le_lem_2 (show X.n ≤ G^[1] g by omega)), fun i => (reg i).matrix_linear_iff_lem_10, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14
    (hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.core_arithmetic_le_lem_262 2 _)))) (by norm_num)
  refine (level (G^[2] g) M 1 m (fun _ => 1) (fun _ => 0) X f
    ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, mvpoly_poly_eq_lem_34⟩, (·.elim0)⟩ (hX.mono (by omega)) m₁ m₂ ⟨0, by simp⟩ sec
    ind F y hy).imp (abelian_heights_prop_lem_178 (hL.le (hG.abelian_heights_le_lem_2 le_rfl) (by norm_num))) fun h => ?_
  rw [show count_2 (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [count_2], mul_zero,
    zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (polynomial_rings_le_lem_1688 F)))

theorem abs_lt_lem_188 (hG : CoreArithmeticNs3170 G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (core_arithmetic_eq_lem_18102 : PolynomialRingsNs70 G G₁)
    (field : IsMvpolyPolyLogHeightExistsPred60 G) : IsMvpolyPolyExistsPred206 G' := by
  intro g M hM F _ _ y hy
  obtain ⟨s, X, a, b, hX, sp, free⟩ := core_arithmetic_eq_lem_18102 (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : s ≤ G₁^[2] g := (hG.core_arithmetic_le_lem_262 9 s).trans (b.trans (h₁.abelian_heights_le_lem_2 (h₁.witt_subspace_le_lem_236 g)))
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → SearchHeights.General X.K
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.abelian_heights_le_lem_2 (h₁.log_le_lem_14 (top.trans
      (h₁.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.core_arithmetic_le_lem_262 2 _))))) (by norm_num)
    exact .inl (((field s M X (by omega) hX gen F y sp).resolve_left fun h => free (abelian_heights_prop_lem_178 one h)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (polynomial_rings_le_lem_1688 F))))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.1 X.artinGaloisDef_576 s _ X.x X.T ρ rfl hX (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hρ) h
  exact free ⟨H, H₀, witt_subspace_prop_of_mvpoly_poly_lem_190 one H₁, H₂ F y sp zero⟩

end Arithmetic2.ProjectiveHeights

import Proofs.PolynomialRings.SchemeSettingLevelPolynomialRingsEq
import Proofs.ArtinGalois.ComplexAnalyticNs108ArtinGaloisNs950
import Proofs.CoreArithmetic.MatrixLinearNs1754MvpolyPolyStruct350

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.SchemeSetting
open Arithmetic2.AbelianHeights Matrix Complex

variable {g M : ℕ}

theorem abelian_heights_iff_lem_72 (hM : 0 < M) (a : ℤ) (c : ℕ) :
    (2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ M ∣ 4 * c ∧ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2 := by
  have hz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ∀ t : ℕ, 4 * c = M * t → ((2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2) := by
    intro t ht
    have h1 : 4 * (c : ℤ) - M * a = M * (t - a) := by
      have : (4 * c : ℤ) = M * t := by exact_mod_cast ht
      rw [this]; ring
    rw [h1, ht, Nat.mul_div_cancel_left _ hM, mul_comm (2 : ℤ), mul_dvd_mul_iff_left hz]
    omega
  constructor
  · intro h
    have hd : M ∣ 4 * c := by
      obtain ⟨r, hr⟩ := h
      exact Int.natCast_dvd_natCast.1 ⟨a + 2 * r, by push_cast; linear_combination hr⟩
    obtain ⟨t, ht⟩ := hd
    exact ⟨⟨t, ht⟩, (key t ht).1 h⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    exact (key t ht).2 h

theorem abelian_heights_iff_lem_14 (hM : 0 < M) (T : Finset (MatrixLinearNs1568 g M)) : IsAbsLtPred14 T ↔ ComplexAnalyticNs108.IsCardExistsPred94 T := by
  classical
  constructor
  · intro h
    refine ⟨card_eq_lem_270 h, fun a => ?_⟩
    obtain ⟨c, hc, e⟩ := h.2.2.2 (show (fun i => (a i % 2).toNat) ∈ {e : artinGaloisDef_1040 g → ℕ | ∀ i, e i < 2} from
      fun i => by show (a i % 2).toNat < 2; omega)
    refine ⟨c, hc, fun i => (abelian_heights_iff_lem_72 hM _ _).2 ⟨h.1 c hc i, ?_⟩⟩
    have : 4 * (c i : ℕ) / M % 2 = (a i % 2).toNat := congrFun e i
    rw [this]; omega
  · rintro ⟨hc, h⟩
    choose s hs polynomial_rings_eq_lem_148 using fun e : artinGaloisDef_1040 g → Fin 2 => h fun i => ((e i : ℕ) : ℤ)
    have h1 : ∀ e i, M ∣ 4 * (s e i : ℕ) := fun e i => ((abelian_heights_iff_lem_72 hM _ _).1 (polynomial_rings_eq_lem_148 e i)).1
    have h2 : ∀ e i, 4 * (s e i : ℕ) / M % 2 = e i := fun e i => by
      have : ((4 * (s e i : ℕ) / M % 2 : ℕ) : ℤ) = ((e i : ℕ) : ℤ) % 2 := ((abelian_heights_iff_lem_72 hM _ _).1 (polynomial_rings_eq_lem_148 e i)).2
      have := (e i).2
      omega
    have hinj : Function.Injective s := fun e e' he => funext fun i => Fin.ext (by rw [← h2, ← h2, he])
    have h_step_hyp_6472 : Finset.univ.image s = T := by
      refine Finset.eq_of_subset_of_card_le (fun c hc' => ?_) ?_
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc'
        exact hs e
      · rw [Finset.card_image_of_injective _ hinj, hc]
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum]
        rw [pow_add, ← mul_pow]; rfl
    have hsurj : ∀ c ∈ T, ∃ e, s e = c := fun c hc' => by
      rw [← h_step_hyp_6472] at hc'
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 hc'
      exact ⟨e, he⟩
    refine ⟨fun c hc' => ?_, fun c _ i => Nat.mod_lt _ two_pos, fun c hc' d hd hcd => ?_, fun e he => ?_⟩
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      exact h1 e
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      obtain ⟨e', rfl⟩ := hsurj d hd
      rw [show e = e' from funext fun i => Fin.ext (by rw [← h2, ← h2]; exact congrFun hcd i)]
    · exact ⟨s fun i => ⟨e i, he i⟩, hs _, funext fun i => h2 _ i⟩

theorem abelian_heights_eq_lem_1218 (hA : CombinatoricsGraphNs6) : ComplexAnalyticNs108.IsArtinGaloisIffPred76 := fun g =>
  let ⟨M₀, h0, h⟩ := polynomial_rings_eq_lem_1868 hA g
  ⟨M₀, h0, fun M hM d => ⟨_, h M hM d, fun T => core_arithmetic_iff_lem_96.trans (abelian_heights_iff_lem_14 hM T)⟩⟩

theorem abelian_heights_eq_lem_888 [NeZero M] {τ : ArtinGaloisNs1088 g} (hτ : τ.IsSymm) (i : MatrixLinearNs1568 g M) :
    ∃ n : ℕ, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i = ex (1 / (8 * M ^ 2)) ^ n * CoreArithmeticNs2522.matrixMatrixDef_44 M τ (complex_analytic_eq_lem_4 i) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  refine ⟨4 * (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) + ∑ j, ((complex_analytic_eq_lem_4 i).1 j : ℕ) * ((complex_analytic_eq_lem_4 i).2 j : ℕ)), ?_⟩
  rw [core_arithmetic_eq_lem_6676, matrixDef_668, WittSubspaceNs1154.witt_subspace_eq_of_matrix_lem_36 hτ, CoreArithmeticNs2522.matrixMatrixDef_44, CoreArithmeticNs1168.K.CoreArithmeticNs1748, WittSubspaceNs1154.witt_subspace_eq_of_matrix_lem_62,
    WittSubspaceNs1154.witt_subspace_eq_lem_1734, zero_add, zero_add, ← mul_assoc, ← mul_assoc, artinGaloisDef_26, ex, ex, CoreArithmeticNs1168.K.ex, CoreArithmeticNs1168.K.ex,
    ← exp_nat_mul, ← exp_add, ← exp_add, dotProduct_add]
  have e : WittSubspaceNs1154.wittSubspaceDef_1048 M (complex_analytic_eq_lem_4 i) ⬝ᵥ WittSubspaceNs1154.matrixDef_66 M (complex_analytic_eq_lem_4 i) =
      ((∑ j, ((complex_analytic_eq_lem_4 i).1 j : ℕ) * ((complex_analytic_eq_lem_4 i).2 j : ℕ) : ℕ) : ℂ) / M ^ 2 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [WittSubspaceNs1154.wittSubspaceDef_1048, WittSubspaceNs1154.matrixDef_66]; field_simp
  rw [e]
  generalize (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) : ℕ) = S
  generalize (∑ j, ((complex_analytic_eq_lem_4 i).1 j : ℕ) * ((complex_analytic_eq_lem_4 i).2 j : ℕ) : ℕ) = R
  congr 2
  push_cast; field_simp; ring

theorem abelian_heights_eq_lem_438 : ComplexAnalyticNs108.IsLogHeightDiscrFinrankExistsPred30 := by
  intro g
  obtain ⟨M₀, B, h0, -, h⟩ := MatrixLinearNs1754.core_arithmetic_eq_lem_12268 g
  refine ⟨M₀, Nat.pos_of_ne_zero h0, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨A, hA⟩ := h M hM.ne' hd
  refine ⟨A, B, fun τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  choose n hn using fun i => abelian_heights_eq_lem_888 (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← polynomial_rings_eq_lem_1718]
    refine Eq.trans ?_ (artin_galois_ne_zero_lem_124 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (complex_analytic_eq_lem_4.symm c) / ζ ^ n (complex_analytic_eq_lem_4.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, CoreArithmeticNs1168.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := complex_analytic_eq_lem_4.surjective c
      have h1 : algebraMap k ℂ (y i) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := torus_fourier_ne_zero_lem_4 (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : CoreArithmeticNs3768 g M => y (complex_analytic_eq_lem_4.symm c) / ζ ^ n (complex_analytic_eq_lem_4.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (complex_analytic_eq_lem_4 (g := g) (M := M)).symm y]
    refine CoreArithmeticNs2522.log_height_eq_lem_36 fun v c => ?_
    have core_arithmetic_eq_lem_15176 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, core_arithmetic_eq_lem_15176, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

end MatrixLinearNs2372.SchemeSetting

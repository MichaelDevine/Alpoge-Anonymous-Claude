import Proofs.AbelianHeights.NMatrixAbsExists
import Proofs.AbelianHeights.SchemeSettingAbelianHeightsIff

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.N
open MatrixLinearNs2372.SchemeSetting Arithmetic2.AbelianHeights Matrix Complex

section
open CoreArithmeticNs2522 NumberField Module

def abelianHeightsDef_408 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  coreArithmeticDef_1530 g * (degree_2 G (computableDef_38 g (coreArithmeticDef_1530 g)) g (coreArithmeticDef_1530 g)).factorial
def IsAbsExistsPred4 (G : ℕ → ℕ) (g : ℕ) : ℕ := WittSubspaceNs1178.bound G (size (computableDef_38 g (coreArithmeticDef_1530 g)) g (coreArithmeticDef_1530 g))
def sumDef_424 (G : ℕ → ℕ) (g : ℕ) : ℕ := ∑ n ∈ Finset.range (IsAbsExistsPred4 G g), G n + 1
def IsSumLtPred16 (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  IsAbsExistsPred4 G g * (CombinatoricsGraphNs334.abelianHeightsDef_44 (coreArithmeticDef_714 g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (IsAbsExistsPred4 G g), G n

theorem abelian_heights_ne_zero_lem_330 (G : ℕ → ℕ) (g : ℕ) : 0 < abelianHeightsDef_408 G g := by unfold abelianHeightsDef_408 coreArithmeticDef_1530; positivity

theorem abelian_heights_eq_lem_534 {G : ℕ → ℕ} (h : WittSubspaceNs424.PolynomialRingsNs780 G fun n d => G n * d ^ (G n + 1)) (g M : ℕ) (M0 : M ≠ 0)
    (hM : abelianHeightsDef_408 G g ∣ M) : CoreArithmeticNs1016 g M fun d => IsSumLtPred16 G g M * d ^ sumDef_424 G g := by
  have MatrixLinearNs996 : coreArithmeticDef_1530 g ≠ 0 := by unfold coreArithmeticDef_1530; positivity
  have ArtinGaloisNs2224 : 4 ∣ coreArithmeticDef_1530 g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have k := sum_mem_lem_756 h witt_subspace_ne_zero_lem_184 abelian_heights_eq_lem_2260 witt_subspace_exists_lem_28
    (witt_subspace_prop_lem_376 witt_subspace_ne_zero_lem_184 abelian_heights_eq_lem_2260 witt_subspace_exists_lem_28) (even_iff_two_dvd.2 (dvd_trans (by norm_num) ArtinGaloisNs2224))
    ((matrix_abs_prop_lem g).core_arithmetic_prop_lem_2978 core_arithmetic_eq_lem_21238 abs_eq_lem_796 MatrixLinearNs996) M0 hM
    ((matrix_abs_prop_lem g).combinatorics_graph_prop_lem_1610 core_arithmetic_eq_lem_21238 abs_eq_lem_796 core_arithmetic_eq_lem_9618 core_arithmetic_le_lem_2936 combinatorics_graph_eq_lem_328 (by positivity) M0 ArtinGaloisNs2224
      ((dvd_mul_right _ _).trans hM))
  refine fun L _ _ z => (k L z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))
  beta_reduce
  rw [IsSumLtPred16, sumDef_424, ← IsAbsExistsPred4, add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

end

theorem abelian_heights_prop_lem_266 {core_arithmetic_eq_of_matrix_lem_476 B' : ℕ → ℕ} {A' : ℕ → ℕ → ℕ} (h0 : ∀ g, 0 < core_arithmetic_eq_of_matrix_lem_476 g)
    (h : ∀ g M, M ≠ 0 → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → CoreArithmeticNs2522.CoreArithmeticNs1016 g M fun d => A' g M * d ^ B' g) : IsLogHeightDiscrFinrankNeZeroPred core_arithmetic_eq_of_matrix_lem_476 A' B' := by
  refine fun g => ⟨h0 g, fun M hM hd τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := h g M hM.ne' hd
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

theorem abelian_heights_eq_lem_2090 : IsLogHeightDiscrFinrankNeZeroPred (abelianHeightsDef_408 MatrixLinearNs1754.size) (IsSumLtPred16 MatrixLinearNs1754.size) (sumDef_424 MatrixLinearNs1754.size) :=
  abelian_heights_prop_lem_266 (abelian_heights_ne_zero_lem_330 _) (abelian_heights_eq_lem_534 MatrixLinearNs1754.core_arithmetic_eq_lem_6056)

end MatrixLinearNs2372.N

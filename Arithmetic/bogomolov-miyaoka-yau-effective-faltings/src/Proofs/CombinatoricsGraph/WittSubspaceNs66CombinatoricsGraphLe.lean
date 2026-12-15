import Proofs.WittSubspace.WittSubspaceNs66RationalMvpolyPoly66
import Proofs.WittSubspace.PolynomialRingsNs52WittSubspaceAbs
import Proofs.MatrixLinear.WittSubspaceLawsNs8LawsMatrixLinear706
import Proofs.WittSubspace.WittSubspaceNs60WittSubspaceLePart2
import Proofs.WittSubspace.WittSubspaceNs60LawsPolynomialRingsLe

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open NumberField Module Arithmetic2.V.WittSubspaceNs60 Arithmetic2.V.WittSubspaceNs60.WittSubspaceLawsNs8 Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

private theorem combinatorics_graph_le_of_finrank_lem_6 (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      logHeightFinrankDef_2 y ≤ artinGaloisDef m + (2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d) * discrLogAbsDef_6 F := by
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := finrank_lt_lem_84
  obtain ⟨θ, f, Δ, co, hT⟩ := witt_subspace_le_lem_752 F d hd
  have hD : 1 ≤ discrLogAbsDef_6 F := discr_abs_le_lem_18 witt_subspace_eq_of_mvpoly_poly_lem_350
  have hK : logHeightFinrankDef_2 θ ≤ (primitiveElementConstant d : ℝ) * discrLogAbsDef_6 F := hT.hθ
  have hΔ : artinGaloisDef Δ ≤ (primitiveElementConstant d : ℝ) * discrLogAbsDef_6 F := hT.prop_fld_2086
  have h_ne_zero_hyp_1882 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have h_le_hyp_10234 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := finrank_le_lem_92 witt_subspace_eq_of_mvpoly_poly_lem_350 y h_le_hyp_10234
  rw [hd, combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350] at h1
  have h_abs_hyp_36 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logHeightFinrankDef_2 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ artinGaloisDef Δ + artinGaloisDef m + d * logHeightFinrankDef_2 θ := by
    intro a _
    have r1 := witt_subspace_le_lem_138 witt_subspace_eq_of_mvpoly_poly_lem_350 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : artinGaloisDef (co x a % (Δ * m)) ≤ artinGaloisDef (Δ * m) := by
      apply log_abs_le_lem_16
      have hn := Int.emod_nonneg (co x a) h_ne_zero_hyp_1882
      have hl := Int.emod_lt (co x a) h_ne_zero_hyp_1882
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have matrix_linear_le_lem_238 := log_abs_le_lem_66 Δ m
    have matrix_linear_le_lem_1950 := abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 θ a
    have val_fld_864 : (a : ℝ) * logHeightFinrankDef_2 θ ≤ d * logHeightFinrankDef_2 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 θ)
    linarith
  have hB : 0 ≤ artinGaloisDef Δ + artinGaloisDef m + d * logHeightFinrankDef_2 θ := by
    have := log_le_lem_1324 Δ; have := log_le_lem_1324 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 θ)
    linarith
  have h2 := card_sum_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 Finset.univ _ hB h_abs_hyp_36
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have core_arithmetic_eq_lem_3242 : ((d : ℝ) - 1) * artinGaloisDef Δ ≤ d * artinGaloisDef Δ := by nlinarith [log_le_lem_1324 Δ]
  have h_det_mem_hyp : (d : ℝ) * artinGaloisDef Δ ≤ d * ((primitiveElementConstant d : ℝ) * discrLogAbsDef_6 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_le_hyp_10174 : (d : ℝ) * logHeightFinrankDef_2 θ ≤ d * ((primitiveElementConstant d : ℝ) * discrLogAbsDef_6 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_le_hyp_12744 : (d : ℝ) ≤ d * discrLogAbsDef_6 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem combinatorics_graph_le_lem_428 (d : ℕ) :
    2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 := by
  simp only [primitiveElementConstant]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem combinatorics_graph_le_of_finrank_lem (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ logHeightFinrankDef_2 y ≤ artinGaloisDef m + 81 * ((d : ℝ) + 1) ^ 4 * discrLogAbsDef_6 F := by
  obtain ⟨y, hy, hle⟩ := combinatorics_graph_le_of_finrank_lem_6 d F hd x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ discrLogAbsDef_6 F := zero_le_one.trans (discr_abs_le_lem_18 finrank_lt_lem_84)
  gcongr
  exact combinatorics_graph_le_lem_428 d

private theorem core_arithmetic_le_of_card_lem_2 (g : ℕ) : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ (g + 2) ^ 62 := by
  have h1 : 1000 * 81 ^ 5 ≤ 2 ^ 42 := by norm_num
  have h2 : 2 ^ 42 ≤ (g + 2) ^ 42 := Nat.pow_le_pow_left (by omega) 42
  have h3 : (g + 1) ^ 20 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_left (by omega) 20
  calc 1000 * (81 * (g + 1) ^ 4) ^ 5 = (1000 * 81 ^ 5) * (g + 1) ^ 20 := by ring
    _ ≤ (g + 2) ^ 42 * (g + 2) ^ 20 := Nat.mul_le_mul (h1.trans h2) h3
    _ = (g + 2) ^ 62 := by ring

private theorem core_arithmetic_le_lem_5020 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (b : ℕ) :
    (b + 2) ^ 62 ≤ G' b := by
  obtain ⟨⟨-, h_le_hyp_5482⟩, core_arithmetic_le_of_exp_norm_lem⟩ := h
  have coreArithmeticDef_2274 : id ≤ G := fun x =>
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G x := h_le_hyp_5482 x
  have matrix_linear_eq_lem_5150 : 62 ≤ (a + 10) ^ 2 :=
    (by norm_num : 62 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc (b + 2) ^ 62 ≤ (a + b + 2) ^ 62 := Nat.pow_le_pow_left (by omega) 62
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) matrix_linear_eq_lem_5150
    _ ≤ G b := h_le_hyp_5482 b
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := core_arithmetic_le_of_exp_norm_lem b

theorem CombinatoricsGraphNs718.combinatorics_graph_le_lem_216 : MatrixLinearNs1300 InfPlaceFinPlaceStruct8 := by
  intro a G G' core_arithmetic_exists_lem_630 ζ φ _ _ d A g C hg h_mem_hyp_1704
  have hN : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ G' g :=
    (core_arithmetic_le_of_card_lem_2 g).trans (core_arithmetic_le_lem_5020 core_arithmetic_exists_lem_630 g)
  refine ⟨1000 * (81 * (g + 1) ^ 4) ^ 5, hN, ?_⟩
  have h_eq_hyp_9244 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_le_hyp_6738 : (g : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := by
    nlinarith [pow_nonneg h_eq_hyp_9244 2, pow_nonneg h_eq_hyp_9244 3, pow_nonneg h_eq_hyp_9244 4]
  have hle : ∀ x : ℕ, x ≤ g → (x : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := fun x hx =>
    (Nat.cast_le.mpr hx).trans h_le_hyp_6738
  refine witt_subspace_prop_of_finrank_abs_lem finrank_lt_lem_84 (finrank_lt_lem_48 finrank_lt_lem_84 witt_subspace_eq_lem_3122)
    (witt_subspace_eq_lem_226 finrank_lt_lem_84) d A _ C (81 * ((d : ℝ) + 1) ^ 4) (81 * ((g : ℝ) + 1) ^ 4)
    (combinatorics_graph_le_of_finrank_lem d) ?_ (hle d (by omega)) (hle _ (by omega)) (hle _ (by omega))
    (hle A (by omega)) (h_mem_hyp_1704.trans h_le_hyp_6738) ?_ ?_
  · have : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · have matrix_linear_eq_lem_5466 : (d : ℝ) ≤ g := by exact_mod_cast (by omega : d ≤ g)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · push_cast
    exact le_refl _

end Arithmetic2.V.WittSubspaceNs66

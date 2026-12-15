import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.CombinatoricsGraph.WittSubspaceNs60PolyExistsFinrank

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 NumberField Module
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

private theorem core_arithmetic_le_lem_1586 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))

private theorem combinatorics_graph_le_lem_2424 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (core_arithmetic_le_lem_1586 hG _)

private theorem combinatorics_graph_le_lem_1894 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact combinatorics_graph_le_lem_2424 hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))

private theorem combinatorics_graph_le_of_finrank_lem_6 (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      logHeightFinrankDef_2 y ≤ Arithmetic2.artinGaloisDef m + (2 * (d : ℝ) * (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) + d) * discrLogAbsDef_6
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := WittSubspaceNs612.WittSubspaceNs60.poly_exists_of_finrank_lem_2 F d hd
  have hD : 1 ≤ discrLogAbsDef_6 F := WittSubspaceNs612.WittSubspaceNs60.discr_abs_le_lem_18
  have hK : logHeightFinrankDef_2 θ ≤ (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) * discrLogAbsDef_6 F := hT.witt_subspace_le_of_inf_place_exp_lem_6
  have hΔ : Arithmetic2.artinGaloisDef Δ ≤ (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) * discrLogAbsDef_6 F := hT.prop_fld_2354
  have h_ne_zero_hyp_1882 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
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
    rw [e1, ← hT.supp_sum_mem_lem_2 x, e2, hy]
    ring
  have h_le_hyp_10234 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := WittSubspaceComplexNs.finrank_le_lem_80 y _ h_le_hyp_10234
  rw [hd, WittSubspaceComplexNs.combinatorics_graph_eq_lem_2140] at h1
  have h_abs_hyp_36 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logHeightFinrankDef_2 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ Arithmetic2.artinGaloisDef Δ + Arithmetic2.artinGaloisDef m + d * logHeightFinrankDef_2 θ := by
    intro a _
    have r1 := WittSubspaceNs612.WittSubspaceNs60.witt_subspace_le_lem_138 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : Arithmetic2.artinGaloisDef (co x a % (Δ * m)) ≤ Arithmetic2.artinGaloisDef (Δ * m) := by
      apply WittSubspaceNs612.WittSubspaceNs60.log_abs_le_lem_16
      have hn := Int.emod_nonneg (co x a) h_ne_zero_hyp_1882
      have hl := Int.emod_lt (co x a) h_ne_zero_hyp_1882
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have matrix_linear_le_lem_238 := WittSubspaceNs612.WittSubspaceNs60.log_abs_le_lem_66 Δ m
    have matrix_linear_le_lem_1950 := WittSubspaceComplexNs.abs_le_lem_486 θ a
    have val_fld_864 : (a : ℝ) * logHeightFinrankDef_2 θ ≤ d * logHeightFinrankDef_2 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (WittSubspaceNs612.WittSubspaceNs60.log_height_ne_zero_lem_4 θ)
    linarith
  have hB : 0 ≤ Arithmetic2.artinGaloisDef Δ + Arithmetic2.artinGaloisDef m + d * logHeightFinrankDef_2 θ := by
    have := WittSubspaceNs612.WittSubspaceNs60.log_le_lem_1324 Δ; have := WittSubspaceNs612.WittSubspaceNs60.log_le_lem_1324 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (WittSubspaceNs612.WittSubspaceNs60.log_height_ne_zero_lem_4 θ)
    linarith
  have h2 := WittSubspaceNs612.WittSubspaceNs60.card_sum_le_lem_26 Finset.univ _ hB h_abs_hyp_36
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have core_arithmetic_eq_lem_3242 : ((d : ℝ) - 1) * Arithmetic2.artinGaloisDef Δ ≤ d * Arithmetic2.artinGaloisDef Δ := by nlinarith [WittSubspaceNs612.WittSubspaceNs60.log_le_lem_1324 Δ]
  have h_det_mem_hyp : (d : ℝ) * Arithmetic2.artinGaloisDef Δ ≤ d * ((MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) * discrLogAbsDef_6 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_le_hyp_10174 : (d : ℝ) * logHeightFinrankDef_2 θ ≤ d * ((MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) * discrLogAbsDef_6 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_le_hyp_12744 : (d : ℝ) ≤ d * discrLogAbsDef_6 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem combinatorics_graph_le_lem_428 (d : ℕ) :
    2 * (d : ℝ) * (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 :=
        by
  simp only [MatrixLinearNs2016.wittSubspaceDef_212]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

theorem CombinatoricsGraphNs718.MatrixLinearAppendNs : MatrixLinearNs1300 WittSubspaceNs86.FinrankStruct148 := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := combinatorics_graph_le_of_finrank_lem_6 _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ discrLogAbsDef_6 F := zero_le_one.trans (WittSubspaceNs612.WittSubspaceNs60.discr_abs_le_lem_18 (F := F))
  have h1 := combinatorics_graph_le_lem_428 (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast combinatorics_graph_le_lem_1894 h (finrank ℚ F)
  gcongr
  exact h1.trans h2

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138

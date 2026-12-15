module
public import Proofs.CoreArithmetic.WittSubspaceNs268Iff210
public import Proofs.PolynomialRings.WittSubspaceNs268WittSubspaceMvpoly
public import Proofs.WittSubspace.WittSubspaceNs268WittSubspaceEq
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AbcStatement NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.MatrixLinearNs1664
open Arithmetic2.CompleteVarieties.WittSubspaceNs268

namespace WittSubspaceNs268

theorem polynomial_rings_mem_lem_162 {K F : Type} [Field K] [Field F] [CharZero K] [CharZero F] (z : CoreArithmeticNs62 K F) (c : ℚ)
    (hc : (c : K) ∈ z.A) : z.val (c : K) = (c : F) := by
  have hden : ((c.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have hnum : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have key : z.val (c : K) * (c.den : F) = (c.num : F) := by
    have h1 : (c : K) * (c.den : K) = (c.num : K) := by
      rw [← Rat.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_mul, Rat.mul_den_eq_num]
    have h2 : z.val ((c.den : ℕ) : K) = (c.den : F) := by
      rw [Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z hden]
      exact map_natCast z.φ c.den
    have h3 : z.val ((c.num : ℤ) : K) = (c.num : F) := by
      rw [Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z hnum]
      exact map_intCast z.φ c.num
    rw [← h2, ← Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_mem_lem_24 z hc hden, h1, h3]
  have hd : (c.den : F) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  rw [eq_div_of_mul_eq hd key]
  exact_mod_cast (Rat.num_div_den c)

theorem core_arithmetic_le_lem_1970 {F : Type} [Field F] (v : AbsoluteValue F ℝ) {M M' : ℝ} (h : M ≤ M') :
    matrixLinearDef_886 v M ≤ matrixLinearDef_886 v M' := by
  unfold matrixLinearDef_886
  split_ifs <;> first | exact le_rfl | exact h

end WittSubspaceNs268

theorem core_arithmetic_eq_lem_19086 : WittSubspaceNs268 := by
  intro _ G G' h_step_hyp_58680 h_eq_hyp_746 h_mem_hyp_3372 E g α β _ _ a b ha hb hO F _ _ z w hz hw
  have hG := h_step_hyp_58680.1
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    (Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.combinatorics_graph_le_lem_1586 hG hi g).trans (h_step_hyp_58680.2 g)
  set c : ℚ := tensorLiouvilleDef_6 g w with h_step_hyp_13634
  have hc0 : c ≠ 0 := by
    rcases matrix_linear_eq_lem_3682 g w with h | h <;> rw [h_step_hyp_13634, h] <;> positivity
  obtain ⟨sumDef_588, h_eq_hyp_5684⟩ := polynomial_rings_eq_lem_1662 hG h_eq_hyp_746.1 E g a ha c (matrix_linear_eq_lem_3682 g w)
  have hg₁ : g ≤ G^[4] g := Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.combinatorics_graph_le_lem_1586 hG (Nat.zero_le 4) g
  have hb₁ : E.ConvexMeasureNs1988 (G^[4] g) b := artin_galois_prop_lem_1888 E hg₁ hb
  have h5 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have hz₁ : IsWittSubspaceMemPred14 (G (G^[4] g)) E.y z := polynomial_rings_prop_lem_1960 (h5 ▸ hle 5 (by norm_num)) hz
  have h_le_hyp_14668 : (c : E.K) ∈ z.A := hz _ (artin_galois_prop_lem_3028 (hle 4 (by norm_num)) h_eq_hyp_5684)
  have h_mem_hyp_1682 : ∀ i, a i ∈ z.A := fun i => hz _ (artin_galois_prop_lem_3028 ((hle 0 (by norm_num)).trans' le_rfl) (ha.2.2 i))
  have h_step_hyp_47216 : ∀ i, absDef_466 w (z.val (a i * c)) ≤ 1 := by
    intro i
    rw [Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_mem_lem_24 z (h_mem_hyp_1682 i) h_le_hyp_14668, polynomial_rings_mem_lem_162 z c h_le_hyp_14668]
    exact witt_subspace_le_lem_592 w g _ (hw i)
  obtain ⟨N, hN, val_fld_4070, k, hk⟩ := h_mem_hyp_3372 E (G^[4] g) α β (fun i => a i * c) b sumDef_588 hb₁
    (fun O h_step_hyp_388 ha' => val_exists_lem_198 a b c hc0 hO O h_step_hyp_388 ha') F z (absDef_466 w) hz₁
    h_step_hyp_47216
  have hM : G (G^[4] g) ≤ G' g := h5 ▸ hle 5 (by norm_num)
  refine ⟨k, witt_subspace_le_lem_1012 w val_fld_4070 (hN.trans hM) _ (hk.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_1970 _ (by exact_mod_cast hM)) (AbsoluteValue.nonneg _ _)

end Arithmetic2.CompleteVarieties

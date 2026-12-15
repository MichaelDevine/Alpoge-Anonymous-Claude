import Proofs.CoreArithmetic.WittSubspaceNs1058
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354

open MvPolynomial

namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem witt_subspace_eq_of_mvpoly_poly_lem_308 {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m : ℕ) (z : ι → ℤ)
    (f : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) (wittDef_82 p K z) (IsPolynomialRingsExistsPred102 p _ K f) = aeval (fun l => (z l : K) ^ p ^ m) f := by
  have h : (ev K (fun _ : ι => m + 1) (wittDef_82 p K z)).comp (IsPolynomialRingsExistsPred102 p _ K) = aeval
      (fun l => (z l : K) ^ p ^ m) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow, Nat.add_sub_cancel]
    congr 1
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, Nat.zero_lt_succ, ↓reduceDIte]
    exact (ideal_eq_lem_354 (wittDef_82 p K z) _).trans (witt_coeff_eq_lem_84 z l)
  exact DFunLike.congr_fun h f

private theorem witt_subspace_prop_of_log_coprime_lem (hS : IsMatrixLinearLePred142) (hT : IsLogCoprimeExistsPred) (h_step_hyp_47430 : IsPrimeLePred90)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
        (hG : HeightGap j r m D N)
    (hk : submodulePrimeDef r N κ ≤ k) (hB : 2 ≤ B) (hC : ArtinGaloisNs2698 r m D N κ)
    (h_step_hyp_10860 : PolynomialRingsNs32 (MatrixLinearStruct354 r) (Fin 3) (Place r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (matrix_linear_eq_lem_10524 : a.Coprime b) (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (h_integral_hyp_2 : Real.log (AbcStatement.naturalRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c) : False := by
  have hL : 2 ≤ Real.log c := le_trans (by exact_mod_cast hB) hBc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h_eq_hyp_1426 : 4 ≤ c := by
    have h1 : Real.exp 2 ≤ c := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3 : (3 : ℝ) < c := by linarith
    have h4 : 3 < c := by exact_mod_cast h3
    omega
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ := hT j r m D N κ k a b c hj hr hDN hG hk ha hab
      matrix_linear_eq_lem_10524 hc h_eq_hyp_1426 h_integral_hyp_2
  have schemes_curves_mem_lem_272 : r ^ 2 + 1 ≤ k := by
    have h1 : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith [Nat.zero_le r]
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold submodulePrimeDef at hk
    linarith
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (Nat.le_add_left 1 _) schemes_curves_mem_lem_272
  have h_step_hyp_18126 := hS r k B (4 * Real.log c) schemes_curves_mem_lem_272 (by linarith)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hbc : (b : ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  have prop_fld_1538 : ((b : ℤ) * c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have h_step_hyp_53524 : Arithmetic2.artinGaloisDef ((b : ℤ) * c) ≤ k * (4 * Real.log c) := by
    have e : max 1 |(((b : ℤ) * c : ℤ) : ℝ)| = (b : ℝ) * c := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb : Real.log b ≤ Real.log c := Real.log_le_log (by linarith) hbc
    unfold Arithmetic2.artinGaloisDef
    rw [e, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  obtain ⟨p, hp, h_not_hyp_164, hkp, hF⟩ := h_step_hyp_10860 (4 * Real.log c) z (mvpolyPolyAbsDef_2 r) (norm_iff_lem r)
      (combinatoricsGraphDef_18 r m D κ) τ
    (absDef_528 D N κ τ) ((b : ℤ) * c) (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
    (fun i => ⟨h_step_hyp_18126.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hst s hs
      exact ⟨fun f => ⟨h_step_hyp_18126.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
    prop_fld_1538 h_step_hyp_53524
  have hK := h_step_hyp_47430 p r m D N κ k τ hC hm hDN hk hkp (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have h0 := hF _ hK
  rw [witt_subspace_eq_of_mvpoly_poly_lem_308] at h0
  simp only [map_pow, map_mul, map_add, aeval_X, hza, hzb] at h0
  have hpb : ¬ (p : ℤ) ∣ b := fun h => h_not_hyp_164 (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => h_not_hyp_164 (dvd_mul_of_dvd_right h _)
  have h_step_hyp_50392 : ((b : ℤ) : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ≠ 0 := mt
      (CharP.intCast_eq_zero_iff (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p _).1 hpb
  have h_le_hyp_15204 : ((a : ℤ) : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ^ p ^ m +
      ((b : ℤ) : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ^ p ^ m ≠ 0 := by
    have e : (a : ℤ) + b = c := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, e]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h_step_hyp_50392) h_le_hyp_15204) h0

theorem witt_subspace_eq_lem_1380 : IsMatrixLinearEqPred6 := by
  intro hS hT h_step_hyp_47430 j r m D N κ k B hj hr hm hDN hG hk hB hC h_step_hyp_10860 a b c ha hb matrix_linear_eq_lem_10524 hc hBc
  by_contra h_eq_hyp_2980
  have h_integral_hyp_2 := not_lt.1 h_eq_hyp_2980
  rcases le_total a b with hab | hba
  · exact witt_subspace_prop_of_log_coprime_lem hS hT h_step_hyp_47430 hj hr hm hDN hG hk hB hC h_step_hyp_10860 ha hab matrix_linear_eq_lem_10524 hc hBc h_integral_hyp_2
  · refine witt_subspace_prop_of_log_coprime_lem hS hT h_step_hyp_47430 hj hr hm hDN hG hk hB hC h_step_hyp_10860 hb hba matrix_linear_eq_lem_10524.symm (by omega) hBc ?_
    rwa [mul_comm b a]

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058

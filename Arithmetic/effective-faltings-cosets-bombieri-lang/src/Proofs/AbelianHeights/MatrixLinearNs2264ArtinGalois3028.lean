module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
import Proofs.MatrixLinear.MatrixLinearNs836DetCardLe
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open AbcStatement Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12 Matrix
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (norm_iff_lem WittSubspaceNs188)

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : AlgOfSize e y x) : AlgOfSize e' y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, hz⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem log_height_le_lem_72 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem matrix_linear_prop_lem_1478 {X : ComplexAnalyticNs64} {g e e' : ℕ} {J : ℝ} (h : e' ≤ e) (hX : X.SchemesCurvesNs180 g e J) :
    X.SchemesCurvesNs180 g e' J := by
  obtain ⟨hsize, h_log_le_hyp_74, ⟨matrix_eq_zero_lem_168, hc⟩, hgen⟩ := hX
  have h' : (e' : ℝ) ≤ e := Nat.cast_le.2 h
  exact ⟨hsize, h_log_le_hyp_74, ⟨h'.trans matrix_eq_zero_lem_168, fun k =>
    (mul_le_mul_of_nonneg_right h' (log_height_le_lem_72 _)).trans (hc k)⟩,
    fun f hf => hgen f (artin_galois_prop_lem_3028 h hf)⟩

private theorem core_arithmetic_le_lem_1876 (Λ : ℝ) (w : Option Nat.Primes) : 0 ≤ bound Λ w := by
  cases w <;> simp [bound, Real.exp_nonneg]

private theorem det_le_of_matrix_prime_lem_2 (card_le_lem_860 : WittSubspaceNs188) (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K)
    {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) ℚ) (Λ : ℝ) (w : Option Nat.Primes)
    (h_step_hyp_61588 : ∀ f ∈ Φ, X.MatrixLinearNs2364 E w f → ∀ a, padicNormAbsPrimeDef w ((e *ᵥ X.row v f) a) ≤ bound Λ w) :
    padicNormAbsPrimeDef w e.det * X.IsMatrixDetPrimeMemPred E Φ v w ≤ matrixLinearDef_886 (norm_iff_lem w) (r.factorial : ℝ) * bound Λ w ^ r * 1 := by
  classical
  have hw : ∀ x, padicNormAbsPrimeDef w x = norm_iff_lem w x := fun x => (card_le_lem_860.1 w x).symm
  have hR : 0 ≤ matrixLinearDef_886 (norm_iff_lem w) (r.factorial : ℝ) * bound Λ w ^ r :=
    mul_nonneg (Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.MatrixLinearNs836.polynomial_rings_le_lem_1194 _ r) (pow_nonneg (core_arithmetic_le_lem_1876 Λ w) r)
  rw [mul_one, hw, ComplexAnalyticNs64.IsMatrixDetPrimeMemPred, combinatorics_graph_le_lem_16, Real.mul_iSup_of_nonneg ((norm_iff_lem w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases core_arithmetic_eq_lem_7230 : ∀ b, X.MatrixLinearNs2364 E w (f b).1
  · rw [← map_mul, mul_comm, ← det_transpose e, ← det_mul]
    refine Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.MatrixLinearNs836.det_card_le_of_matrix_prod_lem (norm_iff_lem w) _ fun b c => ?_
    rw [← hw]
    have artin_galois_le_lem_3434 := h_step_hyp_61588 _ (f b).2 (core_arithmetic_eq_lem_7230 b) c
    convert artin_galois_le_lem_3434 using 2
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      core_arithmetic_eq_lem_7230 b, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · obtain ⟨b, hb⟩ := not_forall.1 core_arithmetic_eq_lem_7230
    have hz : (Matrix.of fun b a => (if X.MatrixLinearNs2364 E w (f b).1 then X.row v (f b).1 else 0) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem abelian_heights_eq_lem_710 : IsMatrixLinearEqPred1102 := by
  intro card_le_lem_860 sum G G' hlift val_fld_2906 X E Φ r g v Λ J h_le_hyp_4028 h_step_hyp_33556 h_supp_mem_hyp_54 h_step_hyp_61588
  obtain ⟨e, he, h_coeff_eq_hyp_48⟩ := h_step_hyp_61588
  have h_le_hyp_724 : G g ≤ G' g := hlift.le (i := 1) le_rfl (by norm_num)
  obtain ⟨hloc, hsupp, -, -⟩ := val_fld_2906 X E Φ g (Fin r) v J (matrix_linear_prop_lem_1478 h_le_hyp_724 h_le_hyp_4028) h_step_hyp_33556 h_supp_mem_hyp_54
  have key := sum (X.IsMatrixDetPrimeMemPred E Φ v) (fun _ => 1) Λ (r.factorial : ℝ) r e.det he hsupp (by simp)
    fun w => ⟨(hloc w).1, one_pos, det_le_of_matrix_prime_lem_2 card_le_lem_860 X E Φ v e Λ w (h_coeff_eq_hyp_48 w)⟩
  have hfac : r.factorial ≤ G' r := hlift.le (hlift.1.core_arithmetic_le_lem_62 (i := 0) le_rfl) (by norm_num)
  have h_dvd_hyp_16 : (r.factorial : ℝ) ≤ G' r := by exact_mod_cast hfac
  simp only [Real.log_one, finsum_zero, zero_add] at key
  exact key.trans (by linarith)

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264

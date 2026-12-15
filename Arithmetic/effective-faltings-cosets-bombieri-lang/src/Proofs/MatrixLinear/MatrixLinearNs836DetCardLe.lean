module
public import Proofs.MatrixLinear.MatrixLinearNs2264AbsSumExists

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.MatrixLinearNs836
open Filter Matrix Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12

theorem det_card_le_of_matrix_prod_lem {r : ℕ} (w : AbsoluteValue ℚ ℝ) (N : Matrix (Fin r) (Fin r) ℚ) {B : ℝ}
    (hB : ∀ b c, w (N b c) ≤ B) : w N.det ≤ matrixLinearDef_886 w (r.factorial : ℝ) * B ^ r := by
  have h_abs_hyp_36 : ∀ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) ≤ B ^ r := by
    intro σ
    have h1 : w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) = w (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, map_prod]
    calc ∏ i, w (N (σ i) i) ≤ ∏ _i : Fin r, B :=
          Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
      _ = B ^ r := by simp
  rw [Matrix.det_apply]
  unfold matrixLinearDef_886
  split_ifs with hna
  · have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty := Finset.univ_nonempty
    rw [one_mul]
    exact (hna.apply_sum_le_sup coeff_ne_zero_of_val_lem).trans (Finset.sup'_le coeff_ne_zero_of_val_lem _ fun σ _ => h_abs_hyp_36 σ)
  · calc w (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, N (σ i) i)
        ≤ ∑ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) := w.sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := Finset.sum_le_sum fun σ _ => h_abs_hyp_36 σ
      _ = (r.factorial : ℝ) * B ^ r := by simp [Fintype.card_perm]

theorem polynomial_rings_le_lem_1194 (w : AbsoluteValue ℚ ℝ) (r : ℕ) : 0 ≤ matrixLinearDef_886 w (r.factorial : ℝ) := by
  unfold matrixLinearDef_886
  split_ifs <;> positivity

theorem core_arithmetic_le_lem_1876 (𝒮 : MatrixLinearNs708) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 ≤ bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_nonneg]

theorem artin_galois_prop_of_galois_matrix_lem (card_le_lem_860 : WittSubspaceNs188) {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes)
    (diff_det_eq_of_matrix_lem_6 : 𝒮.𝔸.val i e.det = (e.map (𝒮.𝔸.val i)).det)
    (hmul : ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.primeDef_174 v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.primeDef_174 v f a))
    (h_step_hyp_61588 : ∀ f ∈ Φ, X.MatrixLinearNs2364 i w f → ∀ c, padicNormAbsPrimeDef w (𝒮.𝔸.val i ((e *ᵥ X.primeDef_174 v f) c)) ≤ bound 𝒮 (-μ) i w) :
    padicNormAbsPrimeDef w (𝒮.𝔸.val i e.det) * combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w) ≤
      matrixLinearDef_886 (norm_iff_lem w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r * 1 := by
  have hw : ∀ x, padicNormAbsPrimeDef w x = norm_iff_lem w x := fun x => (card_le_lem_860.1 w x).symm
  have hB0 := core_arithmetic_le_lem_1876 𝒮 (-μ) i w
  have hR : 0 ≤ matrixLinearDef_886 (norm_iff_lem w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r :=
    mul_nonneg (polynomial_rings_le_lem_1194 _ r) (pow_nonneg hB0 r)
  rw [mul_one, diff_det_eq_of_matrix_lem_6, hw, combinatorics_graph_le_lem_16, Real.mul_iSup_of_nonneg ((norm_iff_lem w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases core_arithmetic_eq_lem_7230 : ∀ b, X.MatrixLinearNs2364 i w (f b).1
  · have hM : (Matrix.of fun b a => polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose =
        Matrix.of fun b c => 𝒮.𝔸.val i ((e *ᵥ X.primeDef_174 v (f b).1) c) := by
      ext b c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply, polynomial_rings_eq_lem_4394,
        core_arithmetic_eq_lem_7230 b, ↓reduceIte]
      rw [hmul _ (f b).2 c]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← map_mul, show (e.map (𝒮.𝔸.val i)).det * (Matrix.of fun b a => polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w (f b) a).det =
        ((Matrix.of fun b a => polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose).det by
      rw [Matrix.det_mul, Matrix.det_transpose, mul_comm], hM]
    refine det_card_le_of_matrix_prod_lem (norm_iff_lem w) _ fun b c => ?_
    rw [Matrix.of_apply, ← hw]
    exact h_step_hyp_61588 _ (f b).2 (core_arithmetic_eq_lem_7230 b) c
  · obtain ⟨b, hb⟩ := not_forall.1 core_arithmetic_eq_lem_7230
    have hz : (Matrix.of fun b a => polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w (f b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [polynomial_rings_eq_lem_4394, hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem log_card_le_of_matrix_lem_8 (values : SchemesCurvesNs258) (card_le_lem_860 : WittSubspaceNs188) (val_fld_2906 : IsSubmoduleTendstoLogEventuallyPred) (sum : CoreArithmeticNs2636) {𝒮 : MatrixLinearNs708}
    (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) (hΦ : X.CombinatoricsGraphNs372 Φ)
    (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 v) (hs : X.IsMatrixDetExistsPred60 Φ v μ) : X.convex_measure_eq_lem_7024 Φ (X.primeDef_174 v) ≤ r * μ := by
  obtain ⟨e, he, h_step_hyp_61588⟩ := hs
  obtain ⟨-, -, -, -, -, hsum, -, diff_det_eq_of_matrix_lem_6⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨h_step_hyp_58940, hlim⟩ := val_fld_2906 𝒮 X Φ (Fin r) v r v hΦ core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176 rfl
  have hmul : ∀ᶠ i in 𝒮.U, ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.primeDef_174 v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.primeDef_174 v f a) := by
    refine (Filter.eventually_all_finset Φ).2 fun f _ => Filter.eventually_all.2 fun c => ?_
    filter_upwards [hsum (Fin r) Finset.univ (fun a => e c a * X.primeDef_174 v f a),
      Filter.eventually_all.2 fun a => 𝒮.𝔸.val_mul (e c a) (X.primeDef_174 v f a)] with i h1 h2
    rw [show (e *ᵥ X.primeDef_174 v f) c = ∑ a ∈ Finset.univ, e c a * X.primeDef_174 v f a from rfl, h1.1]
    exact Finset.sum_congr rfl fun a _ => h2 a
  have h_coeff_eq_hyp_48 := Filter.eventually_all.2 h_step_hyp_61588
  have key : X.convex_measure_eq_lem_7024 Φ (X.primeDef_174 v) + (r : ℝ) * (-μ) ≤ 0 := by
    refine sum 𝒮 (fun i w => combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w)) (fun _ _ => 1)
      (X.convex_measure_eq_lem_7024 Φ (X.primeDef_174 v)) 0 (-μ) (r.factorial : ℝ) r e.det he ?_ hlim ?_
    · filter_upwards [h_step_hyp_58940, hmul, h_coeff_eq_hyp_48, diff_det_eq_of_matrix_lem_6 (Fin r) e] with i hg hm hs hd
      refine ⟨hg.2, by simp, fun w => ⟨hg.1 w, one_pos, ?_⟩⟩
      refine artin_galois_prop_of_galois_matrix_lem card_le_lem_860 X Φ v e μ i w hd hm fun f hf ha c => ?_
      have hb : bound 𝒮 (-μ) i w = w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1 := by
        cases w <;> simp [bound]
      rw [hb]
      exact hs c w f hf ha
    · simp
  linarith

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.MatrixLinearNs836

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264

theorem matrix_linear_eq_lem_666 : IsMatrixLinearEqPred1826 := by
  intro values card_le_lem_860 val_fld_2906 sum 𝒮 X Φ r v μ hΦ core_arithmetic_eq_lem_15176 h_step_hyp_61588 η hη
  let V : Set ℝ := {x | ∃ Φ', X.CombinatoricsGraphNs372 Φ' ∧ Φ ⊆ Φ' ∧ X.convex_measure_eq_lem_7024 Φ' (X.primeDef_174 v) = x}
  have coeff_ne_zero_of_val_lem : V.Nonempty := ⟨_, Φ, hΦ, subset_rfl, rfl⟩
  have hbdd : BddAbove V := ⟨r * μ, by
    rintro _ ⟨Φ', h1, h2, rfl⟩
    exact MatrixLinearNs836.log_card_le_of_matrix_lem_8 values card_le_lem_860 val_fld_2906 sum X Φ' v μ h1 core_arithmetic_eq_lem_15176 (h_step_hyp_61588 Φ' h1 h2)⟩
  obtain ⟨_, ⟨Φ₁, h1, h2, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup coeff_ne_zero_of_val_lem (sub_lt_self (sSup V) hη)
  refine ⟨Φ₁, h1, h2, fun Φ' h_eq_hyp_8490 h2' => ?_⟩
  have : X.convex_measure_eq_lem_7024 Φ' (X.primeDef_174 v) ≤ sSup V := le_csSup hbdd ⟨Φ', h_eq_hyp_8490, h2.trans h2', rfl⟩
  linarith

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264

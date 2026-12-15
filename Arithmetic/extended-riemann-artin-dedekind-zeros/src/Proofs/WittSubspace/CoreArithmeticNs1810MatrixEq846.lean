module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852
public import Proofs.WittSubspace.CoreArithmeticNs1810PolyPadicPrime
public import Proofs.WittSubspace.WittSubspaceNs1044WittSubspaceEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs740PolyCoeffEq
public import Proofs.CoreArithmetic.CombinatoricsGraphPolyNsLogCardSum
public import Proofs.MatrixLinear.CombinatoricsGraphPolyNsPolynomialRingsNe
public import Proofs.MatrixLinear.CombinatoricsGraphPolyNsMatrixLinearLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666
open scoped ENNReal NNReal

namespace CombinatoricsGraphPolyNs2

theorem matrix_eq_lem_846 (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ] (S : T.Sub ι) :
    S.map (0 : Matrix κ ι ℤ) = ⊥ := by
  have h0 : (0 : Matrix κ ι ℤ) = (0 : Matrix κ (Fin 0) ℤ) * (0 : Matrix (Fin 0) ι ℤ) := by simp
  have h1 : S.map (0 : Matrix (Fin 0) ι ℤ) = ⊥ := by
    apply Subtype.ext
    exact Subsingleton.elim _ _
  rw [h0, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, h1, CoreArithmeticNs170.Sub.matrix_eq_lem_58]

theorem sum_mem_lem_1116 {M : Type} [AddCommMonoid M] {MatrixLinearNs1918 b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918)
    (f : ℕ → M) :
    ∑ i ∈ matrixDef_852 MatrixLinearNs1918 b, f i = ∑ t ∈ Finset.range (2 * MatrixLinearNs1918 / b), f (2 * MatrixLinearNs1918 - t * b) := by
  unfold matrixDef_852
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h)]
  have hnb : 2 * MatrixLinearNs1918 / b * b = 2 * MatrixLinearNs1918 := Nat.div_mul_cancel h_step_hyp_29220
  refine Finset.sum_nbij' (fun s => 2 * MatrixLinearNs1918 / b - s) (fun t => 2 * MatrixLinearNs1918 / b - t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢
    omega
  · intro t ht
    simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    have h1 : s * b ≤ 2 * MatrixLinearNs1918 / b * b := Nat.mul_le_mul_right _ hs.2
    rw [Nat.sub_mul, hnb]
    congr 1
    rw [hnb] at h1
    generalize s * b = u at *
    omega

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem witt_subspace_le_lem_968 {b t : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918) (ht : t < 2 * F.MatrixLinearNs1918 / b) :
    t * b + b ≤ 2 * F.MatrixLinearNs1918 ∧ 2 * F.MatrixLinearNs1918 - t * b ∈ matrixDef_852 F.MatrixLinearNs1918 b := by
  have hnb : 2 * F.MatrixLinearNs1918 / b * b = 2 * F.MatrixLinearNs1918 := Nat.div_mul_cancel h_step_hyp_29220
  have h1 : (t + 1) * b ≤ 2 * F.MatrixLinearNs1918 / b * b := Nat.mul_le_mul_right _ ht
  rw [hnb, add_mul, one_mul] at h1
  refine ⟨h1, ?_⟩
  unfold matrixDef_852
  refine Finset.mem_image.2 ⟨2 * F.MatrixLinearNs1918 / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.sub_mul, hnb]

theorem witt_subspace_le_of_prime_lem_46 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918)
    (B : ℕ → MatrixLinearNs1896 A.M) {t : ℕ} (ht : t < 2 * F.MatrixLinearNs1918 / b) (e : ℕ) :
    (A.IsPolynomialRingsExistsPred102 ℓ ((B (2 * F.MatrixLinearNs1918 - t * b)).b e)).map (F.matrixDef_334 b e) ≤
      (log_card_sum_le_lem (A.pl ℓ).T (A.IsPolynomialRingsExistsPred102 ℓ ((F.wittSubspaceDef_330 b B).map (matrixMatrixDef_262 ℚ F.MatrixLinearNs16))) (fun s => polyMatrixCoeffDef F b (s * b)) t).map
        (polyMatrixCoeffDef F b (t * b)) := by
  obtain ⟨hR, hi⟩ := witt_subspace_le_lem_968 F hb h_step_hyp_29220 ht
  rw [← combinatorics_graph_eq_lem_4970 F (m := t * b) hR e, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  apply CoreArithmeticNs170.Sub.matrix_le_lem_6
  have hsub : 2 * F.MatrixLinearNs1918 - (2 * F.MatrixLinearNs1918 - t * b) = t * b := by
    generalize t * b = u at hR ⊢
    omega
  have hq := matrix_linear_le_lem_594 F hb h_step_hyp_29220 B hi e
  rw [hsub] at hq
  suffices h : ∀ s ≤ t, (A.IsPolynomialRingsExistsPred102 ℓ ((B (2 * F.MatrixLinearNs1918 - t * b)).b e)).map (lift F (t * b) e) ≤
      log_card_sum_le_lem (A.pl ℓ).T (A.IsPolynomialRingsExistsPred102 ℓ ((F.wittSubspaceDef_330 b B).map (matrixMatrixDef_262 ℚ F.MatrixLinearNs16))) (fun s => polyMatrixCoeffDef F b (s * b)) s from
    h t le_rfl
  intro s
  induction s with
  | zero => intro _; exact (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone hq)
  | succ s ih =>
    intro hs
    refine le_inf (ih (by omega)) ?_
    have finrank_le_lem_260 : s * b + b ≤ t * b := by
      have := Nat.mul_le_mul_right b (show s + 1 ≤ t by omega)
      rwa [add_mul, one_mul] at this
    have h0 : ((A.IsPolynomialRingsExistsPred102 ℓ ((B (2 * F.MatrixLinearNs1918 - t * b)).b e)).map (lift F (t * b) e)).map
        (polyMatrixCoeffDef F b (s * b)) = ⊥ := by
      rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, combinatorics_graph_eq_zero_lem_484 F finrank_le_lem_260 e, matrix_eq_lem_846]
    exact CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.1 h0.le

theorem sum_le_lem_1492 (u : Finset ℕ) (f : ℕ → ℝ) :
    ENNReal.ofReal (∑ t ∈ u, f t) ≤ ∑ t ∈ u, ENNReal.ofReal (f t) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

end CombinatoricsGraphPolyNs2

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

open CombinatoricsGraphPolyNs2 in
theorem padic_val_sum_le_of_prime_lem_4 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918) {B : ℕ → MatrixLinearNs1896 A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).ConvexMeasureNs128) :
    ENNReal.ofReal (1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ)) ≤
      A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (F.wittSubspaceDef_330 b B) +
        ENNReal.ofReal (∑ v, F.padicValMatrixPrimeDef ℓ v * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b) := by
  classical
  have h_log_hyp_526 : A.IsPolynomialRingsExistsPred102 ℓ ((F.wittSubspaceDef_330 b B).map (matrixMatrixDef_262 ℚ F.MatrixLinearNs16)) ∈ (A.pl ℓ).T.C _ := (A.prop_fld_224 ℓ _).1.1
  have h_step_hyp_18248 : (A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B)).map F.MatrixLinearNs16 ∈ (A.pl ℓ).T.C _ :=
    (A.pl ℓ).T.matrix_mem_fld_2 F.MatrixLinearNs16 _ (A.prop_fld_224 ℓ _).1.1
  have hBA : (A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B)).map F.MatrixLinearNs16 ≤ A.IsPolynomialRingsExistsPred102 ℓ ((F.wittSubspaceDef_330 b B).map (matrixMatrixDef_262 ℚ F.MatrixLinearNs16)) :=
    A.convex_measure_eq_of_matrix_lem_88 ℓ F.MatrixLinearNs16 _
  have hsplit := sum_le_of_matrix_lem_34 (A.pl ℓ).T h_log_hyp_526 h_step_hyp_18248 hBA (fun s => polyMatrixCoeffDef F b (s * b))
    (2 * F.MatrixLinearNs1918 / b)
  have hN2 : 1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) =
      ∑ t ∈ Finset.range (2 * F.MatrixLinearNs1918 / b), (B (2 * F.MatrixLinearNs1918 - t * b)).artinGaloisDef_56 *
        (((2 * F.MatrixLinearNs1918 - t * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) := by
    unfold sumDef_190
    generalize (∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ)) = s
    rw [sum_mem_lem_1116 hb h_step_hyp_29220, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have h_step_hyp_30152 : ∑ v, F.padicValMatrixPrimeDef ℓ v * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b =
      ∑ t ∈ Finset.range (2 * F.MatrixLinearNs1918 / b),
        ∑ v, F.padicValMatrixPrimeDef ℓ v * AnalyticZeroFree.nat_deg_exists_lem ℓ (B (2 * F.MatrixLinearNs1918 - t * b)) (F.node v : ZMod ℓ) b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, sum_mem_lem_1116 hb h_step_hyp_29220]
  have hy : ∀ t ∈ Finset.range (2 * F.MatrixLinearNs1918 / b),
      0 ≤ ∑ v, F.padicValMatrixPrimeDef ℓ v * AnalyticZeroFree.nat_deg_exists_lem ℓ (B (2 * F.MatrixLinearNs1918 - t * b)) (F.node v : ZMod ℓ) b := by
    intro t _
    refine Finset.sum_nonneg fun v _ => mul_nonneg ?_ (AnalyticZeroFree.val_eq_zero_lem_16 ℓ (hfin _) _ _)
    unfold padicValMatrixPrimeDef
    positivity
  have key : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ)) ≤
        A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (F.wittSubspaceDef_330 b B) +
          ENNReal.ofReal (∑ v, F.padicValMatrixPrimeDef ℓ v * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b) +
          ((2 * F.MatrixLinearNs1918 / b : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε := by
    intro ε hε
    rw [hN2, h_step_hyp_30152, ENNReal.ofReal_sum_of_nonneg hy]
    refine (sum_le_lem_1492 _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun t => (A.pl ℓ).T.rel
        ((log_card_sum_le_lem (A.pl ℓ).T (A.IsPolynomialRingsExistsPred102 ℓ ((F.wittSubspaceDef_330 b B).map (matrixMatrixDef_262 ℚ F.MatrixLinearNs16))) (fun s => polyMatrixCoeffDef F b (s * b)) t).map
          (polyMatrixCoeffDef F b (t * b)))
        ((log_card_sum_le_lem (A.pl ℓ).T ((A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B)).map F.MatrixLinearNs16) (fun s => polyMatrixCoeffDef F b (s * b)) t).map
          (polyMatrixCoeffDef F b (t * b))) +
        ENNReal.ofReal (∑ v, F.padicValMatrixPrimeDef ℓ v * AnalyticZeroFree.nat_deg_exists_lem ℓ (B (2 * F.MatrixLinearNs1918 - t * b)) (F.node v : ZMod ℓ) b) +
        ENNReal.ofReal ε) fun t ht => ?_).trans ?_
    · have ht' := Finset.mem_range.1 ht
      obtain ⟨hR, -⟩ := witt_subspace_le_lem_968 F hb h_step_hyp_29220 ht'
      have matrix_linear_eq_lem_7622 : b ≤ 2 * F.MatrixLinearNs1918 - t * b := by
        generalize t * b = u at hR ⊢
        omega
      obtain ⟨e, he⟩ := F.padic_val_sum_le_of_prime_lem_2 ℓ (hfin (2 * F.MatrixLinearNs1918 - t * b)) hb matrix_linear_eq_lem_7622 (Nat.sub_le _ _) hε
      refine he.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      exact (WittSubspaceNs1044.convex_measure_le_lem_2076 _ (witt_subspace_le_of_prime_lem_46 F ℓ hb h_step_hyp_29220 B ht' e)).trans
        (WittSubspaceNs1044.convex_measure_le_lem_3936 _ (matrix_linear_le_of_prime_lem_6 F ℓ hb h_step_hyp_29220 hB hfin ht'))
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      exact add_le_add (add_le_add hsplit le_rfl) le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hn : (0 : ℝ) ≤ ((2 * F.MatrixLinearNs1918 / b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε : (0 : ℝ) < δ / ((2 * F.MatrixLinearNs1918 / b : ℕ) + 1) :=
    div_pos (by exact_mod_cast hδ) (by positivity)
  refine (key _ hε).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [δ.2]

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810

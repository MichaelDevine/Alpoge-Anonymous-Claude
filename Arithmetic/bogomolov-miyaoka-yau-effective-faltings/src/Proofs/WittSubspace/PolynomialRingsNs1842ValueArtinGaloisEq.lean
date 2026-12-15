module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
import Proofs.PolynomialRings.PolynomialRingsNs1392ArtinGalois1890

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels Real

section Value
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

private theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

private theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z z.A.one_mem]
  exact map_one z.φ

private theorem artin_galois_mem_lem_22 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z ha, AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z hc, AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem artin_galois_mem_lem_6 {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z ha, AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z (z.A.neg_mem ha)]
  exact map_neg z.φ ⟨a, ha⟩

private theorem prod_mem_lem_162 {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z (hf i)).symm

private theorem matrix_linear_eq_lem_10236 {a : K} (ha : a ∈ z.A) (hai : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a * z.val a⁻¹ = 1 := by
  rw [← AbelianHeightsNs390.artin_galois_mem_lem_24 z ha hai, mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]

end Value

private theorem witt_subspace_eq_of_fin_place_lem_28 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F} (hy : v y < 1) :
    v (1 + y) = 1 := by
  refine le_antisymm ((FinitePlace.add_le v 1 y).trans (by rw [map_one]; exact max_le le_rfl hy.le)) ?_
  have h := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

private theorem matrix_linear_le_lem_2298 {x : ℝ} : log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

private theorem matrix_linear_le_lem_372 {F ι : Type} [Field F] [NumberField F] (hL : WittSubspaceNs188) (w : Place F) (u : ι → F) :
    0 ≤ IsAbelianHeightsExistsPred190 w u ∧ IsAbelianHeightsExistsPred190 w u ≤ w.logNorm := by
  have h0 : 0 ≤ w.logNorm := ((hL F).2.1 w 1 1).2.2.1
  unfold IsAbelianHeightsExistsPred190
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_rfl, h0⟩

private def matrixLinearDef_1276 {K : Type} [Field K] (x : K) : Fin 3 → K := ![1, 1, -(x⁻¹ ^ 2)]

private theorem matrix_linear_prop_lem_1612 {a : ℕ} {G : ℕ → ℕ} (hT : ArtinGaloisNs2378 a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : IsPolynomialRingsLePred166 a P T) (hP : IsWittSubspaceLePred70 g P T) (l : Fin P.n) (c : Fin 3) :
    AlgOfSize (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ AlgOfSize (G^[2] g) (P.x ∘ T) (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) c) ∧
      AlgOfSize (G^[3] g) (P.x ∘ T) (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) c)⁻¹ := by
  let E : ArtinGaloisNs758 := ⟨P.K, Fin P.n, P.x ∘ T, hF.1.1⟩
  have hτ : AlgOfSize g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hT.core_arithmetic_eq_lem_13166 E g _ _ hτ hτ
  have hinv : AlgOfSize (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : AlgOfSize (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have h_le_hyp_13138 : g ≤ G g := hT.core_arithmetic_le_lem_262 1 g
  have hu : AlgOfSize (G^[2] g) E.y (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) c) := by
    have ha := (hT.core_arithmetic_eq_lem_13166 E (G g) _ _ h1 (AbelianHeightsNs390.artin_galois_prop_lem_3028 h_le_hyp_13138 hτ)).1
    have hb := (hT.core_arithmetic_eq_lem_13166 E (G g) _ _ h1 hinv).1
    have hc := AbelianHeightsNs390.artin_galois_prop_lem_3028 (hT.core_arithmetic_le_lem_262 2 g) hτ
    change AlgOfSize (G (G g)) E.y _
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  change AlgOfSize (G (G (G g))) E.y _
  exact (hT.core_arithmetic_eq_lem_13166 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem matrix_linear_le_lem_292 {K F : Type} [Field K] [Field F] [NumberField F] (z : CoreArithmeticNs62 K F)
    (v : FinitePlace F) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, v (z.val (PolynomialRingsNs1392.polynomialRingsDef_1104 x c)) = 1 ∧ matrixLinearDef_1276 x c ∈ z.A ∧
      0 < v (z.val (matrixLinearDef_1276 x c)) ∧ -log (v (z.val (matrixLinearDef_1276 x c))) ≤ 2 * log⁺ (v (z.val x)) := by
  have matrix_linear_le_lem_796 : v (z.val 1) = 1 := by rw [tensor_liouville_eq_zero_lem_2, map_one]
  have matrix_linear_eq_lem_8968 : 0 ≤ log⁺ (v (z.val x)) := posLog_nonneg
  have hn : v (z.val x) * v (z.val x⁻¹) = 1 := by
    rw [← map_mul, matrix_linear_eq_lem_10236 z hx hxi hx0, map_one]
  rcases lt_trichotomy (v (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show matrixLinearDef_1276 x 1 = 1 from rfl, matrix_linear_le_lem_796]; norm_num, ?_⟩
    · change v (z.val (1 + x)) = 1
      rw [artin_galois_mem_lem_22 z z.A.one_mem hx, tensor_liouville_eq_zero_lem_2]
      exact witt_subspace_eq_of_fin_place_lem_28 v h
    · rw [show matrixLinearDef_1276 x 1 = 1 from rfl, matrix_linear_le_lem_796, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show matrixLinearDef_1276 x 0 = 1 from rfl, matrix_linear_le_lem_796]; norm_num, ?_⟩
    rw [show matrixLinearDef_1276 x 0 = 1 from rfl, matrix_linear_le_lem_796, log_one]; linarith
  · have hpos : 0 < v (z.val x) := zero_lt_one.trans h
    have hi : v (z.val x⁻¹) = (v (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have artin_galois_eq_lem_4524 : v (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : matrixLinearDef_1276 x 2 = -(x⁻¹ * x⁻¹) := by simp [matrixLinearDef_1276, sq]
    have matrix_eq_lem_224 : v (z.val (matrixLinearDef_1276 x 2)) = (v (z.val x))⁻¹ * (v (z.val x))⁻¹ := by
      rw [hf, artin_galois_mem_lem_6 z (z.A.mul_mem hxi hxi), map_neg_eq_map, AbelianHeightsNs390.artin_galois_mem_lem_24 z hxi hxi, map_mul, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [matrix_eq_lem_224]; positivity, ?_⟩
    · change v (z.val (1 + x⁻¹)) = 1
      rw [artin_galois_mem_lem_22 z z.A.one_mem hxi, tensor_liouville_eq_zero_lem_2]
      exact witt_subspace_eq_of_fin_place_lem_28 v artin_galois_eq_lem_4524
    · rw [matrix_eq_lem_224, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := matrix_linear_le_lem_2298 (x := v (z.val x))
      linarith

private theorem prod_eq_lem_64 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T)
    (c : Fin P.n → Fin 3) : P.matrixDetDef_90 (fun l => PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l)) =
      ∏ l, matrixLinearDef_1276 (P.x (T l)) (c l) * (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))⁻¹ := by
  rw [Pair.matrixDetDef_90, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  rw [PolynomialRingsNs1392.polynomial_rings_eq_lem_6534, hD i j]
  split_ifs with h
  · subst h; simp [matrixLinearDef_1276, div_eq_mul_inv]
  · simp

private theorem sum_le_lem_1058 {a : ℕ} {G : ℕ → ℕ} (hT : ArtinGaloisNs2378 a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : IsPolynomialRingsLePred166 a P T) (hP : IsWittSubspaceLePred70 g P T) (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T)
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (hz : IsWittSubspaceMemPred14 (G^[3] g) (P.x ∘ T) z)
    (v : FinitePlace F) :
    ∃ u : Fin P.n → P.K, IsFrame (G^[2] g) P T u ∧ (∀ l, v (z.val (u l)) = 1) ∧
      0 < v (z.val (P.matrixDetDef_90 u)) ∧
        -log (v (z.val (P.matrixDetDef_90 u))) ≤ 2 * ∑ l, log⁺ (v (z.val (P.x (T l)))) := by
  have h_le_hyp_6838 : g ≤ G^[3] g := hT.core_arithmetic_le_lem_262 3 g
  have h_le_hyp_11536 : G g ≤ G^[3] g := hT.combinatorics_graph_le_lem_1586 (i := 1) (by norm_num) le_rfl
  have h_step_hyp_45160 : G^[2] g ≤ G^[3] g := hT.combinatorics_graph_le_lem_1586 (by norm_num) le_rfl
  have h_step_hyp_21340 : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (AbelianHeightsNs390.artin_galois_prop_lem_3028 h_le_hyp_6838 (hP.2.2.1 (T l)))
  have h_step_hyp_13422 : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (AbelianHeightsNs390.artin_galois_prop_lem_3028 h_le_hyp_11536 (matrix_linear_prop_lem_1612 hT hF hP l 0).1)
  choose c hc using fun l => matrix_linear_le_lem_292 z v (h_step_hyp_21340 l) (h_step_hyp_13422 l) (P.x_ne (T l))
  have log_height_finrank_log_le_lem_8 := fun l => matrix_linear_prop_lem_1612 hT hF hP l (c l)
  have h_abs_le_hyp_170 : ∀ l, PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (AbelianHeightsNs390.artin_galois_prop_lem_3028 h_step_hyp_45160 (log_height_finrank_log_le_lem_8 l).2.1)
  have h_step_hyp_10604 : ∀ l, (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (log_height_finrank_log_le_lem_8 l).2.2
  have hu0 : ∀ l, PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, artin_galois_eq_zero_lem_6, map_zero] at h
    exact zero_ne_one h
  have hfA : ∀ l, matrixLinearDef_1276 (P.x (T l)) (c l) * (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (h_step_hyp_10604 l)
  have hnorm : v (z.val (P.matrixDetDef_90 fun l => PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))) =
      ∏ l, v (z.val (matrixLinearDef_1276 (P.x (T l)) (c l))) := by
    rw [prod_eq_lem_64 hD c, prod_mem_lem_162 z _ hfA, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [AbelianHeightsNs390.artin_galois_mem_lem_24 z (hc l).2.1 (h_step_hyp_10604 l), map_mul]
    have hinv : v (z.val (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))) *
        v (z.val (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← map_mul, matrix_linear_eq_lem_10236 z (h_abs_le_hyp_170 l) (h_step_hyp_10604 l) (hu0 l), map_one]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < v (z.val (P.matrixDetDef_90 fun l => PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l), ⟨fun l => (log_height_finrank_log_le_lem_8 l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, artin_galois_eq_zero_lem_6, map_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem witt_subspace_le_lem_1278 {β j B c Q : ℝ} (e : ℕ) (hB : 0 < B) (h : 1 ≤ B * (β * j ^ e))
    (hc : e * c ≤ e * log B + Q) : -log β ≤ e * (log j - c) + (e + 1) * log B + Q := by
  have hpos : 0 < B * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  linarith

private theorem matrix_linear_le_lem_782 {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  have h1 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  linarith

private theorem matrix_linear_le_lem_316 {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (prop_fld_236 : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (h_eq_hyp_6070 : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) prop_fld_236) h
  rw [log_mul (exp_pos _).ne' prop_fld_236.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact matrix_linear_le_lem_2298
  have h4 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  rw [sub_zero]
  nlinarith

theorem matrix_linear_eq_lem_5568 : IsWittSubspaceEqPred222 := by
  intro hL a G G' hG hLog hR g j s N E P T e r t b hF hreg hs' F _ _ z w hz ht
  obtain ⟨hP, hD, hr, he, htS, h_le_hyp_6578, polynomial_rings_eq_lem_496, log_height_le_lem_26⟩ := hreg
  have hT := hG.1
  have h_step_hyp_24042 : G^[j + 3] g ≤ s := (hG.core_arithmetic_le_lem_2330 (i := j + 3) (L := j + 1) (by omega) g).trans hs'
  have h_step_hyp_15512 : G^[j + 1] (G^[2] g) ≤ s := by rw [← Function.iterate_add_apply]; exact h_step_hyp_24042
  have h3 : G^[3] g ≤ s := (hT.combinatorics_graph_le_lem_1586 (by omega) le_rfl).trans h_step_hyp_24042
  have h1 : G g ≤ s := (hT.combinatorics_graph_le_lem_1586 (i := 1) (j := j + 3) (by omega) le_rfl).trans h_step_hyp_24042
  have hB1 : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1
  have h_le_hyp_10496 : 0 ≤ log (w.bound N) := log_nonneg hB1
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hj0 : (0 : ℝ) < j + 1 := by positivity
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) hj0.le
  obtain ⟨core_arithmetic_mem_lem_1174, i₀, h_mem_hyp_3406, -, -, hA⟩ := hLog g s N E P T e r 1 t (fun _ => b) hF
    ⟨hP, hD, he, htS, fun _ => h_le_hyp_6578, ⟨0, polynomial_rings_eq_lem_496⟩, fun O hO hc => by
      obtain ⟨u, -, hu⟩ := log_height_le_lem_26 O hO hc
      exact ⟨u, 0, hu⟩⟩ h1 F z w hz ht
  have hfin : (e : ℝ) * IsAbelianHeightsExistsPred190 w (z.val ∘ core_arithmetic_mem_lem_1174) ≤ e * log (w.bound N) +
      (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) →
      ∃ u, IsFrame s P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u)) + (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    fun hc => ⟨core_arithmetic_mem_lem_1174, h_mem_hyp_3406, witt_subspace_le_lem_1278 e (zero_lt_one.trans_le hB1) hA hc⟩
  have hΛ := matrix_linear_le_lem_372 hL w (z.val ∘ core_arithmetic_mem_lem_1174)
  cases w with
  | inl v =>
    apply hfin
    have h0 : IsAbelianHeightsExistsPred190 (Sum.inl v : Place F) (z.val ∘ core_arithmetic_mem_lem_1174) = 0 := by simp [IsAbelianHeightsExistsPred190, Place.logNorm]
    rw [h0, mul_zero]
    exact add_nonneg (mul_nonneg he0 h_le_hyp_10496) hQ
  | inr v =>
    by_cases hN : Place.bound (.inr v) N = 1
    ·
      obtain ⟨u₀, hF₀, hU₀, hJ₀, h_matrix_det_ne_zero_hyp_8⟩ := sum_le_lem_1058 hT hF hP hD z
        (fun f hf => hz.generic f (AbelianHeightsNs390.artin_galois_prop_lem_3028 h3 hf)) v
      have hg₁ : g ≤ G^[2] g := hT.core_arithmetic_le_lem_262 2 g
      have h_eq_hyp_8586 : IsValExistsPred56 (G^[2] g) P T e t b := ⟨AbelianHeightsNs390.abelian_heights_prop_lem_648 hg₁ hP, hD, hr.trans hg₁,
        he.trans hg₁, fun i => AbelianHeightsNs390.artin_galois_prop_lem_3028 hg₁ (htS i), AbelianHeightsNs390.artin_galois_prop_lem_3028 hg₁ h_le_hyp_6578, polynomial_rings_eq_lem_496, log_height_le_lem_26⟩
      obtain ⟨u', hF', hU', matrix_eq_of_mvpoly_poly_lem_14⟩ := hR (G^[2] g) (j + 1) s N E P T e r t b u₀ hF h_eq_hyp_8586 hF₀ h_step_hyp_15512 F z v hz hN
        (fun i => ht i) hU₀
      have hc' : IsAbelianHeightsExistsPred190 (Sum.inr v : Place F) (z.val ∘ u') = 0 := by
        unfold IsAbelianHeightsExistsPred190
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      rcases matrix_eq_of_mvpoly_poly_lem_14 with h1 | h1
      · exact ⟨u', hF', by rw [hc']; exact matrix_linear_le_lem_782 e h_le_hyp_10496 hQ h1⟩
      · by_cases h_eq_hyp_6070 : log⁺ (Place.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (Place.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((j + 1 : ℕ) : ℝ) * Place.logNorm (.inr v)
        · exact ⟨u', hF', by rw [hc']; exact matrix_linear_le_lem_316 e (j + 1) h_le_hyp_10496 hQ hJ₀ h_matrix_det_ne_zero_hyp_8 h1 h_eq_hyp_6070⟩
        ·
          apply hfin
          have h_le_hyp_4608 : (e : ℝ) * Place.logNorm (.inr v) ≤
              (log⁺ (Place.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (Place.norm (.inr v) (z.val (P.x (T l))))) / (j + 1) := by
            rw [le_div_iff₀ hj0]
            push_cast at h_eq_hyp_6070
            nlinarith
          have artin_galois_eq_lem_7246 := mul_le_mul_of_nonneg_left hΛ.2 he0
          rw [hN, log_one, mul_zero]
          linarith
    ·
      apply hfin
      have diff_on_diff_exists_lem_8 := ((hL F).2.1 (.inr v) N 1).2.2.2 hN
      have artin_galois_eq_lem_7246 := mul_le_mul_of_nonneg_left (hΛ.2.trans diff_on_diff_exists_lem_8) he0
      linarith

end Arithmetic2.PolynomialRingsNs1842

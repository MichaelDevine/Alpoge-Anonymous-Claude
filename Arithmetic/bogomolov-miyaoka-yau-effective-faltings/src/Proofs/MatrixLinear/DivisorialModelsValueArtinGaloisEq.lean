module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
import Proofs.PolynomialRings.PolynomialRingsNs1392ArtinGalois1890

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264 Real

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

section Norms
variable (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

private theorem core_arithmetic_eq_lem_222 : w.norm 1 = 1 := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h := ((hL F).1 w 1 1).1
  rw [one_mul] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem core_arithmetic_le_of_sum_lem_2 (x y : F) : w.norm (x * y) = w.norm x * w.norm y := ((hL F).1 w x y).1

private theorem matrix_linear_eq_lem_14 (x : F) : w.norm (-x) = w.norm x := by
  have h1 : w.norm (-1) * w.norm (-1) = 1 := by
    rw [← core_arithmetic_le_of_sum_lem_2 hL, neg_mul_neg, one_mul, core_arithmetic_eq_lem_222 hL]
  have h0 : 0 ≤ w.norm (-1) := ((hL F).1 w (-1) 0).2.2.1
  have hm : w.norm (-1) = 1 := by nlinarith
  rw [neg_eq_neg_one_mul, core_arithmetic_le_of_sum_lem_2 hL, hm, one_mul]

private theorem prod_eq_lem_4 {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  let φ : F →* ℝ := { toFun := w.norm, map_one' := core_arithmetic_eq_lem_222 hL w, map_mul' := core_arithmetic_le_of_sum_lem_2 hL w }
  exact map_prod φ f Finset.univ

private theorem witt_subspace_le_lem_860 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

private theorem abs_prod_le_lem_16 (N : ℕ+) (k : ℕ) : w.bound (N ^ k) = w.bound N ^ k := by
  induction k with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    have h1 : 1 ≤ w.bound 1 := ((hL F).2.1 w 1 1).1
    rw [mul_one] at h
    rw [pow_zero, pow_zero]
    nlinarith
  | succ k ih => rw [pow_succ, ((hL F).2.1 w _ N).2.1, ih, pow_succ]

private theorem matrix_linear_le_lem_2408 (h2 : w.bound 2 = 1) {y : F} (hy : w.norm y < 1) : w.norm (1 + y) = 1 := by
  have hu : ∀ a c : F, w.norm (a + c) ≤ max (w.norm a) (w.norm c) := fun a c => by
    have h := ((hL F).1 w a c).2.2.2.2
    rwa [h2, one_mul] at h
  refine le_antisymm ((hu 1 y).trans (by rw [core_arithmetic_eq_lem_222 hL]; exact max_le le_rfl hy.le)) ?_
  have h := hu (1 + y) (-y)
  rw [add_neg_cancel_right, core_arithmetic_eq_lem_222 hL, matrix_linear_eq_lem_14 hL] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

end Norms

private theorem polynomial_rings_dvd_of_abs_lem (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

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

private def matrixLinearDef_1190 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    ArtinGaloisNs758 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem matrix_linear_prop_lem_1612 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) (l : Fin P.n) (c : Fin 3) :
    AlgOfSize (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ AlgOfSize (G^[2] g) (P.x ∘ T) (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) c) ∧
      AlgOfSize (G^[3] g) (P.x ∘ T) (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) c)⁻¹ := by
  let E := matrixLinearDef_1190 P T hP.2.1
  have hτ : AlgOfSize g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hS.1 E g _ _ hτ hτ
  have hinv : AlgOfSize (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : AlgOfSize (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have h_le_hyp_13138 : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  have val_fld_4718 : G^[2] g = G (G g) := rfl
  have val_fld_4290 : G^[3] g = G (G (G g)) := rfl
  have hu : AlgOfSize (G^[2] g) E.y (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) c) := by
    rw [val_fld_4718]
    have ha := (hS.1 E (G g) _ _ h1 (AbelianHeightsNs390.artin_galois_prop_lem_3028 h_le_hyp_13138 hτ)).1
    have hb := (hS.1 E (G g) _ _ h1 hinv).1
    have hc := AbelianHeightsNs390.artin_galois_prop_lem_3028 (h_le_hyp_13138.trans (hG.core_arithmetic_le_lem_36 (G g)).le) hτ
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  rw [val_fld_4290]
  exact (hS.1 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem matrix_linear_le_lem_292 (hL : WittSubspaceNs188) {K F : Type} [Field K] [Field F] [NumberField F]
    (z : CoreArithmeticNs62 K F) (w : Place F) (h2 : w.bound 2 = 1) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, w.norm (z.val (PolynomialRingsNs1392.polynomialRingsDef_1104 x c)) = 1 ∧ matrixLinearDef_1276 x c ∈ z.A ∧
      0 < w.norm (z.val (matrixLinearDef_1276 x c)) ∧ -log (w.norm (z.val (matrixLinearDef_1276 x c))) ≤ 2 * log⁺ (w.norm (z.val x)) := by
  have matrix_linear_le_lem_796 : w.norm (z.val 1) = 1 := by rw [tensor_liouville_eq_zero_lem_2, core_arithmetic_eq_lem_222 hL]
  have matrix_linear_eq_lem_8968 : 0 ≤ log⁺ (w.norm (z.val x)) := posLog_nonneg
  have hn : w.norm (z.val x) * w.norm (z.val x⁻¹) = 1 := by
    rw [← core_arithmetic_le_of_sum_lem_2 hL, matrix_linear_eq_lem_10236 z hx hxi hx0, core_arithmetic_eq_lem_222 hL]
  rcases lt_trichotomy (w.norm (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show matrixLinearDef_1276 x 1 = 1 from rfl, matrix_linear_le_lem_796]; norm_num, ?_⟩
    · change w.norm (z.val (1 + x)) = 1
      rw [artin_galois_mem_lem_22 z z.A.one_mem hx, tensor_liouville_eq_zero_lem_2]
      exact matrix_linear_le_lem_2408 hL w h2 h
    · rw [show matrixLinearDef_1276 x 1 = 1 from rfl, matrix_linear_le_lem_796, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show matrixLinearDef_1276 x 0 = 1 from rfl, matrix_linear_le_lem_796]; norm_num, ?_⟩
    rw [show matrixLinearDef_1276 x 0 = 1 from rfl, matrix_linear_le_lem_796, log_one]; linarith
  · have hpos : 0 < w.norm (z.val x) := zero_lt_one.trans h
    have hi : w.norm (z.val x⁻¹) = (w.norm (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have artin_galois_eq_lem_4524 : w.norm (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : matrixLinearDef_1276 x 2 = -(x⁻¹ * x⁻¹) := by simp [matrixLinearDef_1276, sq]
    have matrix_eq_lem_224 : w.norm (z.val (matrixLinearDef_1276 x 2)) = (w.norm (z.val x))⁻¹ * (w.norm (z.val x))⁻¹ := by
      rw [hf, artin_galois_mem_lem_6 z (z.A.mul_mem hxi hxi), matrix_linear_eq_lem_14 hL, AbelianHeightsNs390.artin_galois_mem_lem_24 z hxi hxi, core_arithmetic_le_of_sum_lem_2 hL, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [matrix_eq_lem_224]; positivity, ?_⟩
    · change w.norm (z.val (1 + x⁻¹)) = 1
      rw [artin_galois_mem_lem_22 z z.A.one_mem hxi, tensor_liouville_eq_zero_lem_2]
      exact matrix_linear_le_lem_2408 hL w h2 artin_galois_eq_lem_4524
    · rw [matrix_eq_lem_224, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := matrix_linear_le_lem_2298 (x := w.norm (z.val x))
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

private theorem sum_le_lem_1058 (hL : WittSubspaceNs188) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) {F : Type} [Field F]
    [NumberField F] (z : CoreArithmeticNs62 P.K F) (hz : IsWittSubspaceMemPred14 (G^[3] g) (P.x ∘ T) z) (w : Place F) (h2 : w.bound 2 = 1) :
    ∃ u : Fin P.n → P.K, IsFrame (G^[2] g) P T u ∧ (∀ l, w.norm (z.val (u l)) = 1) ∧
      0 < w.norm (z.val (P.matrixDetDef_90 u)) ∧
        -log (w.norm (z.val (P.matrixDetDef_90 u))) ≤ 2 * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := by
  have h_le_hyp_6838 : g ≤ G^[3] g := hG.core_arithmetic_le_lem_262 3 g
  have h_le_hyp_11536 : G g ≤ G^[3] g := hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl
  have h_step_hyp_45160 : G^[2] g ≤ G^[3] g := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have h_step_hyp_21340 : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (AbelianHeightsNs390.artin_galois_prop_lem_3028 h_le_hyp_6838 (hP.2.2.1 (T l)))
  have h_step_hyp_13422 : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (AbelianHeightsNs390.artin_galois_prop_lem_3028 h_le_hyp_11536 (matrix_linear_prop_lem_1612 hG hS hP l 0).1)
  choose c hc using fun l => matrix_linear_le_lem_292 hL z w h2 (h_step_hyp_21340 l) (h_step_hyp_13422 l) (P.x_ne (T l))
  have log_height_finrank_log_le_lem_8 := fun l => matrix_linear_prop_lem_1612 hG hS hP l (c l)
  have h_abs_le_hyp_170 : ∀ l, PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (AbelianHeightsNs390.artin_galois_prop_lem_3028 h_step_hyp_45160 (log_height_finrank_log_le_lem_8 l).2.1)
  have h_step_hyp_10604 : ∀ l, (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (log_height_finrank_log_le_lem_8 l).2.2
  have h_step_hyp_32686 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
  have hu0 : ∀ l, PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, artin_galois_eq_zero_lem_6, h_step_hyp_32686] at h
    exact zero_ne_one h
  have hfA : ∀ l, matrixLinearDef_1276 (P.x (T l)) (c l) * (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (h_step_hyp_10604 l)
  have hnorm : w.norm (z.val (P.matrixDetDef_90 fun l => PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))) =
      ∏ l, w.norm (z.val (matrixLinearDef_1276 (P.x (T l)) (c l))) := by
    rw [prod_eq_lem_64 hD c, prod_mem_lem_162 z _ hfA, prod_eq_lem_4 hL]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [AbelianHeightsNs390.artin_galois_mem_lem_24 z (hc l).2.1 (h_step_hyp_10604 l), core_arithmetic_le_of_sum_lem_2 hL]
    have hinv : w.norm (z.val (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))) *
        w.norm (z.val (PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← core_arithmetic_le_of_sum_lem_2 hL, matrix_linear_eq_lem_10236 z (h_abs_le_hyp_170 l) (h_step_hyp_10604 l) (hu0 l), core_arithmetic_eq_lem_222 hL]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < w.norm (z.val (P.matrixDetDef_90 fun l => PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => PolynomialRingsNs1392.polynomialRingsDef_1104 (P.x (T l)) (c l), ⟨fun l => (log_height_finrank_log_le_lem_8 l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, artin_galois_eq_zero_lem_6, h_step_hyp_32686] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem matrix_linear_le_lem_1354 {β j B₀ B c Q : ℝ} (e : ℕ) (hB₀ : 0 < B₀) (h : 1 ≤ B₀ * (β * j ^ e))
    (hc : e * c + log B₀ ≤ log B + Q) : -log β ≤ e * (log j - c) + log B + Q := by
  have hpos : 0 < B₀ * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB₀.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [mul_sub]
  linarith

private theorem matrix_linear_le_lem_782 {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [sub_zero]
  linarith

private theorem matrix_linear_le_lem_316 {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (prop_fld_236 : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (h_eq_hyp_6070 : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) prop_fld_236) h
  rw [log_mul (exp_pos _).ne' prop_fld_236.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact matrix_linear_le_lem_2298
  rw [sub_zero]
  nlinarith

theorem matrix_linear_eq_lem_5568 : IsWittSubspaceEqPred222 := by
  intro hL G G' hG hS h_step_hyp_15192 hR g P T e s t b hreg F _ _ z w hz ht
  obtain ⟨hP, hD, hs, he, htS, h_le_hyp_6578, polynomial_rings_eq_lem_496, log_height_le_lem_26⟩ := hreg
  have h_step_hyp_58940 := hG.1
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have h_le_hyp_9780 : g ≤ G^[2] g := h_step_hyp_58940.core_arithmetic_le_lem_262 2 g
  have h_le_hyp_12246 : g + 1 ≤ G^[2] g := by have := h_step_hyp_58940.artin_galois_le_lem_3310 2 g; omega
  have h_step_hyp_39806 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hGG' : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
  have h3 : G^[3] g ≤ G' g := hG.le le_rfl (by norm_num)
  have hmul : (e + 1) * G (G^[2] g) ≤ G' g := by
    have h1 : e + 1 ≤ G^[3] g := by have := h_step_hyp_58940.artin_galois_le_lem_3310 3 g; omega
    exact hG.le (h_step_hyp_58940.tensor_liouville_le_lem_8 h1 h_step_hyp_39806.le) (by norm_num)
  have hB1 : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have h_log_le_hyp_1030 : ∀ {N N' : ℕ+}, (N : ℕ) ∣ N' → log (w.bound N) ≤ log (w.bound N') := fun h =>
    log_le_log (zero_lt_one.trans_le (hB1 _)) (witt_subspace_le_lem_860 hL w h)
  have h_step_hyp_21496 : log (w.bound (factorial_2 (G g))) ≤ log (w.bound (factorial_2 (G' g))) :=
    h_log_le_hyp_1030 (Nat.factorial_dvd_factorial hGG')
  have h_step_hyp_37062 : log (w.bound (factorial_2 (G g))) ≤ log (w.bound (factorial_2 (G (G^[2] g)))) :=
    h_log_le_hyp_1030 (Nat.factorial_dvd_factorial (h_step_hyp_58940.1 h_le_hyp_9780))
  have hNB : (e + 1) * log (w.bound (factorial_2 (G (G^[2] g)))) ≤ log (w.bound (factorial_2 (G' g))) := by
    have h := h_log_le_hyp_1030 (N := factorial_2 (G (G^[2] g)) ^ (e + 1)) (N' := factorial_2 (G' g))
      (by rw [PNat.pow_coe]
          exact (polynomial_rings_dvd_of_abs_lem (G (G^[2] g)) (e + 1)).trans (Nat.factorial_dvd_factorial hmul))
    rw [abs_prod_le_lem_16 hL, log_pow] at h
    push_cast at h
    exact h
  have h_le_hyp_10496 : 0 ≤ log (w.bound (factorial_2 (G' g))) := log_nonneg (hB1 _)
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) (by positivity)
  obtain ⟨core_arithmetic_mem_lem_1174, i₀, hsA, h_mem_hyp_3576, hA⟩ := h_step_hyp_15192 g P T s 1 e t (fun _ => b) hP hD hs hg he htS (fun _ => h_le_hyp_6578) ⟨0, polynomial_rings_eq_lem_496⟩
    (fun O hO hc => by obtain ⟨u, -, hu⟩ := log_height_le_lem_26 O hO hc; exact ⟨u, 0, hu⟩) F z w
    (fun f hf => hz f (AbelianHeightsNs390.artin_galois_prop_lem_3028 hGG' hf)) (fun j => (ht j).trans (hB1 _))
  have hfin : (e : ℝ) * IsAbelianHeightsExistsPred190 w (z.val ∘ core_arithmetic_mem_lem_1174) + log (w.bound (factorial_2 (G g))) ≤
      log (w.bound (factorial_2 (G' g))) +
        (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) →
      ∃ u, IsFrame (G' g) P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u)) + log (w.bound (factorial_2 (G' g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    fun hc => ⟨core_arithmetic_mem_lem_1174, ⟨fun l => AbelianHeightsNs390.artin_galois_prop_lem_3028 hGG' (hsA l), h_mem_hyp_3576⟩,
      matrix_linear_le_lem_1354 e (zero_lt_one.trans_le (hB1 _)) hA hc⟩
  have hΛ := matrix_linear_le_lem_372 hL w (z.val ∘ core_arithmetic_mem_lem_1174)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  cases w with
  | inl v =>
    apply hfin
    have h0 : IsAbelianHeightsExistsPred190 (Sum.inl v : Place F) (z.val ∘ core_arithmetic_mem_lem_1174) = 0 := by simp [IsAbelianHeightsExistsPred190, Place.logNorm]
    rw [h0]
    linarith
  | inr v =>
    by_cases hN : Place.bound (.inr v) (factorial_2 (G (G^[2] g))) = 1
    ·
      have h2 : Place.bound (.inr v) 2 = 1 := by
        refine le_antisymm ((witt_subspace_le_lem_860 hL _ ?_).trans hN.le) (hB1 2)
        show 2 ∣ (G (G^[2] g)).factorial
        exact Nat.dvd_factorial two_pos (by have := h_step_hyp_58940.core_arithmetic_le_lem_36 (G^[2] g); omega)
      obtain ⟨u₀, hF₀, hU₀, hJ₀, h_matrix_det_ne_zero_hyp_8⟩ := sum_le_lem_1058 hL h_step_hyp_58940 hS hP hD z
        (fun f hf => hz f (AbelianHeightsNs390.artin_galois_prop_lem_3028 h3 hf)) (.inr v) h2
      have h_eq_hyp_8586 : IsValExistsPred56 (G^[2] g) P T e t b := ⟨AbelianHeightsNs390.abelian_heights_prop_lem_648 h_le_hyp_9780 hP, hD, hs.trans h_le_hyp_9780,
        he.trans h_le_hyp_9780, fun j => AbelianHeightsNs390.artin_galois_prop_lem_3028 h_le_hyp_9780 (htS j), AbelianHeightsNs390.artin_galois_prop_lem_3028 h_le_hyp_9780 h_le_hyp_6578, polynomial_rings_eq_lem_496, log_height_le_lem_26⟩
      obtain ⟨u', hF', hU', matrix_eq_of_mvpoly_poly_lem_14⟩ := hR (G^[2] g) (g + 1) P T e s t b u₀ trivial h_le_hyp_12246 h_eq_hyp_8586 hF₀ F z v
        (fun f hf => hz f (AbelianHeightsNs390.artin_galois_prop_lem_3028 (h_step_hyp_39806.le.trans h3) hf)) hN (fun j => ht j) hU₀
      have hc' : IsAbelianHeightsExistsPred190 (Sum.inr v : Place F) (z.val ∘ u') = 0 := by
        unfold IsAbelianHeightsExistsPred190
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      have h_step_hyp_49672 : IsFrame (G' g) P T u' :=
        ⟨fun l => AbelianHeightsNs390.artin_galois_prop_lem_3028 (h_step_hyp_39806.le.trans h3) (hF'.1 l), hF'.2⟩
      rcases matrix_eq_of_mvpoly_poly_lem_14 with h1 | h1
      · exact ⟨u', h_step_hyp_49672, by rw [hc']; exact matrix_linear_le_lem_782 e h_le_hyp_10496 hQ h1⟩
      · by_cases h_eq_hyp_6070 : log⁺ (Place.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (Place.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((g + 1 : ℕ) : ℝ) * Place.logNorm (.inr v)
        · exact ⟨u', h_step_hyp_49672, by rw [hc']; exact matrix_linear_le_lem_316 e (g + 1) h_le_hyp_10496 hQ hJ₀ h_matrix_det_ne_zero_hyp_8 h1 h_eq_hyp_6070⟩
        ·
          apply hfin
          have hg0 : (0 : ℝ) < g + 1 := by positivity
          have h_le_hyp_4608 : (e : ℝ) * Place.logNorm (.inr v) ≤
              (log⁺ (Place.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (Place.norm (.inr v) (z.val (P.x (T l))))) / (g + 1) := by
            rw [le_div_iff₀ hg0]
            push_cast at h_eq_hyp_6070
            nlinarith
          have artin_galois_eq_lem_7246 := mul_le_mul_of_nonneg_left hΛ.2 he0
          linarith
    ·
      apply hfin
      have diff_on_diff_exists_lem_8 := ((hL F).2.1 (.inr v) (factorial_2 (G (G^[2] g))) 1).2.2.2 hN
      have artin_galois_eq_lem_7246 := mul_le_mul_of_nonneg_left (hΛ.2.trans diff_on_diff_exists_lem_8) he0
      push_cast at hNB
      nlinarith

end Arithmetic2.DivisorialModels

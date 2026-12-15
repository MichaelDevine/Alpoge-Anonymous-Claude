import Proofs.ArtinGalois.SharpFormLogPrimeEq
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Module Height Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)
open Fintype (card)

namespace WittSubspaceNormsNs

section Norms
variable (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

private theorem log_le_lem_1168 (N : ℕ+) : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1

private theorem log_le_lem_1180 (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg (log_le_lem_1168 hL w N)

private theorem log_eq_lem_176 (N M : ℕ+) :
    Real.log (w.bound (N * M)) = Real.log (w.bound N) + Real.log (w.bound M) := by
  rw [((hL F).2.1 w N M).2.1, Real.log_mul (zero_lt_one.trans_le (log_le_lem_1168 hL w N)).ne'
    (zero_lt_one.trans_le (log_le_lem_1168 hL w M)).ne']

private theorem log_eq_lem_230 (N : ℕ+) (k : ℕ) :
    Real.log (w.bound (N ^ k)) = k * Real.log (w.bound N) := by
  induction k with
  | zero =>
    have h := log_eq_lem_176 hL w 1 1
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ k ih =>
    rw [pow_succ, log_eq_lem_176 hL w, ih]
    push_cast
    ring

private theorem witt_subspace_le_lem_860 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (log_le_lem_1168 hL w N)) (log_le_lem_1168 hL w _)

private theorem log_le_lem_296 (N : ℕ+) {S S' : ℕ} (h : S ≤ S') :
    Real.log (w.bound (IsLogPrimeEqPred N S)) ≤ Real.log (w.bound (IsLogPrimeEqPred N S')) := by
  refine Real.log_le_log (zero_lt_one.trans_le (log_le_lem_1168 hL w _)) (witt_subspace_le_lem_860 hL w ?_)
  simp only [IsLogPrimeEqPred, PNat.pow_coe, PNat.mul_coe]
  refine (pow_dvd_pow_of_dvd (mul_dvd_mul_left _ ?_) S).trans (pow_dvd_pow _ h)
  simp only [factorial_2, PNat.mk_coe]
  exact Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h)

private theorem prod_eq_lem_4 {ι : Type} [Fintype ι] (f : ι → F) :
    w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem witt_subspace_le_lem_1100 {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x 1).2.2.1 fun h => hx ((((hL F).1 w x 1).2.2.2.1).1 h.symm)

private theorem fin_place_le_lem_14 {ι : Type} (x : ι → F) : IsAbelianHeightsExistsPred190 w x ≤ w.logNorm := by
  unfold IsAbelianHeightsExistsPred190
  split_ifs
  · exact le_rfl
  · exact ((hL F).2.1 w 1 1).2.2.1

end Norms

private theorem witt_subspace_eq_of_fin_place_lem_28 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F}
    (hy : v y < 1) : v (1 + y) = 1 := by
  have h1 : v 1 = 1 := by rw [FinitePlace.coe_apply]; exact map_one _
  have hn : v (-y) = v y := by
    rw [FinitePlace.coe_apply, FinitePlace.coe_apply]
    exact AbsoluteValue.map_neg _ y
  have hle : v (1 + y) ≤ 1 :=
    (FinitePlace.add_le v 1 y).trans (by rw [h1]; exact max_le le_rfl hy.le)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h2 := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, h1, hn] at h2
  exact absurd (h2.trans_lt (max_lt hlt hy)) (lt_irrefl 1)

private theorem log_sum_ne_zero_lem (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F)
    (N : ℕ+) {n : ℕ} (y : Fin n → F) (hy : ∀ i, w.norm (y i) ≤ w.bound N) (hy0 : ∀ i, y i ≠ 0) :
    ∃ S : Finset (Fin n), (∀ i, (if i ∈ S then 1 + y i else y i) ≠ 0) ∧
      ∑ i, Real.log (w.norm (if i ∈ S then 1 + y i else y i)) +
        IsAbelianHeightsExistsPred190 w (fun i => if i ∈ S then 1 + y i else y i) ≤ (n + 1) * Real.log (w.bound N) := by
  have hB := log_le_lem_1180 hL w N
  by_cases hc : ∃ v : FinitePlace F, w = Sum.inr v ∧ w.bound N = 1
  · obtain ⟨v, rfl, hb1⟩ := hc
    set S : Finset (Fin n) := Finset.univ.filter fun i => v (y i) < 1 with hS
    have matrix_linear_le_lem_796 : ∀ i, v (if i ∈ S then 1 + y i else y i) = 1 := by
      intro i
      by_cases hi : v (y i) < 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [hS] using hi))]
        exact witt_subspace_eq_of_fin_place_lem_28 v hi
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [hS] using hi))]
        have h := hy i
        rw [hb1] at h
        exact le_antisymm h (not_lt.1 hi)
    refine ⟨S, fun i => FinitePlace.pos_iff.1 (by rw [matrix_linear_le_lem_796 i]; exact one_pos), ?_⟩
    have hch : IsAbelianHeightsExistsPred190 (Sum.inr v : Place F) (fun i => if i ∈ S then 1 + y i else y i) = 0 := by
      unfold IsAbelianHeightsExistsPred190
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_exists.2 fun i h => h (matrix_linear_le_lem_796 i)))]
    have hsum :
        ∑ i, Real.log (Place.norm (Sum.inr v : Place F) (if i ∈ S then 1 + y i else y i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [show Place.norm (Sum.inr v : Place F) _ = v _ from rfl, matrix_linear_le_lem_796 i, Real.log_one]
    rw [hsum, hch]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hB
    linarith
  · refine ⟨∅, fun i => by simpa using hy0 i, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hsum : ∑ i, Real.log (w.norm (y i)) ≤ n * Real.log (w.bound N) := by
      calc ∑ i, Real.log (w.norm (y i)) ≤ ∑ _i : Fin n, Real.log (w.bound N) :=
            Finset.sum_le_sum fun i _ => Real.log_le_log (witt_subspace_le_lem_1100 hL w (hy0 i)) (hy i)
        _ = n * Real.log (w.bound N) := by simp
    have hch : IsAbelianHeightsExistsPred190 w (fun i => y i) ≤ Real.log (w.bound N) := by
      by_cases hb1 : w.bound N = 1
      · rcases w with v | v
        · unfold IsAbelianHeightsExistsPred190
          split_ifs
          · exact hB
          · exact hB
        · exact absurd ⟨v, rfl, hb1⟩ hc
      · exact (fin_place_le_lem_14 hL w _).trans (((hL F).2.1 w N 1).2.2.2 hb1)
    linarith

private theorem prod_eq_lem_436 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (hu : ∀ i, u i ≠ 0) :
    abelianHeightsDef_608 D u * ∏ i, u i = matrix_linear_eq_lem_128 D u := by
  have hj : matrix_linear_eq_lem_128 D u = (Matrix.of fun a i => D a (u i)).det := by
    rw [matrix_linear_eq_lem_128, ← Matrix.det_transpose]
    rfl
  have h : (Matrix.of fun a i => D a (u i)) = Matrix.of fun a i => u i * (D a (u i) / u i) := by
    ext a i
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_row u (Matrix.of fun a i => D a (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [hj, h, h', abelianHeightsDef_608, mul_comm]

private theorem witt_subspace_le_lem_396 (a k : ℕ) : 1000 * sumDef_256 a k ≤ sumDef_256 a (k + 1) := by
  rw [polynomial_rings_le_lem_880]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem witt_subspace_prop_lem_548 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.SchemesCurvesNs180 a X L k) (h_lt_hyp_154 : a ≤ L') (hle : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) :
    𝒢.SchemesCurvesNs180 a X L' k' :=
  ⟨h.1, h_lt_hyp_154, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (core_arithmetic_le_lem_6308 (by have := h.2.2.1; omega) le_rfl (polynomial_rings_le_lem_1326 hle) hs)⟩

section ConvexMeasureNs2232
variable (hR : MvpolyPolySumStruct8) {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {a L : ℕ}
include hR

private theorem witt_subspace_prop_lem_490 {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {f : 𝒢.K} (hf : 𝒢.MatrixLinearNs2330 2 L₁ f) :
    𝒢.MatrixLinearNs2330 2 L₂ f :=
  (hR F 𝒢 0 2 L₁).1 2 L₂ f (by norm_num) le_rfl h hf

private theorem witt_subspace_prop_lem_768 (h_le_hyp_4028 : 𝒢.SchemesCurvesNs180 a 2 L 3) {f : 𝒢.K} (hf : 𝒢.MatrixLinearNs2330 2 L f)
    (k : Fin 𝒢.s) : 𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 2) (𝒢.D k f) :=
  (hR F 𝒢 a 2 L).2.2.2.2.2.1 f (𝒢.D k) (𝒢.matrix_linear_prop_lem_1478 (by norm_num) h_le_hyp_4028) hf
    fun i => ((hR F 𝒢 a 2 L).2.1 le_rfl).1.2 k i

private theorem witt_subspace_prop_lem_726 (hsa : 𝒢.s ≤ a) (ha : 0 < a) (h_lt_hyp_154 : a ≤ L) {f g : 𝒢.K}
    (hf : 𝒢.MatrixLinearNs2330 2 L f) (hg : 𝒢.MatrixLinearNs2330 2 L g) : 𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 1) (f * g) :=
  matrix_linear_prop_lem_2382 𝒢 (hR F 𝒢 a 2 L).2.2.2.1 hsa ha h_lt_hyp_154 le_rfl hf hg

omit hR in
private theorem det_prop_of_matrix_lem_26 (h_step_hyp_9506 : IsWittTeichmullerMvpolyEqPred) (h_le_hyp_4028 : 𝒢.SchemesCurvesNs180 a 2 L 3)
    (M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K) (hM : ∀ i j, 𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 2 + sumDef_256 a 1) (M i j)) :
    𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 2) M.det := by
  have c2 : 1000 * sumDef_256 a 2 ≤ sumDef_256 a 3 := witt_subspace_le_lem_396 a 2
  have c1 : 1000 * sumDef_256 a 1 ≤ sumDef_256 a 2 := witt_subspace_le_lem_396 a 1
  have h_lt_hyp_154 := h_le_hyp_4028.2.1
  have h := h_step_hyp_9506 F 𝒢 a 2 (L + sumDef_256 a 2 + sumDef_256 a 1) (witt_subspace_prop_lem_548 h_le_hyp_4028 (by omega) (by omega))
  exact (h.2.1 (Fin 𝒢.s) M (by simpa using h_le_hyp_4028.1) hM).1

private theorem witt_subspace_prop_lem_476 (h_step_hyp_9506 : IsWittTeichmullerMvpolyEqPred) (h_le_hyp_4028 : 𝒢.SchemesCurvesNs180 a 2 L 3) (ha : 0 < a)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.MatrixLinearNs2330 2 L (u i)) :
    𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 2) (abelianHeightsDef_608 𝒢.D u) := by
  have hc := abelian_heights_le_lem_298 a 2
  have h_lt_hyp_154 := h_le_hyp_4028.2.1
  have h := det_prop_of_matrix_lem_26 𝒢 h_step_hyp_9506 h_le_hyp_4028 (Matrix.of fun k i => 𝒢.D k (u i) / u i) fun k i => by
    have hinv := ((hR F 𝒢 a 2 L).2.2.2.2.1 (u i) (𝒢.matrix_linear_prop_lem_1478 (by norm_num) h_le_hyp_4028) (hu i)).2
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact witt_subspace_prop_lem_726 hR 𝒢 h_le_hyp_4028.1 ha (by omega) (witt_subspace_prop_lem_768 hR 𝒢 h_le_hyp_4028 (hu i) k)
      (witt_subspace_prop_lem_490 hR 𝒢 (by omega) hinv)
  exact h

private theorem witt_subspace_prop_lem_270 (h_step_hyp_9506 : IsWittTeichmullerMvpolyEqPred) (h_le_hyp_4028 : 𝒢.SchemesCurvesNs180 a 2 L 3)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.MatrixLinearNs2330 2 L (u i)) :
    𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 2) (matrix_linear_eq_lem_128 𝒢.D u) := by
  have h := det_prop_of_matrix_lem_26 𝒢 h_step_hyp_9506 h_le_hyp_4028 (Matrix.of fun i k => 𝒢.D k (u i)) fun i k =>
    witt_subspace_prop_lem_490 hR 𝒢 (by omega) (witt_subspace_prop_lem_768 hR 𝒢 h_le_hyp_4028 (hu i) k)
  exact h

end ConvexMeasureNs2232

end WittSubspaceNormsNs

open WittSubspaceNormsNs in
theorem witt_subspace_le_lem_1282 : WittSubspaceNormsNs := by
  intro hPL hR h_step_hyp_9506 h_step_hyp_50318 F _ _ 𝒢 a L s t b w N h_le_hyp_4028 ht hb h_step_hyp_57022
  dsimp only
  unfold Germ.IsLogExistsPred50
  have hsa : 𝒢.s ≤ a := h_le_hyp_4028.1
  have h_lt_hyp_154 : a ≤ L := h_le_hyp_4028.2.1
  have c1 : 1000 * sumDef_256 a 1 ≤ sumDef_256 a 2 := witt_subspace_le_lem_396 a 1
  have c2 : 1000 * sumDef_256 a 2 ≤ sumDef_256 a 3 := witt_subspace_le_lem_396 a 2
  have matrix_linear_eq_lem_12938 : 1000 * sumDef_256 a 3 ≤ sumDef_256 a 4 := witt_subspace_le_lem_396 a 3
  have combinatoricsGraphDef_634 : 1000 * sumDef_256 a 4 ≤ sumDef_256 a 5 := witt_subspace_le_lem_396 a 4
  have c0 := abelian_heights_le_lem_298 a 1
  have hc0 : sumDef_256 a 0 = 1 := by simp [sumDef_256]
  have h_step_hyp_42216 : 𝒢.SchemesCurvesNs180 a 2 (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 2 + sumDef_256 a 1) 0 :=
    witt_subspace_prop_lem_548 h_le_hyp_4028 (by omega) (by omega)
  have h_step_hyp_22378 := log_le_lem_296 hPL w N (polynomial_rings_le_lem_1326
    (show L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 4 ≤ L + sumDef_256 a 5 by omega))
  have hN' : Real.log (w.bound (N ^ (𝒢.s + 1) * IsLogPrimeEqPred N (size (L + sumDef_256 a 5)))) =
      (𝒢.s + 1) * Real.log (w.bound N) + Real.log (w.bound (IsLogPrimeEqPred N (size (L + sumDef_256 a 5)))) := by
    rw [log_eq_lem_176 hPL w, log_eq_lem_230 hPL w]
    push_cast
    ring
  have hB := log_le_lem_1180 hPL w N
  have hB' := mul_nonneg (by positivity : (0 : ℝ) ≤ 𝒢.s + 1) hB
  have hΛ := log_le_lem_1168 hPL w
    (IsLogPrimeEqPred N (size (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 4)))
  have htT : ∀ j, 𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 2 + sumDef_256 a 1) (t j) :=
    fun j => witt_subspace_prop_lem_490 hR 𝒢 (by omega) (ht j)
  have h_mvpoly_poly_mem_hyp_4 : b ∈ 𝒢.z.A := hb.1
  have htA : ∀ j, t j ∈ 𝒢.z.A := fun j => (ht j).1
  have val_fld_1682 := (hPL F).1 w
  have h_step_hyp_32686 : w.norm 0 = 0 := ((val_fld_1682 0 0).2.2.2.1).2 rfl
  refine ⟨fun Φ hΦ h_card_hyp_132 h_mem_hyp_4130 h_step_hyp_42310 => ?_, fun h_card_hyp_132 hO => ?_⟩
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at h_card_hyp_132
      omega
    have : Fintype Φ := hΦ.fintype
    have hcard : card (Fin s) + card (Fin 𝒢.s → Φ) ≤ a := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.toFinset_card,
        ← Set.ncard_eq_toFinset_card']
      exact h_card_hyp_132
    have hsize : ∀ j : Fin 𝒢.s → Φ, 𝒢.MatrixLinearNs2330 2 (L + sumDef_256 a 2 + sumDef_256 a 1 + sumDef_256 a 2 + sumDef_256 a 1)
        (b * abelianHeightsDef_608 𝒢.D fun i => (j i : 𝒢.K)) := fun j =>
      witt_subspace_prop_lem_726 hR 𝒢 hsa ha (by omega) (witt_subspace_prop_lem_490 hR 𝒢 (by omega) hb)
        (witt_subspace_prop_lem_476 hR 𝒢 h_step_hyp_9506 h_le_hyp_4028 ha fun i => h_mem_hyp_4130 _ (j i).2)
    obtain ⟨j, hj0, hj⟩ := h_step_hyp_50318 F (Fin s) (Fin 𝒢.s → Φ) 𝒢 a _ t
      (fun j => b * abelianHeightsDef_608 𝒢.D fun i => (j i : 𝒢.K)) h_step_hyp_42216 hcard htT hsize
      (fun O hO => by
        obtain ⟨u, hu, h1⟩ := h_step_hyp_42310 O hO
        exact ⟨fun i => ⟨u i, hu i⟩, h1⟩) w N h_step_hyp_57022
    set u : Fin 𝒢.s → 𝒢.K := fun i => (j i : 𝒢.K) with hu
    have h_mem_hyp_3576 : abelianHeightsDef_608 𝒢.D u ∈ 𝒢.z.A := (witt_subspace_prop_lem_476 hR 𝒢 h_step_hyp_9506 h_le_hyp_4028 ha fun i => h_mem_hyp_4130 _ (j i).2).1
    have h_lt_hyp_1466 : abelianHeightsDef_608 𝒢.D u ≠ 0 := right_ne_zero_of_mul hj0
    rw [artin_galois_mem_lem_24 𝒢.z h_mvpoly_poly_mem_hyp_4 h_mem_hyp_3576, (val_fld_1682 _ _).1] at hj
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val (abelianHeightsDef_608 𝒢.D u)) := by
      by_contra h
      push Not at h
      exact absurd (hj.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have polynomial_rings_eq_lem_496 : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (val_fld_1682 _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have h_lt_hyp_1346 : 0 < w.norm (𝒢.z.val (abelianHeightsDef_608 𝒢.D u)) := lt_of_le_of_ne (val_fld_1682 _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have diff_on_diff_exists_lem_8 := Real.log_le_log one_pos hj
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul polynomial_rings_eq_lem_496.ne' h_lt_hyp_1346.ne']
      at diff_on_diff_exists_lem_8
    refine ⟨u, fun i => (j i).2, h_lt_hyp_1466, ?_⟩
    have hch := fin_place_le_lem_14 hPL w (𝒢.z.val ∘ u)
    rw [hN']
    linarith
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at h_card_hyp_132
      omega
    have hcard : card (Fin s) + card (Fin 𝒢.s → Fin s) ≤ a := by
      simpa [Fintype.card_fun, Fintype.card_fin] using h_card_hyp_132
    obtain ⟨I, hI0, hI⟩ := h_step_hyp_50318 F (Fin s) (Fin 𝒢.s → Fin s) 𝒢 a _ t
      (fun I => b * matrix_linear_eq_lem_128 𝒢.D (t ∘ I)) h_step_hyp_42216 hcard htT
      (fun I => witt_subspace_prop_lem_726 hR 𝒢 hsa ha (by omega) (witt_subspace_prop_lem_490 hR 𝒢 (by omega) hb)
        (witt_subspace_prop_lem_270 hR 𝒢 h_step_hyp_9506 h_le_hyp_4028 fun i => ht (I i))) hO w N h_step_hyp_57022
    set J := matrix_linear_eq_lem_128 𝒢.D (t ∘ I) with matrix_eq_zero_lem_168
    have h_mem_hyp_3576 : J ∈ 𝒢.z.A := (witt_subspace_prop_lem_270 hR 𝒢 h_step_hyp_9506 h_le_hyp_4028 fun i => ht (I i)).1
    have h_lt_hyp_1466 : J ≠ 0 := right_ne_zero_of_mul hI0
    have matrix_linear_exists_lem_1318 : ∀ i, t (I i) ≠ 0 := fun i h0 => h_lt_hyp_1466 (by
      rw [matrix_eq_zero_lem_168, matrix_linear_eq_lem_128]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun k => by simp [h0])
    rw [artin_galois_mem_lem_24 𝒢.z h_mvpoly_poly_mem_hyp_4 h_mem_hyp_3576, (val_fld_1682 _ _).1] at hI
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val J) := by
      by_contra h
      push Not at h
      exact absurd (hI.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have polynomial_rings_eq_lem_496 : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (val_fld_1682 _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have h_lt_hyp_1346 : 0 < w.norm (𝒢.z.val J) := lt_of_le_of_ne (val_fld_1682 _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have diff_on_diff_exists_lem_8 := Real.log_le_log one_pos hI
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul polynomial_rings_eq_lem_496.ne' h_lt_hyp_1346.ne']
      at diff_on_diff_exists_lem_8
    have hzJ : 𝒢.z.val J ≠ 0 := fun h => by rw [h, h_step_hyp_32686] at h_lt_hyp_1346; exact lt_irrefl _ h_lt_hyp_1346
    have h_step_hyp_51096 : abelianHeightsDef_608 𝒢.D (t ∘ I) ∈ 𝒢.z.A :=
      (witt_subspace_prop_lem_476 hR 𝒢 h_step_hyp_9506 h_le_hyp_4028 ha fun i => ht (I i)).1
    have hy0 : ∀ i, 𝒢.z.val (t (I i)) ≠ 0 := by
      have mvpoly_poly_tot_deg_le_lem_206 : 𝒢.z.val J = 𝒢.z.val (abelianHeightsDef_608 𝒢.D (t ∘ I)) * ∏ i, 𝒢.z.val (t (I i)) := by
        rw [matrix_eq_zero_lem_168, ← prod_eq_lem_436 𝒢.D (t ∘ I) matrix_linear_exists_lem_1318,
          artin_galois_mem_lem_24 𝒢.z h_step_hyp_51096 (prod_mem_lem_162 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).1,
          (prod_mem_lem_162 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).2]
        rfl
      rw [mvpoly_poly_tot_deg_le_lem_206] at hzJ
      exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hzJ) i (Finset.mem_univ i)
    obtain ⟨S, hS0, h_step_hyp_6654⟩ := log_sum_ne_zero_lem hPL w N (fun i => 𝒢.z.val (t (I i)))
      (fun i => h_step_hyp_57022 (I i)) hy0
    set u : Fin 𝒢.s → 𝒢.K := fun i => if i ∈ S then 1 + t (I i) else t (I i) with hu
    have h_abs_le_hyp_170 : ∀ i, u i ∈ 𝒢.z.A := fun i => by
      simp only [hu]
      split_ifs
      · exact 𝒢.z.A.add_mem 𝒢.z.A.one_mem (htA _)
      · exact htA _
    have zmodDef_48 : 𝒢.z.val ∘ u =
        fun i => if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)) := by
      funext i
      simp only [Function.comp_apply, hu]
      split_ifs
      · rw [artin_galois_mem_lem_22 𝒢.z 𝒢.z.A.one_mem (htA _), tensor_liouville_eq_zero_lem_2]
      · rfl
    have h_step_hyp_8582 : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => by
      have h := congrFun zmodDef_48 i
      simp only [Function.comp_apply] at h
      rw [h]
      exact hS0 i
    have hu0 : ∀ i, u i ≠ 0 := fun i h0 => h_step_hyp_8582 i (by rw [h0, artin_galois_eq_zero_lem_6])
    have h_step_hyp_5298 : matrix_linear_eq_lem_128 𝒢.D u = J := by
      rw [matrix_eq_zero_lem_168, matrix_linear_eq_lem_128, matrix_linear_eq_lem_128]
      congr 1
      ext i k
      simp only [Matrix.of_apply, hu, Function.comp_apply]
      split_ifs <;> simp
    have h_eq_hyp_322 : abelianHeightsDef_608 𝒢.D u * ∏ i, u i = J := (prod_eq_lem_436 𝒢.D u hu0).trans h_step_hyp_5298
    have h_prod_ne_zero_hyp : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hu0 i
    have h_log_le_hyp_1004 : abelianHeightsDef_608 𝒢.D u ∈ 𝒢.z.A := by
      rw [eq_div_of_mul_eq h_prod_ne_zero_hyp h_eq_hyp_322, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      exact 𝒢.z.A.mul_mem h_mem_hyp_3576 (𝒢.z.A.prod_mem fun i _ => 𝒢.isLocal _ (h_abs_le_hyp_170 i) (h_step_hyp_8582 i))
    have h_log_le_hyp_998 : abelianHeightsDef_608 𝒢.D u ≠ 0 := fun h0 => h_lt_hyp_1466 (by rw [← h_eq_hyp_322, h0, zero_mul])
    have h_step_hyp_5540 : 𝒢.z.val J = 𝒢.z.val (abelianHeightsDef_608 𝒢.D u) * ∏ i, 𝒢.z.val (u i) := by
      rw [← h_eq_hyp_322, artin_galois_mem_lem_24 𝒢.z h_log_le_hyp_1004 (prod_mem_lem_162 𝒢.z Finset.univ _ fun i _ => h_abs_le_hyp_170 i).1,
        (prod_mem_lem_162 𝒢.z Finset.univ _ fun i _ => h_abs_le_hyp_170 i).2]
    have h_log_height_finrank_le_hyp : 𝒢.z.val (abelianHeightsDef_608 𝒢.D u) ≠ 0 := fun h => hzJ (by rw [h_step_hyp_5540, h, zero_mul])
    have h_mem_hyp_1250 : Real.log (w.norm (𝒢.z.val J)) = Real.log (w.norm (𝒢.z.val (abelianHeightsDef_608 𝒢.D u))) +
        ∑ i, Real.log (w.norm (𝒢.z.val (u i))) := by
      rw [h_step_hyp_5540, (val_fld_1682 _ _).1, prod_eq_lem_4 hPL w, Real.log_mul (witt_subspace_le_lem_1100 hPL w h_log_height_finrank_le_hyp).ne'
        (Finset.prod_ne_zero_iff.2 fun i _ => (witt_subspace_le_lem_1100 hPL w (h_step_hyp_8582 i)).ne'),
        Real.log_prod fun i _ => (witt_subspace_le_lem_1100 hPL w (h_step_hyp_8582 i)).ne']
    have hsum : ∑ i, Real.log (w.norm (𝒢.z.val (u i))) =
        ∑ i, Real.log (w.norm (if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)))) :=
      Finset.sum_congr rfl fun i _ => by rw [← Function.comp_apply (f := 𝒢.z.val), zmodDef_48]
    refine ⟨u, fun i => ?_, h_log_le_hyp_998, ?_⟩
    · simp only [hu]
      split_ifs
      · exact Or.inr ⟨I i, rfl⟩
      · exact Or.inl ⟨I i, rfl⟩
    · rw [zmodDef_48, hN']
      linarith

end Arithmetic2.V.SharpForm

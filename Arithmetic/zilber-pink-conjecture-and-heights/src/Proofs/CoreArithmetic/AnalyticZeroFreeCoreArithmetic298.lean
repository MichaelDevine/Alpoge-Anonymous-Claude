module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

open Polynomial in
def coreArithmeticDef_298 {A : MatrixLinearNs110} (q : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub (Fin (r - q)) :=
  CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ q : ℤ[X]) (r - q) r)) G

def convexMeasureDef_810 {A : MatrixLinearNs110} (i : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub Unit :=
  MatrixLinearNs110.IsAbsExistsPred156 (ConvexMeasureNs2026.artinGaloisDef_50 ℤ (r - i) 0) (coreArithmeticDef_298 i G)

variable {A : MatrixLinearNs110}

def wittSubspaceDef_960 (q : ℕ) {r : ℕ} (x : Fin (r - q) → A.M.W) : Fin r → A.M.W :=
  fun j => if h : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

theorem poly_eq_lem_164 (q r : ℕ) (x : Fin (r - q) → A.M.W) :
    PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (ConvexMeasureNs2026.matrixCoeffDef_6 (Polynomial.X ^ q : Polynomial ℤ) (r - q) r)) x = wittSubspaceDef_960 q x := by
  funext j
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12]
  simp only [matrixMatrixDef_262, Matrix.map_apply, ConvexMeasureNs2026.matrixCoeffDef_6, ← pow_add, Polynomial.coeff_X_pow]
  unfold wittSubspaceDef_960
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem convex_measure_eq_lem_4400 {e : ℕ} (he : 0 < e) (x : Fin e → A.M.W) :
    PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (ConvexMeasureNs2026.artinGaloisDef_50 ℤ e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12]
  simp only [matrixMatrixDef_262, Matrix.map_apply, ConvexMeasureNs2026.artinGaloisDef_50]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem core_arithmetic_iff_lem_740 {q r : ℕ} {G : A.M.Sub (Fin r)} {x : Fin (r - q) → A.M.W} :
    x ∈ (coreArithmeticDef_298 q G).1 ↔ wittSubspaceDef_960 q x ∈ G.1 := by
  unfold coreArithmeticDef_298
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, poly_eq_lem_164]

theorem core_arithmetic_iff_lem_968 {i r : ℕ} (hi : i < r) {G : A.M.Sub (Fin r)} {c : Unit → A.M.W} :
    c ∈ (convexMeasureDef_810 i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold convexMeasureDef_810 MatrixLinearNs110.IsAbsExistsPred156
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [core_arithmetic_iff_lem_740] at hx
    refine ⟨wittSubspaceDef_960 i x, hx, fun j hj => ?_, ?_⟩
    · simp [wittSubspaceDef_960, not_le.mpr hj]
    · rw [convex_measure_eq_lem_4400 (by omega)]
      simp [wittSubspaceDef_960]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [core_arithmetic_iff_lem_740]
      convert hg using 1
      funext j
      unfold wittSubspaceDef_960
      split_ifs with h
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [convex_measure_eq_lem_4400 (by omega)]
      funext u
      simpa using hc

def convexMeasureDef_46 (a r : ℕ) (h : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem core_arithmetic_eq_lem_23760 {a r : ℕ} (h : a ≤ r) (i : Fin a) :
    convexMeasureDef_46 a r h (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [convexMeasureDef_46]

theorem core_arithmetic_eq_lem_1144 {a r : ℕ} (h : a ≤ r) (k : Fin (r - a)) :
    convexMeasureDef_46 a r h (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [convexMeasureDef_46]

theorem core_arithmetic_eq_lem_6580 {a r : ℕ} (h : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (convexMeasureDef_46 a r h).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, core_arithmetic_eq_lem_23760]

theorem core_arithmetic_eq_lem_23956 {a r : ℕ} (h : a ≤ r) (G : A.M.Sub (Fin r)) :
    MatrixLinearNs110.flat (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 a r h).symm G) = coreArithmeticDef_298 a G := by
  refine MatrixLinearNs110.MatrixLinearNs2678.submodule_matrix_sum_eq_lem fun x => ?_
  rw [MatrixLinearNs110.MatrixLinearNs2678.matrix_linear_iff_lem_1040, MatrixLinearNs110.MatrixLinearNs2678.matrix_linear_iff_lem_1054, core_arithmetic_iff_lem_740]
  suffices e : (Sum.elim (0 : Fin a → A.M.W) x ∘ (convexMeasureDef_46 a r h).symm) = wittSubspaceDef_960 a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (convexMeasureDef_46 a r h).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [core_arithmetic_eq_lem_23760, wittSubspaceDef_960]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [core_arithmetic_eq_lem_1144, wittSubspaceDef_960]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem core_arithmetic_eq_lem_23806 {a r i : ℕ} (h : a ≤ r) (hi : i < a) (G : A.M.Sub (Fin r)) :
    convexMeasureDef_810 i (MatrixLinearNs110.core_arithmetic_eq_lem_20108 (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 a r h).symm G)) = convexMeasureDef_810 i G := by
  refine MatrixLinearNs110.MatrixLinearNs2678.submodule_matrix_sum_eq_lem fun c => ?_
  rw [core_arithmetic_iff_lem_968 hi, core_arithmetic_iff_lem_968 (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [MatrixLinearNs110.MatrixLinearNs2678.abs_iff_lem_30] at hg
    obtain ⟨z, hz⟩ := hg
    rw [MatrixLinearNs110.MatrixLinearNs2678.matrix_linear_iff_lem_1054] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, core_arithmetic_eq_lem_6580 h j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, core_arithmetic_eq_lem_6580 h ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ convexMeasureDef_46 a r h ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [MatrixLinearNs110.MatrixLinearNs2678.abs_iff_lem_30]
      refine ⟨g ∘ convexMeasureDef_46 a r h ∘ Sum.inr, ?_⟩
      rw [MatrixLinearNs110.MatrixLinearNs2678.matrix_linear_iff_lem_1054]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (convexMeasureDef_46 a r h).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, core_arithmetic_eq_lem_23760]
      exact h0 _ hj
    · simp only [Function.comp_apply, core_arithmetic_eq_lem_23760]
      exact hc

theorem core_arithmetic_eq_lem_8006 {a r j : ℕ} (h : a ≤ r) (hj : j < r - a) (G : A.M.Sub (Fin r)) :
    convexMeasureDef_810 j (coreArithmeticDef_298 a G) = convexMeasureDef_810 (a + j) G := by
  refine MatrixLinearNs110.MatrixLinearNs2678.submodule_matrix_sum_eq_lem fun c => ?_
  rw [core_arithmetic_iff_lem_968 hj, core_arithmetic_iff_lem_968 (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [core_arithmetic_iff_lem_740] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold wittSubspaceDef_960
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold wittSubspaceDef_960
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [core_arithmetic_iff_lem_740]
      convert hg using 1
      funext t
      unfold wittSubspaceDef_960
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem matrix_le_lem_244 (G : A.M.Sub (Fin 1)) : convexMeasureDef_810 0 G = MatrixLinearNs110.combinatoricsGraphDef_24 finOneEquiv G := by
  refine MatrixLinearNs110.MatrixLinearNs2678.submodule_matrix_sum_eq_lem fun c => ?_
  rw [core_arithmetic_iff_lem_968 (by norm_num), MatrixLinearNs110.MatrixLinearNs2678.matrix_linear_iff_lem_1054]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem log_sum_le_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.tau_2 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem log_sum_le_lem_102 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {r : ℕ} {G : A.M.Sub (Fin r)} (hG : A.ConvexMeasureNs104 G) :
    d.deg G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, d.deg (convexMeasureDef_810 i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using d.nonpos G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [matrix_le_lem_244, d.reindex _ _ hG]
  · set a := (r + 1) / 2 with ha
    have matrix_linear_eq_zero_lem_1486 : a ≤ r := by omega
    have polynomial_rings_lt_lem_106 : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : A.ConvexMeasureNs104 (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 a r matrix_linear_eq_zero_lem_1486).symm G) := MatrixLinearNs110.matrix_eq_lem_2464 _ hG
    have IsPolyCoeffNatDegLePred6 : d.deg (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 a r matrix_linear_eq_zero_lem_1486).symm G) = d.deg G := d.reindex _ _ hG
    have h_eq_hyp_4572 := d.cut _ hG'
    have h_eq_hyp_2368 := log_sum_le_of_matrix_lem (A := A) (matrixDef_212 (Fin a) (Fin (r - a))) (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 a r matrix_linear_eq_zero_lem_1486).symm G)
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' matrix_linear_eq_zero_lem_1486]
    rw [core_arithmetic_eq_lem_23956, IsPolyCoeffNatDegLePred6, hcard] at h_eq_hyp_4572
    have h1 := ih a polynomial_rings_lt_lem_106 (G := MatrixLinearNs110.core_arithmetic_eq_lem_20108 (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 a r matrix_linear_eq_zero_lem_1486).symm G))
      (MatrixLinearNs110.matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ (matrixDef_212 (Fin a) (Fin (r - a)))) hG')
    have h2 := ih (r - a) hb1 (G := coreArithmeticDef_298 a G) (MatrixLinearNs110.matrix_eq_lem_860 _ hG)
    have hs1 : ∑ i ∈ Finset.range a, d.deg (convexMeasureDef_810 i (MatrixLinearNs110.core_arithmetic_eq_lem_20108 (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 a r matrix_linear_eq_zero_lem_1486).symm G))) =
        ∑ i ∈ Finset.range a, d.deg (convexMeasureDef_810 i G) :=
      Finset.sum_congr rfl fun i hi => by rw [core_arithmetic_eq_lem_23806 matrix_linear_eq_zero_lem_1486 (Finset.mem_range.1 hi)]
    have det_eq_lem_132 : ∑ j ∈ Finset.range (r - a), d.deg (convexMeasureDef_810 j (coreArithmeticDef_298 a G)) =
        ∑ j ∈ Finset.range (r - a), d.deg (convexMeasureDef_810 (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [core_arithmetic_eq_lem_8006 matrix_linear_eq_zero_lem_1486 (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => d.deg (convexMeasureDef_810 i G)) a (r - a)
    rw [Nat.add_sub_cancel' matrix_linear_eq_zero_lem_1486] at hsplit
    rw [hs1] at h1
    rw [det_eq_lem_132] at h2
    rw [hsplit]
    have h_finrank_le_hyp : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have h_step_hyp_28014 : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_eq_hyp_7126 : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub matrix_linear_eq_zero_lem_1486]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast h_step_hyp_28014
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have matrix_linear_eq_lem_5150 : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [h_finrank_le_hyp]
      push_cast
      rw [h_eq_hyp_7126]
      ring
    linarith

theorem log_sum_le_lem_44 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {r q : ℕ} (hq : q ≤ r) {G : A.M.Sub (Fin r)}
    (hG : A.ConvexMeasureNs104 G) :
    d.deg G - r * (1 + Nat.clog 2 r) * Real.log 2 ≤
      ∑ i ∈ Finset.range q, d.deg (convexMeasureDef_810 i G) + d.deg (coreArithmeticDef_298 q G) := by
  have hG' : A.ConvexMeasureNs104 (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 q r hq).symm G) := MatrixLinearNs110.matrix_eq_lem_2464 _ hG
  have IsPolyCoeffNatDegLePred6 : d.deg (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 q r hq).symm G) = d.deg G := d.reindex _ _ hG
  have h_eq_hyp_4572 := d.cut _ hG'
  have h_eq_hyp_2368 := log_sum_le_of_matrix_lem (A := A) (matrixDef_212 (Fin q) (Fin (r - q))) (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 q r hq).symm G)
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [core_arithmetic_eq_lem_23956, IsPolyCoeffNatDegLePred6, hcard] at h_eq_hyp_4572
  have h1 := log_sum_le_lem_102 d (MatrixLinearNs110.matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ (matrixDef_212 (Fin q) (Fin (r - q)))) hG')
  have hs1 : ∑ i ∈ Finset.range q, d.deg (convexMeasureDef_810 i (MatrixLinearNs110.core_arithmetic_eq_lem_20108 (MatrixLinearNs110.combinatoricsGraphDef_24 (convexMeasureDef_46 q r hq).symm G))) =
      ∑ i ∈ Finset.range q, d.deg (convexMeasureDef_810 i G) :=
    Finset.sum_congr rfl fun i hi => by rw [core_arithmetic_eq_lem_23806 hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_finrank_le_hyp : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have h_deriv_hyp_28 : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr h_finrank_le_hyp h_deriv_hyp_28 (Nat.cast_nonneg _)) hL.le
  have matrix_linear_eq_lem_5150 : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

end AnalyticZeroFree

module
public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Measure.MeasureGaloisNumberFieldEq26
public import Proofs.NumberField.NumberFieldPolyFinset7
public import Proofs.Measure.MeasureGaloisNumberField148
public import Proofs.Measure.MeasureGaloisNumberField129
public import Proofs.Matrix.MatrixDetFinsetIff

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

namespace MeasureGaloisNs94

variable {h} {k : ℕ}

theorem coeff_prod_eq_lem (E : h.AuxNs4061 k) : (aux_sym_3665 E).coeff 0 = ∏ v, E.aux_sym_9587 v 0 1 := by
  simp [aux_sym_3665, aux_sym_3447, aux_sym_10033.polyMatrixDef_9, coeff_zero_prod]

theorem alg_hom_coeff_ne_zero_lem (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) :
    algebraMap (𝓞 L) L ((aux_sym_3665 E).coeff 0) ≠ 0 := by
  rw [coeff_prod_eq_lem, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have aux_sym_6589 := h₀.2 v
  simp only [aux_sym_10033.AuxStruct29.aux_sym_378, mul_zero, mul_one, zero_add] at aux_sym_6589
  rw [E.cast v] at aux_sym_6589
  simpa only [toF, Matrix.map_apply] using aux_sym_6589

theorem aux_eq_zero_lem_337 (E : h.AuxNs4061 k) (b : ℕ) {r m : Fin (aux_sym_8738 k b)} (hrm : r < m) : aux_sym_1749 E b r m = 0 := by
  simp only [aux_sym_1749, coeff_mul_X_pow']
  rw [if_neg (not_le.mpr (Fin.lt_def.mp hrm))]

theorem coeff_eq_lem_39 (E : h.AuxNs4061 k) (b : ℕ) (m : Fin (aux_sym_8738 k b)) :
    aux_sym_1749 E b m m = (aux_sym_3665 E).coeff 0 ^ ((aux_sym_8738 k b - 1 - m) / k) := by
  simp only [aux_sym_1749, coeff_mul_X_pow', le_refl, if_true, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]

theorem matrix_eq_zero_lem_14 (E : h.AuxNs4061 k) (b : ℕ) {r m : Fin (aux_sym_8738 k b)} (hrm : r < m) :
    (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) r m = 0 := by
  simp only [toF, Matrix.map_apply, aux_eq_zero_lem_337 E b hrm, map_zero]

theorem matrix_ne_zero_lem_4 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (b : ℕ) (m : Fin (aux_sym_8738 k b)) :
    (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) m m ≠ 0 := by
  simp only [toF, Matrix.map_apply, coeff_eq_lem_39, map_pow]
  exact pow_ne_zero _ (alg_hom_coeff_ne_zero_lem E h₀)

theorem det_ne_zero_of_matrix_lem_13 {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) : B.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular B (by
    unfold Matrix.IsLowerTriangular Matrix.BlockTriangular
    intro i j hij
    exact hB i j hij)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

theorem eq_of_matrix_lem_728 {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    {y : Fin r → h.W.M.W} {j : Fin r} (hy : ∀ m : Fin r, m < j → y m = 0) :
    aux_sym_4249.aux_sym_47 h.W.M.W B y j = B j j • y j := by
  rw [aux_sym_4249.aux_sym_9294, Finset.sum_eq_single j]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · rw [hy m hlt, _root_.smul_zero]
    · rw [hB j m hgt, _root_.zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem aux_eq_lem_256 {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (A : h.W.M.Sub ι) : AuxStruct26.Sub.map (c • t) A = AuxStruct26.Sub.map t A := by
  apply Subtype.ext
  ext y
  rw [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_sym_206]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, A.1.smul_mem c hx, by rw [aux_sym_4249.aux_eq_lem_12521, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, A.1.smul_mem _ hx, ?_⟩
    rw [aux_sym_4249.aux_eq_lem_12521, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

theorem eq_of_matrix_lem_251 {r : ℕ} (B : Matrix (Fin r) (Fin r) L) (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (G : h.W.M.Sub (Fin r)) (i : ℕ) :
    AuxNs4158.aux_decl_958 h i (AuxStruct26.Sub.aux_sym_254 B G) = AuxNs4158.aux_decl_958 h i G := by
  by_cases hi : i < r
  · apply Subtype.ext
    ext c
    constructor
    · intro hc
      rw [AuxNs4158.MeasureGaloisNs11.aux_iff_lem_1943 hi] at hc
      obtain ⟨y, hy, h0, hyc⟩ := hc
      have key : (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) ∈ (AuxNs4158.aux_decl_958 h i G).1 := by
        rw [AuxNs4158.MeasureGaloisNs11.aux_iff_lem_1943 hi]
        refine ⟨aux_sym_4249.aux_sym_47 h.W.M.W B y, AuxStruct26.Sub.iff_of_matrix_lem.mp hy, fun j hj => ?_, ?_⟩
        · rw [eq_of_matrix_lem_728 hB (fun m hm => h0 m (lt_trans (Fin.lt_def.mp hm) hj)), h0 j hj, _root_.smul_zero]
        · rw [eq_of_matrix_lem_728 hB (fun m hm => h0 m (Fin.lt_def.mp hm)), hyc]
      have e : c = (B ⟨i, hi⟩ ⟨i, hi⟩)⁻¹ • (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) := by
        funext u
        simp [_root_.smul_smul, inv_mul_cancel₀ (hd _)]
      rw [e]
      exact Submodule.smul_mem _ _ key
    · intro hc
      rw [AuxNs4158.MeasureGaloisNs11.aux_iff_lem_1943 hi] at hc
      obtain ⟨g, hg, h0, aux_sym_8786⟩ := hc
      have hg' : g ∈ ((AuxStruct26.Sub.aux_sym_254 B G).map B).1 := by
        rw [aux_sym_4249.aux_sym_10033.AuxNs777.eq_of_matrix_det_lem_43 (det_ne_zero_of_matrix_lem_13 hB hd)]
        exact hg
      obtain ⟨y, hy, hyg⟩ := AuxStruct26.Sub.aux_sym_206.mp hg'
      have hy0 : ∀ n, ∀ j : Fin r, (j : ℕ) = n → n < i → y j = 0 := by
        intro n
        refine Nat.strong_induction_on n ?_
        intro n ih j hjn hn
        have aux_sym_8976 : ∀ m : Fin r, m < j → y m = 0 := fun m hm =>
          ih m (by rw [← hjn]; exact Fin.lt_def.mp hm) m rfl (by have := Fin.lt_def.mp hm; omega)
        have hj := eq_of_matrix_lem_728 hB aux_sym_8976
        rw [hyg, h0 j (by omega)] at hj
        exact (_root_.smul_eq_zero.mp hj.symm).resolve_left (hd j)
      have key : (fun _ : Unit => y ⟨i, hi⟩) ∈ (AuxNs4158.aux_decl_958 h i (AuxStruct26.Sub.aux_sym_254 B G)).1 := by
        rw [AuxNs4158.MeasureGaloisNs11.aux_iff_lem_1943 hi]
        exact ⟨y, hy, fun j hj => hy0 _ j rfl hj, rfl⟩
      have hi' := eq_of_matrix_lem_728 (j := ⟨i, hi⟩) hB (fun m hm => hy0 _ m rfl (Fin.lt_def.mp hm))
      rw [hyg, aux_sym_8786] at hi'
      have e : c = B ⟨i, hi⟩ ⟨i, hi⟩ • (fun _ : Unit => y ⟨i, hi⟩) := by
        funext u
        simpa using hi'
      rw [e]
      exact Submodule.smul_mem _ _ key
  · have e : AuxNs4158.auxDef_1284 h i (AuxStruct26.Sub.aux_sym_254 B G) = AuxNs4158.auxDef_1284 h i G := by
      apply Subtype.ext
      ext x
      have hx : x = 0 := funext fun j => absurd j.isLt (by omega)
      subst hx
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    unfold AuxNs4158.aux_decl_958
    rw [e]

theorem matrix_det_ne_zero_lem_30 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (b : ℕ) :
    (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L).det ≠ 0 :=
  det_ne_zero_of_matrix_lem_13 (fun _ _ hij => matrix_eq_zero_lem_14 E b hij) (matrix_ne_zero_lem_4 E h₀ b)

theorem matrix_alg_hom_eq_of_sum_lem {κ μ ι : Type} [Fintype μ] (A : Matrix κ μ (𝓞 L)) (B : Matrix μ ι (𝓞 L)) (c : 𝓞 L)
    (P : Matrix κ ι (𝓞 L)) (hAB : ∀ i j, ∑ m, A i m * B m j = c * P i j) :
    (toF A * toF B : Matrix κ ι L) = algebraMap (𝓞 L) L c • toF P := by
  ext i j
  show ∑ m, (toF A : Matrix κ μ L) i m * (toF B : Matrix μ ι L) m j = (algebraMap (𝓞 L) L c • toF P) i j
  simp only [toF, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← map_mul, ← hAB i j, map_sum]
  simp only [map_mul]

end MeasureGaloisNs94

theorem matrix_injective_lem_12 {k : ℕ} (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (b : ℕ) :
    Function.Injective (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact MeasureGaloisNs94.matrix_det_ne_zero_lem_30 E h₀ b

theorem aux_eq_lem_6987 {k : ℕ} (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (z : Fin k → h.W.M.F) (b i : ℕ) :
    AuxNs4158.aux_decl_958 h i (auxDef_7742 h E z b) = AuxNs4158.aux_decl_958 h i (aux_sym_9676 h E z b) := by
  unfold auxDef_7742
  exact MeasureGaloisNs94.eq_of_matrix_lem_251 _ (fun _ _ hij => MeasureGaloisNs94.matrix_eq_zero_lem_14 E b hij)
    (MeasureGaloisNs94.matrix_ne_zero_lem_4 E h₀ b) _ i

theorem number_field_matrix_le_lem_3 (k H : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : h.AuxNs4061 k), E.H ≤ H → E.aux_sym_10349 (0, 1) → ∀ b : ℕ,
    ∃ Q : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) (𝓞 L),
      (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) * toF Q = (((aux_sym_3665 E).coeff 0 : 𝓞 L) : L) ^ aux_sym_8738 k b • toF (aux_decl_11 E b) ∧
        ∀ r p, NumberField.house ((Q r p : 𝓞 L) : L) ≤ C ^ aux_sym_8738 k b := by
  obtain ⟨aux_sym_9512, h_step_5067⟩ : ∃ aux_sym_9512 : ℝ, aux_sym_9512 = max 1 (H : ℝ) := ⟨_, rfl⟩
  have h_step_30311 : 1 ≤ aux_sym_9512 := h_step_5067 ▸ le_max_left _ _
  obtain ⟨K, h_step_23840⟩ : ∃ K : ℝ, K = NumberFieldPolyNs10.auxDef_1461 aux_sym_9512 k := ⟨_, rfl⟩
  have hp : 0 ≤ (2 * aux_sym_9512) ^ k := pow_nonneg (by linarith) _
  have hK0 : 0 ≤ K := by
    rw [h_step_23840]
    unfold NumberFieldPolyNs10.auxDef_1461
    exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith) zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) hp))
  refine ⟨max 1 ((2 * aux_sym_9512) ^ k) * max 1 K,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro E h_step_15213 h₀ b
  by_cases aux_sym_8713 : k = 0 ∨ b = 0
  · have he : aux_sym_8738 k b = 0 := by
      rcases aux_sym_8713 with rfl | rfl <;> simp [aux_sym_8738]
    refine ⟨0, ?_, fun r _ => absurd r.isLt (by omega)⟩
    ext r p
    exact absurd r.isLt (by omega)
  push_neg at aux_sym_8713
  obtain ⟨aux_sym_6142, aux_sym_989⟩ := aux_sym_8713
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr aux_sym_6142
  have he1 : 1 ≤ aux_sym_8738 k b :=
    Nat.mul_pos (Nat.mul_pos two_pos (Nat.pos_of_ne_zero aux_sym_6142)) (Nat.pos_of_ne_zero aux_sym_989)
  have aux_sym_7917 : ∀ v i j, NumberFieldPolyNs10.aux_decl_381 (E.aux_sym_9587 v i j) ≤ aux_sym_9512 := fun v i j =>
    (E.bound v i j).trans ((Nat.cast_le.mpr h_step_15213).trans (h_step_5067 ▸ le_max_right _ _))
  have h_step_45036 : aux_sym_3665 E = ∏ v ∈ Finset.univ, (C (E.aux_sym_9587 v 0 0) * X + C (E.aux_sym_9587 v 0 1)) := rfl
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  have hP : aux_sym_3665 E = C ((aux_sym_3665 E).coeff 0) +
      X * ∑ l ∈ Finset.range k, C ((aux_sym_3665 E).coeff (l + 1)) * X ^ l := by
    refine NumberFieldPolyNs10.coeff_sum_eq_of_poly_lem_23 ?_
    have := NumberFieldPolyNs10.poly_card_le_of_finset_lem_4 (Finset.univ : Finset (Fin k)) (fun v => E.aux_sym_9587 v 0 0)
      (fun v => E.aux_sym_9587 v 0 1)
    rw [hcard] at this
    rw [h_step_45036]
    exact this
  have hK : ∀ a' b' : 𝓞 L, NumberFieldPolyNs10.aux_decl_381 a' ≤ aux_sym_9512 → NumberFieldPolyNs10.aux_decl_381 b' ≤ aux_sym_9512 →
      NumberFieldPolyNs10.aux_decl_381 ((aux_sym_3665 E).coeff 0) * NumberFieldPolyNs10.aux_decl_381 a' + NumberFieldPolyNs10.aux_decl_381 b' *
        (NumberFieldPolyNs10.aux_decl_381 ((aux_sym_3665 E).coeff 0) + 1 +
          ∑ l ∈ Finset.range k, NumberFieldPolyNs10.aux_decl_381 ((aux_sym_3665 E).coeff (l + 1))) ≤ K := by
    intro a' b' ha hb
    have := NumberFieldPolyNs10.aux_lem_13978 (Finset.univ : Finset (Fin k)) (fun v => E.aux_sym_9587 v 0 0) (fun v => E.aux_sym_9587 v 0 1)
      (by linarith) (fun v _ => aux_sym_7917 v 0 0) (fun v _ => aux_sym_7917 v 0 1) ha hb
    rw [hcard, ← h_step_23840] at this
    exact this
  have hπ : NumberFieldPolyNs10.aux_decl_381 ((aux_sym_3665 E).coeff 0) ≤ (2 * aux_sym_9512) ^ k := by
    have := NumberFieldPolyNs10.card_coeff_le_of_finset_lem_4 (Finset.univ : Finset (Fin k)) (fun v => E.aux_sym_9587 v 0 0)
      (fun v => E.aux_sym_9587 v 0 1) (by linarith) (fun v _ => aux_sym_7917 v 0 0) (fun v _ => aux_sym_7917 v 0 1) 0
    rw [hcard] at this
    exact this
  have hrep : ∀ p : Fin k × Fin (2 * b), ∃ q : ℕ → 𝓞 L,
      C ((aux_sym_3665 E).coeff 0) ^ (aux_sym_8738 k b - 1) * (aux_sym_3447 E p.1 ^ (p.2 : ℕ) * auxDef_8857 E p.1 ^ (2 * b - 1 - p.2) *
        ∏ v' ∈ Finset.univ.erase p.1, aux_sym_3447 E v' ^ (2 * b)) =
        ∑ m ∈ Finset.range (aux_sym_8738 k b - 1 + 1), C (q m) * NumberFieldPolyNs10.aux_decl_33 (aux_sym_3665 E) k (aux_sym_8738 k b - 1) m ∧
      ∑ m ∈ Finset.range (aux_sym_8738 k b - 1 + 1), NumberFieldPolyNs10.aux_decl_381 (q m) ≤ K ^ (aux_sym_8738 k b - 1) := by
    rintro ⟨v, i⟩
    have hi : (i : ℕ) < 2 * b := i.isLt
    have r1 := (NumberFieldPolyNs10.aux_lem_21447 (P := aux_sym_3665 E) (k := k) ((aux_sym_3665 E).coeff 0)).aux_lem_23060 hk hP
      (E.aux_sym_9587 v 0 0) (E.aux_sym_9587 v 0 1) (hK _ _ (aux_sym_7917 v 0 0) (aux_sym_7917 v 0 1)) (i : ℕ)
    have r2 := r1.aux_lem_23060 hk hP (E.aux_sym_9587 v 1 0) (E.aux_sym_9587 v 1 1) (hK _ _ (aux_sym_7917 v 1 0) (aux_sym_7917 v 1 1))
      (2 * b - 1 - i)
    have aux_sym_1252 := r2.aux_lem_22677 hk hP (Finset.univ.erase v) (fun v' => E.aux_sym_9587 v' 0 0) (fun v' => E.aux_sym_9587 v' 0 1)
      (fun v' _ => hK _ _ (aux_sym_7917 v' 0 0) (aux_sym_7917 v' 0 1)) (2 * b)
    have hce : (Finset.univ.erase v).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), hcard]
    rw [hce] at aux_sym_1252
    have hD : 0 + (i : ℕ) + (2 * b - 1 - i) + (k - 1) * (2 * b) = aux_sym_8738 k b - 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e : 2 * (k' + 1) * b = k' * (2 * b) + 2 * b := by ring
      simp only [aux_sym_8738, Nat.add_sub_cancel, e]
      omega
    rw [hD] at aux_sym_1252
    obtain ⟨q, hq, hqb⟩ := aux_sym_1252
    refine ⟨q, ?_, hqb.trans (le_of_eq ?_)⟩
    · rw [← hq]
      simp only [aux_sym_3447, auxDef_8857, aux_sym_10033.polyMatrixDef_9, one_mul]
    · rw [← hD]
      ring
  choose q hq hqb using hrep
  have key : ∀ (r : Fin (aux_sym_8738 k b)) (p : Fin k × Fin (2 * b)),
      ∑ m : Fin (aux_sym_8738 k b), aux_sym_1749 E b r m * ((aux_sym_3665 E).coeff 0 * q p m) =
        (aux_sym_3665 E).coeff 0 ^ aux_sym_8738 k b * aux_decl_11 E b r p := by
    intro r p
    have h1 := congrArg (fun F => Polynomial.coeff F (r : ℕ)) (hq p)
    simp only [finset_sum_coeff, coeff_C_mul, ← C_pow] at h1
    rw [Nat.sub_add_cancel he1] at h1
    have h2 : ∑ m : Fin (aux_sym_8738 k b), aux_sym_1749 E b r m * ((aux_sym_3665 E).coeff 0 * q p m) =
        (aux_sym_3665 E).coeff 0 * ∑ m ∈ Finset.range (aux_sym_8738 k b),
          q p m * (NumberFieldPolyNs10.aux_decl_33 (aux_sym_3665 E) k (aux_sym_8738 k b - 1) m).coeff r := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m => (aux_sym_3665 E).coeff 0 *
        (q p m * (NumberFieldPolyNs10.aux_decl_33 (aux_sym_3665 E) k (aux_sym_8738 k b - 1) m).coeff r))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [aux_sym_1749, NumberFieldPolyNs10.aux_decl_33]
      ring
    have h3 : (aux_sym_3665 E).coeff 0 ^ aux_sym_8738 k b = (aux_sym_3665 E).coeff 0 * (aux_sym_3665 E).coeff 0 ^ (aux_sym_8738 k b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2, ← h1, h3]
    simp only [aux_decl_11]
    ring
  refine ⟨fun r p => (aux_sym_3665 E).coeff 0 * q p r, ?_, ?_⟩
  · have M := MeasureGaloisNs94.matrix_alg_hom_eq_of_sum_lem (aux_sym_1749 E b) (fun r p => (aux_sym_3665 E).coeff 0 * q p r) _ (aux_decl_11 E b) key
    rw [map_pow] at M
    exact M
  · intro r p
    have aux_sym_1386 : NumberFieldPolyNs10.aux_decl_381 (q p r) ≤ K ^ (aux_sym_8738 k b - 1) :=
      (Finset.single_le_sum (fun m _ => NumberFieldPolyNs10.aux_le_lem_5620 (q p m))
        (Finset.mem_range.mpr (by have := r.isLt; omega))).trans (hqb p)
    have hA : (2 * aux_sym_9512) ^ k ≤ max 1 ((2 * aux_sym_9512) ^ k) := le_max_right _ _
    have hM : K ^ (aux_sym_8738 k b - 1) ≤ max 1 K ^ (aux_sym_8738 k b - 1) := pow_le_pow_left₀ hK0 (le_max_right _ _) _
    have hA1 : max 1 ((2 * aux_sym_9512) ^ k) ≤ max 1 ((2 * aux_sym_9512) ^ k) ^ aux_sym_8738 k b :=
      le_self_pow₀ (le_max_left _ _) (by omega)
    have hM1 : max 1 K ^ (aux_sym_8738 k b - 1) ≤ max 1 K ^ aux_sym_8738 k b := pow_le_pow_right₀ (le_max_left _ _) (by omega)
    have h_step_37854 : 0 ≤ max 1 ((2 * aux_sym_9512) ^ k) ^ aux_sym_8738 k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    have aux_sym_7333 : 0 ≤ max 1 K ^ aux_sym_8738 k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    calc NumberField.house ((((aux_sym_3665 E).coeff 0 * q p r : 𝓞 L)) : L)
        ≤ NumberFieldPolyNs10.aux_decl_381 ((aux_sym_3665 E).coeff 0) * NumberFieldPolyNs10.aux_decl_381 (q p r) := NumberFieldPolyNs10.aux_lem_21163 _ _
      _ ≤ (2 * aux_sym_9512) ^ k * K ^ (aux_sym_8738 k b - 1) := mul_le_mul hπ aux_sym_1386 (NumberFieldPolyNs10.aux_le_lem_5620 _) hp
      _ ≤ max 1 ((2 * aux_sym_9512) ^ k) ^ aux_sym_8738 k b * max 1 K ^ aux_sym_8738 k b :=
          mul_le_mul (hA.trans hA1) (hM.trans hM1) (pow_nonneg hK0 _) h_step_37854
      _ = (max 1 ((2 * aux_sym_9512) ^ k) * max 1 K) ^ aux_sym_8738 k b := (mul_pow _ _ _).symm

theorem eq_of_matrix_lem_229 {k : ℕ} (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (z : Fin k → h.W.M.F) (b : ℕ)
    (Q : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) (𝓞 L)) {c : L} (hc : c ≠ 0)
    (hQ : (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) * toF Q = c • toF (aux_decl_11 E b)) :
    AuxStruct26.Sub.map (toF Q) (aux_decl_228 h z b) = auxDef_7742 h E z b := by
  have aux_sym_6395 := MeasureGaloisNs94.matrix_det_ne_zero_lem_30 E h₀ b
  replace hQ : (toF (aux_sym_1749 E b) * toF Q : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) = c • toF (aux_decl_11 E b) := hQ
  unfold auxDef_7742
  rw [aux_eq_lem_3552, aux_sym_4249.aux_sym_10033.AuxNs777.eq_of_matrix_det_lem_10 aux_sym_6395, AuxStruct26.Sub.aux_eq_lem_195]
  have hPb : (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) =
      c⁻¹ • (toF (aux_sym_1749 E b) * toF Q : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) := by
    have := congrArg (fun M => c⁻¹ • M) hQ
    simp only [_root_.smul_smul, inv_mul_cancel₀ hc, _root_.one_smul] at this
    exact this.symm
  rw [hPb, Matrix.mul_smul, MeasureGaloisNs94.aux_eq_lem_256 (inv_ne_zero hc)]
  congr 1
  exact (Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr aux_sym_6395)).symm

end aux_sym_10207.AuxNs214.aux_sym_7961

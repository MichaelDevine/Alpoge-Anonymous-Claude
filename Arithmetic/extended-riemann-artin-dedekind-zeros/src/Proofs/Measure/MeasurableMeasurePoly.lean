module

public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasurableMeasureZmod27

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def aux_decl_286 (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : ℝ≥0 := U.indicator (fun μ => (min (a : ℝ) (e' * μ)).toNNReal) μ

def aux_sym_10145 (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b : ℕ → ℝ → ℝ≥0) : aux_decl_584 r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * aux_decl_286 a U e' μ * b j μ

def nnrealDef_165 (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b c : ℕ → ℝ → ℝ≥0) : aux_decl_584 r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a - aux_decl_286 a U e' μ) * b j μ + a * c j μ

end aux_sym_10207.AuxNs4689

namespace aux_sym_10207.AuxNs4689.MeasurableMeasureNs109

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem le_of_nnreal_lem_164 (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : aux_decl_286 a U e' μ ≤ a := by
  classical
  unfold aux_decl_286
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_iff_le_coe.2 (min_le_left _ _)
  · simp [Set.indicator_apply, hμ]

theorem le_of_nnreal_lem_38 (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : aux_decl_286 a U e' μ ≤ ((e' : ℝ) * μ).toNNReal := by
  classical
  unfold aux_decl_286
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_toNNReal (min_le_right _ _)
  · simp [Set.indicator_apply, hμ]

theorem measurable_of_nnreal_lem_11 (a : ℝ≥0) {U : Set ℝ} (hU : MeasurableSet U) (e' : ℕ) : Measurable (aux_decl_286 a U e') := by
  unfold aux_decl_286
  exact (Measurable.real_toNNReal (measurable_const.min (measurable_const.mul measurable_id))).indicator hU

theorem of_measurable_lem_47 (L : NnrealStruct2 p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    auxDef_3059 n (aux_sym_10145 r L.a U e' L.b) := by
  intro i
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_const.mul (measurable_of_nnreal_lem_11 L.a hU e')).mul (L.fld_371.1 j)
  · simp only [aux_sym_10145]
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * aux_decl_286 L.a U e' μ * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) (le_of_nnreal_lem_164 _ _ _ _)) (L.fld_1478 j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [aux_sym_10145]
    exact mul_le_mul' le_rfl (L.fld_371.2.2.1 j μ)
  · funext μ
    simp [aux_sym_10145, L.fld_371.2.2.2 j (L.fld_2396.trans hj)]

theorem of_measurable_lem_53 (L : NnrealStruct2 p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    auxDef_3059 n (nnrealDef_165 r L.a U e' L.b L.c) := by
  intro i
  obtain ⟨aux_sym_7990, hBc⟩ := L.fld_1563.2.1
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a + L.a * aux_sym_7990, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact ((measurable_const.mul (measurable_const.sub (measurable_of_nnreal_lem_11 L.a hU e'))).mul
      (L.fld_371.1 j)).add (measurable_const.mul (L.fld_1563.1 j))
  · simp only [nnrealDef_165]
    refine add_le_add ?_ (mul_le_mul' le_rfl (hBc j μ))
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a - aux_decl_286 L.a U e' μ) * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) tsub_le_self) (L.fld_1478 j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [nnrealDef_165]
    exact add_le_add (mul_le_mul' le_rfl (L.fld_371.2.2.1 j μ)) (mul_le_mul' le_rfl (L.fld_1563.2.2.1 j μ))
  · funext μ
    simp [nnrealDef_165, L.fld_371.2.2.2 j (L.fld_2396.trans hj), L.fld_1563.2.2.2 j (L.fld_2396.trans hj)]

theorem aux_eq_lem_12674 (r : ℕ) (i : Fin r) : aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ = aux_sym_10207.AuxNs829.aux_sym_7793 r i.castSucc - 1 := by
  simp only [aux_sym_10207.AuxNs829.aux_sym_7793, Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

end aux_sym_10207.AuxNs4689.MeasurableMeasureNs109

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem aux_eq_zero_lem_1337 (L : NnrealStruct2 p n) {B : Set ℝ} (hB : measurableDef L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (e' : ℕ) :
    auxDef_3059 n (aux_sym_10145 r L.a (auxDef_12375 L.a B e) e' L.b) ∧ auxDef_3059 n (nnrealDef_165 r L.a (auxDef_12375 L.a B e) e' L.b L.c) ∧
      AuxNs3837 p (aux_sym_10145 r L.a (auxDef_12375 L.a B e) e' L.b) ∧ AuxNs3837 p (nnrealDef_165 r L.a (auxDef_12375 L.a B e) e' L.b L.c) ∧
      (aux_sym_10145 r L.a (auxDef_12375 L.a B e) e' L.b + nnrealDef_165 r L.a (auxDef_12375 L.a B e) e' L.b L.c = L.a • nnrealDef_146 r L.b L.c) ∧
      (e' = 0 → aux_sym_10145 r L.a (auxDef_12375 L.a B e) e' L.b = 0) ∧
      (∀ (i : Fin r) (j : ℕ), ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p,
        aux_sym_10145 r L.a (auxDef_12375 L.a B e) e' L.b i.castSucc j μ ≤
          aux_sym_10145 r L.a (auxDef_12375 L.a B e) e' L.b i.succ j μ + ((e' : ℝ) * μ).toNNReal) ∧
      auxDef_13596 p (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) := by
  classical
  have hU : MeasurableSet (auxDef_12375 L.a B e) := AuxNs2358.measurable_lem_78 _ hB.1 e
  refine ⟨MeasurableMeasureNs109.of_measurable_lem_47 L hU r e', MeasurableMeasureNs109.of_measurable_lem_53 L hU r e', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j μ _
    simp only [aux_sym_10145]
    refine mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl
    simp [Fin.val_succ]
  · intro i j μ _
    simp only [nnrealDef_165]
    refine add_le_add (mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl) le_rfl
    simp [Fin.val_succ]
  · funext i j μ
    have h := add_tsub_cancel_of_le (MeasurableMeasureNs109.le_of_nnreal_lem_164 L.a (auxDef_12375 L.a B e) e' μ)
    simp only [aux_sym_10145, nnrealDef_165, nnrealDef_146, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (aux_decl_286 L.a (auxDef_12375 L.a B e) e' μ + (L.a - aux_decl_286 L.a (auxDef_12375 L.a B e) e' μ)) *
          L.b j μ + L.a * L.c j μ := by ring
      _ = _ := by rw [h]; ring
  · rintro rfl
    funext i j μ
    simp [aux_sym_10145, aux_decl_286, Set.indicator_apply, min_eq_right L.a.coe_nonneg]
  · intro i j μ _
    simp only [aux_sym_10145]
    have hi : r - (i.castSucc : ℕ) = r - (i.succ : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, add_le_add_iff_left]
    calc aux_decl_286 L.a (auxDef_12375 L.a B e) e' μ * L.b j μ ≤ aux_decl_286 L.a (auxDef_12375 L.a B e) e' μ * 1 :=
          mul_le_mul' le_rfl (L.fld_1478 j μ)
      _ = aux_decl_286 L.a (auxDef_12375 L.a B e) e' μ := mul_one _
      _ ≤ _ := MeasurableMeasureNs109.le_of_nnreal_lem_38 _ _ _ _
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · by_cases hμ : μ ∈ auxDef_12375 (L.a : ℝ) B e
      · by_cases hj : j < L.aux_sym_7644
        · simp only [nnrealIndicatorDef_2, Set.indicator_apply, if_pos hμ, if_pos hj]
          refine Real.toNNReal_le_toNNReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)))
          rw [MeasurableMeasureNs109.aux_eq_lem_12674]
          linarith
        · simp [nnrealIndicatorDef_2, Set.indicator_apply, hμ, hj]
      · simp [nnrealIndicatorDef_2, Set.indicator_apply, hμ]
    · by_cases hμ : μ ∈ auxDef_12375 (L.a : ℝ) B e
      · by_cases hj1 : j + 1 < L.aux_sym_7644
        · have hj : j < L.aux_sym_7644 := by omega
          simp only [nnrealIndicatorDef_2, Set.indicator_apply, if_pos hμ, if_pos hj, if_pos hj1]
          apply Real.toNNReal_le_toNNReal
          have hB' : μ ∈ B := hμ.1.1
          have hhi : μ ∉ auxDef_1974 (L.a    : ℝ) := hμ.1.2
          have hb1 : L.b j μ = 1 :=      by rw [hB.2 j μ hhi, if_pos ⟨hj, hB'⟩]
          have h_step_43154 := L.fld_2702 j μ
          rw [hb1] at h_step_43154
          have hc : (1 : ℝ) + (L.c (j    + 1) μ : ℝ) ≤ (L.c j μ : ℝ) := by exact_mod_cast h_step_43154
          have hlt : μ < 0.76 * (L.a     : ℝ) := by
            simp only [auxDef_1974, Set.mem_setOf_eq, not_le] at hhi
            exact hhi
          have ha : (0 : ℝ) < L.a :=     L.a_pos
          have hg : aux_sym_8722 (L.a : ℝ) e μ ≤ 3 * L.a := by
            refine max_le (by positivity) ?_
            have := abs_nonneg ((L.a     : ℝ) - e * μ)
            linarith
          rw [MeasurableMeasureNs109.aux_eq_lem_12674]
          nlinarith
        · simp [nnrealIndicatorDef_2, Set.indicator_apply, hμ, hj1]
      · simp [nnrealIndicatorDef_2, Set.indicator_apply, hμ]

end aux_sym_10207.AuxNs4689

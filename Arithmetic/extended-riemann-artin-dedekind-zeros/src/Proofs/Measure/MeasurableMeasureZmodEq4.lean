module

public import Proofs.Measure.MeasureIntegralZmod9
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureIntegrable66

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.MeasurableMeasureNs56

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

open Classical in
theorem card_eq_lem_126 (hp : 3 < p) :
    ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))).card = 3 := by
  have key : ∀ k l : ℕ, k < p → l < p → k ≠ l → (k : ZMod p) ≠ (l : ZMod p) := by
    intro k l hk hl aux_sym_8910 h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h
    exact aux_sym_8910 h
  have h12 : (1 : ZMod p) ≠ 2 := by exact_mod_cast key 1 2 (by omega) (by omega) (by omega)
  have h13 : (1 : ZMod p) ≠ 3 := by exact_mod_cast key 1 3 (by omega) (by omega) (by omega)
  have h23 : (2 : ZMod p) ≠ 3 := by exact_mod_cast key 2 3 (by omega) (by omega) (by omega)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

theorem aux_lem_27685 {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {μ : ℝ} (h1 : (a : ℝ) ≤ μ) (h2 : μ ≤ 1.4 * a)
    (i : Fin (r + 1)) :
    0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i ∧
      (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i ≤ r := by
  have ha' : (0 : ℝ) < a := ha
  have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at h2; linarith
  have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have aux_sym_8999 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have aux_sym_9449 : 0 ≤ 1 - 2 * μ / (3 * a) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have aux_sym_799 : 1 - 2 * μ / (3 * a) ≤ 1 := by
    have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
    linarith
  set t := 1 - 2 * μ / (3 * a)
  unfold aux_sym_10207.AuxNs829.aux_sym_7793
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 aux_sym_799) hr0, mul_nonneg aux_sym_9449 (sub_nonneg.2 hi)]
  · nlinarith [mul_nonneg (sub_nonneg.2 aux_sym_799) hr0, mul_nonneg aux_sym_9449 aux_sym_8999]

theorem of_nnreal_lem_129 {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 n b)
    (hc : aux_sym_9833.AuxNs5949 n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ aux_decl_165 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (aux_sym_7733 : aux_decl_584 r)
    (h_step_7753 : ∀ i j μ, aux_sym_7733 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal * b j μ) :
    auxDef_3059 n ((3 * a) • aux_sym_7733) := by
  intro i
  have hX : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal := by
    fun_prop
  obtain ⟨aux_sym_7990, hBc⟩ := hc.2.1
  refine ⟨fun m => ?_, ⟨3 * a * (aux_sym_7990 + r), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have e : ((3 * a) • aux_sym_7733) i m =
        fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal * b m μ) := by
      funext μ; simp [h_step_7753]
    rw [e]
    exact ((hc.1 m).add (hX.mul (hb.1 m))).const_mul _
  · simp only [Pi.smul_apply, smul_eq_mul, h_step_7753]
    gcongr
    · exact hBc m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · obtain ⟨-, hμ1, h_step_55639⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        obtain ⟨hx0, hxr⟩ := aux_lem_27685 ha hμ1 h_step_55639 i
        rw [h1, mul_one, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]
        simpa using hxr
  · simp only [Pi.smul_apply, smul_eq_mul, h_step_7753]
    gcongr
    · exact hc.2.2.1 m μ
    · exact hb.2.2.1 m μ
  · funext μ
    simp [h_step_7753, hc.2.2.2 m hm, hb.2.2.2 m hm]

open Classical in
theorem aux_lem_26130 (hp : 3 < p) {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ aux_decl_165 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (aux_sym_7733 : aux_decl_584 r)
    (h_step_7753 : ∀ i j μ, aux_sym_7733 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal * b j μ)
    (j : ℕ) (μ : ℝ) :
    ∑ i : Fin (r + 1), ((aux_sym_9833.Cone.zmodNnrealFinsetDef_25
        ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p)))
        (fun _ => a • b) j μ : ℝ) * aux_sym_7793 r i +
      ∑ v ∈ ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))),
        (((a • c) j μ : ℝ≥0) + r * ((a • b) j μ : ℝ≥0) / 2 : ℝ)) ^ 2 =
      ∑ i : Fin (r + 1), ((((3 * a) • aux_sym_7733) i j μ : ℝ≥0) : ℝ) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) :=
    {OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} with hN
  have hcard : N.card = 3 := card_eq_lem_126 hp
  have ha' : (0 : ℝ) < a := ha
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, hcard]
  rcases hb01 j μ with h0 | h1
  · have hle := aux_sym_9833.Cone.MeasurableMeasureNs26.sum_le_of_zmod_nnreal_lem_9 (N := N) (fun _ => a • b) j μ
    have hg : (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => a • b) j μ : ℝ) = 0 := by
      refine le_antisymm ?_ (NNReal.coe_nonneg _)
      simpa [h0] using hle
    rw [hg]
    simp [h_step_7753, h0]
    ring
  · obtain ⟨-, hμ1, h_step_55639⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
    have hμ0 : 0 < μ := lt_of_lt_of_le ha' hμ1
    have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at h_step_55639; linarith
    have hq : ((a / μ.toNNReal : ℝ≥0) : ℝ) = a / μ := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    have aux_sym_8526 : aux_sym_9833.AuxNs257.zmodNnrealFinsetDef_10 N (fun _ => a / μ.toNNReal) = 3 * a / μ - 2 := by
      unfold aux_sym_9833.AuxNs257.zmodNnrealFinsetDef_10
      rw [Finset.sum_const, hcard, hq, min_eq_left ((div_le_one hμ0).2 hμ1)]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hpos : 0 < aux_sym_9833.AuxNs257.zmodNnrealFinsetDef_10 N (fun _ => a / μ.toNNReal) := by
      rw [aux_sym_8526, sub_pos, lt_div_iff₀ hμ0]; linarith
    have e : aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => a • b) j μ = μ.toNNReal * aux_sym_3839 N (fun _ => a / μ.toNNReal) := by
      simp only [aux_sym_9833.Cone.zmodNnrealFinsetDef_25, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    have hg : (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun _ => a • b) j μ : ℝ) = 3 * a - 2 * μ := by
      rw [e, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le, (aux_sym_9833.AuxNs257.aux_eq_lem_6415 N _ hpos).1, aux_sym_8526]
      field_simp
    obtain ⟨hx0, -⟩ := aux_lem_27685 ha hμ1 h_step_55639 i
    rw [hg]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add, h_step_7753, h1, mul_one,
      Real.coe_toNNReal _ hx0, nsmul_eq_mul, Nat.cast_ofNat, NNReal.coe_one, NNReal.coe_ofNat]
    congr 1
    field_simp
    ring

open Classical in
theorem finset_sum_le_of_zmod_lem_7 (S : aux_sym_10109 D) {n r : ℕ} (hp : 3 < p) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 Z) {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 n b) (hc : aux_sym_9833.AuxNs5949 n c)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ aux_decl_165 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (aux_sym_7733 : aux_decl_584 r)
    (h_step_7753 : ∀ i j μ, aux_sym_7733 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal * b j μ)
    (s : ℤ) :
    ∑ j ∈ Finset.range n, integralZmodPrimeDef_2 p r {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun _ => a • b) (fun _ => a • c) j ≤ aux_sym_2804 (zmodDef_34 S n ((3 * a) • aux_sym_7733) Z s) ^ 2 := by
  have hT : auxDef_3059 n ((3 * a) • aux_sym_7733) := of_nnreal_lem_129 ha hb hc hb01 hbs aux_sym_7733 h_step_7753
  have hip := aux_eq_lem_2989 S hT hT aux_sym_5944 (some s)
  have hx : aux_sym_6129 (zmodDef_159 S n ((3 * a) • aux_sym_7733) Z (some s)) (zmodDef_159 S n ((3 * a) • aux_sym_7733) Z (some s)) =
      aux_sym_2804 (zmodDef_34 S n ((3 * a) • aux_sym_7733) Z s) ^ 2 := by
    simp [aux_sym_6129, zmodDef_159]
  rw [← hx, hip, primeSumDef]
  simp only [aux_sym_9833.Cone.aux_decl_156, aux_sym_9833.Cone.MeasurableMeasureNs26.integral_eq_of_nnreal_lem_3]
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [← integral_finset_sum]
  · refine setIntegral_congr_fun aux_sym_9833.Cone.MeasurableMeasureNs26.measurable_lem_7 fun μ _ => ?_
    exact aux_lem_26130 hp ha hb01 hbs aux_sym_7733 h_step_7753 j μ
  · intro i _
    obtain ⟨B, hB⟩ := (hT i).2.1
    refine aux_sym_9833.Cone.MeasurableMeasureNs26.integrable_lem_24
      (((hT i).1 j).coe_nnreal_real.pow_const 2) ((B : ℝ) ^ 2) fun μ _ => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2

end aux_sym_10207.AuxNs214.MeasurableMeasureNs56

module
public import Proofs.Measure.MeasurableMeasureZmod60
public import Proofs.Measure.MeasurableMeasureZmodEq17

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {m : ℕ}

theorem of_measurable_nnreal_lem_9 {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0}
    (hB : ∀ μ, γ μ ≤ B) : AuxNs5949 n (auxDef_5939 j γ) := by
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold auxDef_5939; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold auxDef_5939; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold auxDef_5939; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold auxDef_5939; funext μ; simp [show ¬ i < j by omega]

theorem of_nnreal_lem_294 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · rw [Pi.smul_apply, hz i hi, _root_.smul_zero]

theorem of_zmod_lem_76 {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) (h_step_3053 : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l)
    (hm : m < n) {w : aux_sym_1797 → ZMod (p ^ n)} (hw : AuxNs2909 w) :
    zmodPrimeNnrealDef_6 S n (auxDef_5939 (m + 1) ((lo η l).toNNReal • aux_sym_6937 η l)) w =
      (lo η l).toNNReal • L.G (m + 1) (aux_sym_27 p (m + 1) ∘ w) := by
  obtain ⟨hmeas, aux_sym_7917, h_step_17180⟩ := measurable_eq_zero_lem h_step_3053
  rw [eq_of_measurable_nnreal_lem_4 S hmeas ⟨_, aux_sym_7917⟩ hm hw, eq_of_nnreal_lem_292 h_step_17180, S.aux_eq_lem_8545 (aux_lem_17675 h_step_3053) _ hm hw]
  congr 1
  show S.Z (aux_sym_6937 η l) (m + 1) (aux_sym_27 p (m + 1) ∘ w) = _
  rw [S.link η l h h_step_3053 L (m + 1) _ (AuxNs4037.aux_lem_6633 hm hw)]

theorem of_zmod_lem_209 {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) (h_step_3053 : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l)
    (hm : m < n) {w : aux_sym_1797 → ZMod (p ^ n)} (hw : AuxNs2909 w) :
    zmodPrimeNnrealDef_6 S n (auxDef_5939 m ((lo η l).toNNReal • aux_sym_6937 η l)) w =
      (lo η l).toNNReal • (L.G m).up (m + 1) (aux_sym_27 p (m + 1) ∘ w) := by
  obtain ⟨hmeas, aux_sym_7917, h_step_17180⟩ := measurable_eq_zero_lem h_step_3053
  rw [eq_of_measurable_nnreal_lem_4 S hmeas ⟨_, aux_sym_7917⟩ hm.le hw, eq_of_nnreal_lem_292 h_step_17180, S.aux_eq_lem_8545 (aux_lem_17675 h_step_3053) _ hm.le hw]
  congr 1
  show S.Z (aux_sym_6937 η l) m (aux_sym_27 p m ∘ w) = L.G m (aux_sym_27 p m ∘ (aux_sym_27 p (m + 1) ∘ w))
  rw [S.link η l h h_step_3053 L m _ (AuxNs4037.aux_lem_6633 hm.le hw)]
  congr 1
  funext ω
  exact (aux_sym_7056 (Nat.le_succ m) hm _).symm

theorem of_zmod_nnreal_lem_9 {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) (h_step_3053 : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l)
    (hm : m < n) {w : aux_sym_1797 → ZMod (p ^ n)} (hw : AuxNs2909 w) (ε ε' : ℝ≥0) :
    zmodPrimeNnrealDef_6 S n (ε • auxDef_5939 m ((lo η l).toNNReal • aux_sym_6937 η l) + ε' • auxDef_5939 (m + 1) ((lo η l).toNNReal • aux_sym_6937 η l)) w =
      (lo η l).toNNReal • (ε • (L.G m).up (m + 1) (aux_sym_27 p (m + 1) ∘ w) ⊞₂ ε' • L.G (m + 1) (aux_sym_27 p (m + 1) ∘ w)) := by
  obtain ⟨hmeas, aux_sym_7917, -⟩ := measurable_eq_zero_lem h_step_3053
  have hb := of_measurable_nnreal_lem_9 (n := n) hm.le hmeas aux_sym_7917
  have hb' := of_measurable_nnreal_lem_9 (n := n) (j := m + 1) hm hmeas aux_sym_7917
  rw [aux_eq_lem_14879 S (of_nnreal_lem_294 hb ε) (of_nnreal_lem_294 hb' ε') hw, aux_lem_17964 S hb ε hw, aux_lem_17964 S hb' ε' hw,
    of_zmod_lem_209 S h h_step_3053 L hm hw, of_zmod_lem_76 S h h_step_3053 L hm hw, aux_sym_7451, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_comm ε, mul_comm ε']

theorem dist_nnreal_le_of_zmod_lem_8 {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) (h_step_3053 : aux_sym_3054 η l ⊆ aux_decl_165 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (aux_sym_312 p N (zmodNnrealDef_5 S n m ((lo η l).toNNReal • aux_sym_6937 η l) E₁ E₂) s)
        ((N.card : ℝ≥0) • zmodNnrealDef_23 S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • aux_sym_6937 η l) E₁ E₂ s) ≤
      lo η l * (η * √(2 * aux_sym_197 η)) := by
  obtain ⟨L⟩ := aux_lem_16527 (D := D) h
  obtain ⟨O, aux_sym_9303, -, -⟩ := L.step m
  have h_step_42058 : AuxNs2909 (aux_sym_352 (aux_sym_27 p (m + 1) ∘ E₁) (aux_sym_27 p (m + 1) ∘ E₂)) := AuxNs4037.aux_lem_10117 hm hm hE
  have hlo : 0 < lo η l := by
    unfold lo
    have := h.aux_decl_269; have := h.aux_sym_2271
    nlinarith
  have aux_sym_4200 : 2 * Real.exp (aux_sym_197 η) ≤ (N.card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    have h0 := h.aux_sym_5940
    have h4 := h.aux_sym_2271
    have hpos : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) (by linarith)
    have hle : (1 + η / 2) / (1 - η / 4) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold aux_sym_197
    rw [Real.exp_log hpos, NNReal.coe_one, mul_one]
    linarith
  have key := AuxNs5555.Lift.nnreal_of_exp_card_lem h (L.good m) h_step_42058 N aux_sym_9303 (α := 1) le_rfl aux_sym_4200 s
  have h_step_3251 : dist (((N.card : ℝ≥0) * (lo η l).toNNReal)⁻¹ • aux_sym_312 p N (fun v => (lo η l).toNNReal •
        aux_sym_5829 (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) ((L.G m).up (m + 1))
          (aux_sym_27 p (m + 1) ∘ E₁) (aux_sym_27 p (m + 1) ∘ E₂) v) s)
        (aux_sym_5829 (fun E => (1 - (1 - (N.card : ℝ≥0)⁻¹)) • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (aux_sym_27 p (m + 1) ∘ E₁) (aux_sym_27 p (m + 1) ∘ E₂) s) ≤ η * √(2 * aux_sym_197 η) / N.card := key.2.2
  have aux_sym_4939 : (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) = L.G (m + 1) := by
    funext E
    simp [aux_sym_10020.zero_smul']
  rw [aux_sym_4939] at h_step_3251
  have aux_sym_3785 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [tsub_tsub_cancel_of_le aux_sym_3785] at h_step_3251
  have aux_sym_9320 : zmodNnrealDef_5 S n m ((lo η l).toNNReal • aux_sym_6937 η l) E₁ E₂ = fun v => (lo η l).toNNReal •
      aux_sym_5829 (L.G (m + 1)) ((L.G m).up (m + 1)) (aux_sym_27 p (m + 1) ∘ E₁) (aux_sym_27 p (m + 1) ∘ E₂) v := by
    funext v
    exact of_zmod_lem_7 S h h_step_3053 L hm hE v
  have hU := (aux_lem_14401 (p := p) hE s).1
  have h_step_431 : zmodNnrealDef_23 S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • aux_sym_6937 η l) E₁ E₂ s =
      (lo η l).toNNReal • aux_sym_5829 (fun E => (N.card : ℝ≥0)⁻¹ • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (aux_sym_27 p (m + 1) ∘ E₁) (aux_sym_27 p (m + 1) ∘ E₂) s := by
    unfold zmodNnrealDef_23 zmodNnrealDef_14 aux_sym_5829
    rw [of_zmod_nnreal_lem_9 S h h_step_3053 L hm (AuxNs2909.aux_decl_90 hU), of_zmod_nnreal_lem_9 S h h_step_3053 L hm (AuxNs2909.snd hU), ← aux_sym_7451,
      eq_of_zmod_lem_217 hm, eq_of_zmod_lem_22]
  rw [aux_sym_9320, h_step_431, smul_smul]
  set X := aux_sym_312 p N (fun v => (lo η l).toNNReal •
    aux_sym_5829 (L.G (m + 1)) ((L.G m).up (m + 1)) (aux_sym_27 p (m + 1) ∘ E₁) (aux_sym_27 p (m + 1) ∘ E₂) v) s
  set c : ℝ≥0 := (N.card : ℝ≥0) * (lo η l).toNNReal with hc
  have hcpos : 0 < c := mul_pos (by exact_mod_cast (by omega : 0 < N.card)) (Real.toNNReal_pos.mpr hlo)
  have hX : X = c • (c⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  rw [hX, aux_sym_10020.aux_sym_9889]
  have h_step_36781 : (c : ℝ) = N.card * lo η l := by
    rw [hc, NNReal.coe_mul, Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast]
  have h_step_17142 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  calc (c : ℝ) * dist (c⁻¹ • X) _ ≤ c * (η * √(2 * aux_sym_197 η) / N.card) :=
        mul_le_mul_of_nonneg_left h_step_3251 c.coe_nonneg
    _ = lo η l * (η * √(2 * aux_sym_197 η)) := by
        rw [h_step_36781, div_eq_mul_inv]
        have hinv : (N.card : ℝ) * (N.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ h_step_17142.ne'
        linear_combination (lo η l * (η * √(2 * aux_sym_197 η))) * hinv

end aux_sym_9833.Cone

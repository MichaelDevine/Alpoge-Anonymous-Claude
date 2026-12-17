module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasurableMeasureIntegrableMem4
public import Proofs.Galois.GaloisNumberFieldAlgHomLe18
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_33213 (E : AuxNs3964 L) {m q : ℕ} {a : aux_sym_4209 L} (h : E.AuxNs2627 m a q) :
    AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩

theorem alg_hom_card_le_lem_11 (E : AuxNs3964 L) {m : ℕ} {a : aux_sym_4209 L} (ha : aux_sym_4209.aux_sym_7508 E.g m a) :
    aux_sym_10827 m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
  unfold aux_sym_10827
  calc ∑ τ, integralNnrealFinsetDef m (a τ) (a τ) ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, (m * (E.g.K * E.g.η) : ℝ) :=
        Finset.sum_le_sum fun τ _ => le_of_measurable_nnreal_lem_7 (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem log_le_lem_312 : (8 / 5 : ℝ) ≤ Real.log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  by_contra hc
  push_neg at hc
  have h5 : (5 : ℝ) ^ 5 < Real.exp (8 / 5) ^ 5 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  have h_step_21241 : Real.exp (8 / 5) ^ 5 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h1 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have h_step_256 : (5 : ℝ) ^ 5 < (2.7182818286 : ℝ) ^ 8 := lt_trans (h_step_21241 ▸ h5) h1
  norm_num at h_step_256

theorem aux_le_lem_5049 {d : ℕ} {m x Z : ℝ} (aux_sym_5944 : 100 ≤ Z) (hd : (5 : ℝ) ^ d ≤ Z) (hx0 : 0 ≤ x)
    (hx : Real.exp x ≤ Z) (hm0 : 0 ≤ m) (hm : m ≤ Z) : (d : ℝ) * m * x + 1 ≤ Z ^ 2 := by
  have h_step_1054 : 0 < Z := by linarith
  set t := Real.log Z with ht
  have h_step_15310 : Real.exp t = Z := Real.exp_log h_step_1054
  have hxt : x ≤ t := (Real.le_log_iff_exp_le h_step_1054).mpr hx
  have hdt : (d : ℝ) * Real.log 5 ≤ t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hd
  have aux_sym_4785 : 4 ≤ t := by
    rw [Real.le_log_iff_exp_le h_step_1054]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at h1
    linarith
  have h3 : t ^ 3 / 6 ≤ Z := by
    have := Real.pow_div_factorial_le_exp t (by linarith) 3
    rw [h_step_15310] at this
    simpa [Nat.factorial] using this
  have aux_sym_4050 : t ^ 2 * 4 ≤ 6 * Z := by nlinarith
  have h_step_20083 := log_le_lem_312
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdx : (d : ℝ) * x * (8 / 5) ≤ t ^ 2 := by
    have h1 : (d : ℝ) * (8 / 5) ≤ t := by nlinarith
    nlinarith
  have h_step_14100 : (d : ℝ) * x * 16 ≤ 15 * Z := by nlinarith
  have h_step_55178 : 0 ≤ (d : ℝ) * x := mul_nonneg aux_sym_6653 hx0
  nlinarith

theorem aux_le_lem_8427 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q), E.AuxNs2627 m a q → AuxNs2909 X →
      aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) ^ 2 ≤ E.Z ^ 2 := by
  refine ⟨2, fun E hE m q _ a X hF hX => ?_⟩
  have aux_sym_7163 := aux_lem_33213 E hF
  have aux_sym_514 : 2 ≤ E.aux_sym_2847 := hE.1
  have h1 := aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ (by omega) aux_sym_514 aux_sym_7163 aux_sym_7163 hF.2.2.2.2 hX
  rw [aux_sym_10020.aux_sym_2604] at h1
  have h_step_48525 := (abs_le.mp h1).2
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 aux_sym_514
    have hpos : 0 < E.sc.T ^ E.aux_sym_2847 := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ E.aux_sym_2847 :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := alg_hom_card_le_lem_11 E hF.2.2.2.1
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    have h := IsGalois.card_aut_eq_finrank ℚ L
    rw [← Module.finrank_eq_card_basis E.w.b, ← h]
    try simp [Nat.card_eq_fintype_card]
  rw [hcard] at hg
  have h_step_25930 : (5 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.aux_sym_10850
  have hd : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    le_trans (pow_le_pow_left₀ (by norm_num) h_step_25930 _) E.pow_le
  have h_step_27655 : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.fld_2681.le
  have hfin := aux_le_lem_5049 E.aux_sym_5516 hd h_step_27655 E.aux_sym_4968 (Nat.cast_nonneg m) hF.2.2.1
  nlinarith

theorem card_le_lem_311 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      (∀ i, AuxNs2909 (X i)) → aux_sym_2804 (E.finsetDef_88 a q X) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, hc⟩ := aux_le_lem_8427 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν hF hX
  have h_step_1054 : 0 ≤ E.Z := by linarith [E.aux_sym_5516]
  have hi : ∀ i, aux_sym_2804 (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) ≤ E.Z := fun i =>
    (pow_le_pow_iff_left₀ (aux_sym_6881 _) h_step_1054 two_ne_zero).mp (hc E hE m (q i) (a i) (X i) (hF i) (hX i))
  calc aux_sym_2804 (E.finsetDef_88 a q X) ≤ ∑ i, aux_sym_2804 (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) :=
        aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs129.le_of_finset_lem_146 E.w _ _
    _ ≤ ∑ _i : ν, E.Z := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * E.Z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hν h_step_1054
    _ = E.Z ^ (κ + 1) := (pow_succ _ _).symm

theorem log_card_eq_lem_20 (E : AuxNs3964 L) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ) (hV : AuxNs2909 V) :
    aux_sym_2804 (aux_sym_9505 E.w.W V) ^ 2 = Real.log (Fintype.card Γ) := by
  rw [aux_eq_lem_12804 hV.1, AuxNs2909.H hV]

end aux_sym_10207.AuxNs3964

end

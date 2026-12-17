module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe157
public import Proofs.Measure.MeasureGaloisNumberFieldLe41
public import Proofs.Measure.MeasureGaloisNumberFieldLe121
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldLe184
public import Proofs.Metric.DistLe
public import Proofs.Galois.GaloisNumberFieldDistLe13
public import Proofs.Measure.MeasureFilterDistEq13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6675
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_7702 (E : AuxNs3964 L) (K : ℕ) (hE : E.AuxNs149 (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_18917 : 0 < E.sc.T := lt_of_lt_of_le one_pos hT
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hcR : K + 2 ≤ E.aux_sym_2847 := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.aux_sym_2847 = E.sc.T ^ (E.aux_sym_2847 - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.aux_sym_2847 - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos aux_sym_1266) _) (pow_le_pow_left₀ (by linarith) hZT K)


set_option maxHeartbeats 400000 in
theorem aux_le_lem_2209 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a s : aux_sym_4209 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a → aux_sym_4209.aux_sym_7508 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s → E.AuxNs421 m r E.top →
      ∀ (D D' A : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (W : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 E.υ)),
        AuxNs2909 D → AuxNs2909 (aux_sym_352 W D') → AuxNs2909 A → aux_sym_297 (fun ω => E.aux_sym_81 r D ω ≠ E.aux_sym_81 r D' ω) ≤ E.sc.τ / 8 →
        aux_sym_297 (fun ω => E.w.algHomDef_175 1 A ω ≠ E.w.algHomDef_175 1 W ω + 1 * E.w.algHomDef_175 1 D' ω) ≤ E.sc.τ / 8 →
        aux_sym_10827 m a a - (E.Z ^ k)⁻¹ ≤ aux_sym_6129 (E.aux_sym_74 a (E.auxDef_6353 E.υ) W ⊞₂ E.aux_sym_74 s E.top D) (E.aux_sym_74 a E.top A) := by
  intro k
  obtain ⟨cF, hF⟩ := aux_sym_10919 (L := L)
  obtain ⟨c1, h1⟩ := aux_sym_10207.AuxNs3964.dist_finset_le_lem_15 (L := L) 1 (k + 3)
  obtain ⟨cN, hN⟩ := aux_sym_10207.AuxNs3964.AuxNs1747.aux_le_lem_8655 (L := L)
  obtain ⟨cG, hG⟩ := aux_sym_10207.AuxNs3964.AuxNs1747.aux_le_lem_9199 (L := L)
  refine ⟨k + 3, cF + c1 + cN + cG + k + 5, ?_⟩
  intro E hE m r a s hm1 h_step_38147 hmn h_step_5470 h_step_56147 hr hle h_step_31698 h_step_51285 D D' A W hD h_step_15989 hA hres h_step_45126
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) aux_sym_5944
  have h_step_14199 : 0 < E.Z := by linarith
  have h_step_46835 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have h_step_16776 : 2 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := aux_le_lem_7702 E (k + 3) (hE.mono (by omega))
  obtain ⟨h_step_22780, h_step_11217⟩ := hF E (hE.mono (by omega)) m r a hm1 h_step_38147 hmn h_step_5470 hr h_step_51285
  obtain ⟨h_step_53037, h_step_33768⟩ := hF E (hE.mono (by omega)) m r s hm1 h_step_38147 hmn h_step_56147 hr h_step_51285
  have htA : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h_step_5470⟩
  have htS : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m s := ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h_step_56147⟩
  have h_step_10549 : aux_sym_7570 E.w E.sc m E.top := h_step_22780.2.2.2.2
  have h_step_16865 : aux_sym_7570 E.w E.sc m (E.auxDef_6353 E.υ) := h_step_11217.2.2.2.2
  have hD' : AuxNs2909 D' := h_step_15989.snd
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have aux_sym_3785 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_1266)
  have h_step_53579 : (E.Z ^ k)⁻¹ = ε * E.Z ^ 3 := by
    rw [hε, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have s1 : dist (E.aux_sym_74 s E.top D) (E.aux_sym_74 s E.top D') ≤ ε := h_step_31698 E.top E.top D D' h_step_51285 h_step_51285 hD hD' hres
  let aux_sym_9137 : Bool → ℕ := fun b => cond b E.top (E.auxDef_6353 E.υ)
  have hq : ∀ b, NeZero (aux_sym_9137 b) := fun b => by
    cases b
    · exact E.h_step_49799 _
    · exact E.h_step_15646
  let aux_sym_10491 : ∀ b, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_9137 b) := fun b => Bool.rec (motive := fun b => aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_9137 b)) W D' b
  let aux_sym_10778 : Bool → aux_sym_4209 L := fun b => cond b s a
  have h_step_34073 : ∀ b, E.AuxNs2627 m (aux_sym_10778 b) (aux_sym_9137 b) := fun b => by
    cases b
    · exact h_step_11217
    · exact h_step_53037
  have aux_sym_5952 : E.auxDef_4480 aux_sym_10491 := by
    let e : (aux_sym_8728 E.w.D (E.auxDef_6353 E.υ) × aux_sym_8728 E.w.D E.top) ≃ (∀ b, aux_sym_8728 E.w.D (aux_sym_9137 b)) :=
      { toFun := fun p b => Bool.rec (motive := fun b => aux_sym_8728 E.w.D (aux_sym_9137 b)) p.1 p.2 b
        invFun := fun f => (f false, f true)
        left_inv := fun p => rfl
        right_inv := fun f => funext fun b => by cases b <;> rfl }
    have := aux_sym_1069.aux_lem_17925 h_step_15989 e
    unfold AuxNs3964.auxDef_4480
    convert this using 1
    funext o b
    cases b <;> rfl
  have hcard : (Fintype.card Bool : ℝ) ≤ E.Z ^ 1 := by simp; linarith
  have s2 := h1 E (hE.mono (by omega)) m aux_sym_10778 aux_sym_9137 aux_sym_10491 hcard h_step_34073 aux_sym_5952
  have h_step_20052 : ∀ {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u : Bool → X),
      aux_sym_4518 Finset.univ u = u false ⊞₂ u true := by
    intro X _ _ _ u
    rw [Fintype.univ_bool, aux_sym_4249.aux_sym_1256.AuxNs2796.aux_eq_lem_14272 (by decide) u, aux_sym_4249.aux_sym_10020.aux_sym_7494]
  rw [AuxNs3964.finsetDef_88, h_step_20052, h_step_20052] at s2
  change dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a (E.auxDef_6353 E.υ) W ⊞₂ E.ℛ.aux_sym_3555 s E.top D'))
    (E.aux_sym_74 a (E.auxDef_6353 E.υ) W ⊞₂ E.aux_sym_74 s E.top D') ≤ ε at s2
  have aux_sym_7098 := aux_sym_10207.AuxNs205.dist_le_lem_268 E.ℛ h_step_46835 htA htS hle h_step_16865 h_step_10549 h_step_10549 h_step_15989 hA 1 (Or.inl rfl) h_step_45126
  have h_step_23127 := (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _).trans aux_sym_7098
  set u := E.ℛ.aux_sym_3555 a E.top A with hu
  set v := E.ℛ.aux_sym_3555 s E.top D' with aux_sym_6589
  set x := E.ℛ.aux_sym_3555 a (E.auxDef_6353 E.υ) W with hx
  set aux_sym_1489 := E.aux_sym_74 a (E.auxDef_6353 E.υ) W ⊞₂ E.aux_sym_74 s E.top D with hV0
  set Y := E.S.aux_sym_27 (u ⊞₂ v) with hY
  set U := E.aux_sym_74 a E.top A with hU
  have d1 : dist aux_sym_1489 (E.aux_sym_74 a (E.auxDef_6353 E.υ) W ⊞₂ E.aux_sym_74 s E.top D') ≤ ε := by
    have := aux_sym_4249.aux_sym_10020.dist_lem_19 (E.aux_sym_74 a (E.auxDef_6353 E.υ) W) (E.aux_sym_74 s E.top D) (E.aux_sym_74 a (E.auxDef_6353 E.υ) W)
      (E.aux_sym_74 s E.top D')
    rw [dist_self, zero_add] at this
    exact this.trans s1
  have d2 : dist (E.aux_sym_74 a (E.auxDef_6353 E.υ) W ⊞₂ E.aux_sym_74 s E.top D') (E.S.aux_sym_27 (x ⊞₂ v)) ≤ ε := by
    rw [dist_comm]; exact s2
  have d3 : dist (E.S.aux_sym_27 (x ⊞₂ v)) Y ≤ ε := by
    rw [dist_comm]; exact h_step_23127.trans h_step_14050
  have aux_sym_3480 : dist aux_sym_1489 Y ≤ 3 * ε := by
    have t1 := dist_triangle aux_sym_1489 (E.aux_sym_74 a (E.auxDef_6353 E.υ) W ⊞₂ E.aux_sym_74 s E.top D') (E.S.aux_sym_27 (x ⊞₂ v))
    have t2 := dist_triangle aux_sym_1489 (E.S.aux_sym_27 (x ⊞₂ v)) Y
    linarith
  have g1 : aux_sym_2804 u ^ 2 + aux_sym_6129 u v ≤ aux_sym_6129 Y U := aux_le_lem_660 E.S u v
  have g2 := aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ h_step_46835 h_step_16776 htA htA h_step_10549 hA
  rw [aux_sym_4249.aux_sym_10020.aux_sym_2604] at g2
  have aux_sym_8244 := aux_sym_10207.AuxNs205.aux_le_lem_4226 E.ℛ h_step_46835 htA htS h_step_10549 h_step_10549 hA hD'
  have aux_sym_2423 : aux_sym_10827 m a a - 3 * ε ≤ aux_sym_6129 Y U := by
    have := (abs_le.mp g2).1
    linarith
  have hTi : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) E.sc.aux_sym_5686)
  have h_step_1067 : E.Z ^ 3 + 1 ≤ (E.Z ^ 2) ^ 2 := by nlinarith
  have aux_sym_6170 : aux_sym_2804 U ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top a A h_step_22780 hA
    have aux_sym_6544 := hG E (hE.mono (by omega)) m a h_step_5470 h_step_38147
    have h0 : 0 ≤ aux_sym_2804 U := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have aux_sym_8261 : aux_sym_2804 (E.aux_sym_74 s E.top D') ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top s D' h_step_53037 hD'
    have aux_sym_6544 := hG E (hE.mono (by omega)) m s h_step_56147 h_step_38147
    have h0 : 0 ≤ aux_sym_2804 (E.aux_sym_74 s E.top D') := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have aux_sym_3087 : aux_sym_2804 u ≤ E.Z ^ 2 := by rw [← aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S u]; exact aux_sym_6170
  have h_step_8860 : aux_sym_2804 v ≤ E.Z ^ 2 := by rw [← aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S v]; exact aux_sym_8261
  have aux_sym_4386 : aux_sym_2804 Y ≤ 2 * E.Z ^ 2 := by
    rw [hY, aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]
    have := aux_sym_4249.aux_sym_10020.dist_lem_19 u v 0 0
    rw [aux_sym_4249.aux_sym_10020.aux_sym_3680] at this
    unfold aux_sym_2804 at aux_sym_3087 h_step_8860 ⊢
    linarith
  have h_step_19858 : aux_sym_2804 aux_sym_1489 ≤ aux_sym_2804 Y + dist aux_sym_1489 Y := by
    unfold aux_sym_2804
    have := dist_triangle aux_sym_1489 Y 0
    linarith
  have Lp := dist_le_lem_288 aux_sym_1489 Y U
  have h_step_38299 : aux_sym_2804 aux_sym_1489 + aux_sym_2804 Y + aux_sym_2804 U ≤ 5 * E.Z ^ 2 + 3 * ε := by linarith
  have aux_sym_6804 : 0 ≤ aux_sym_2804 aux_sym_1489 + aux_sym_2804 Y + aux_sym_2804 U :=
    add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have aux_sym_8200 : dist aux_sym_1489 Y * (aux_sym_2804 aux_sym_1489 + aux_sym_2804 Y + aux_sym_2804 U) ≤ 3 * ε * (5 * E.Z ^ 2 + 3 * ε) :=
    mul_le_mul aux_sym_3480 h_step_38299 aux_sym_6804 (by positivity)
  have hL := (abs_le.mp Lp).1
  have hz : 3 + 15 * E.Z ^ 2 + 9 ≤ E.Z ^ 3 := by nlinarith
  have h_step_256 : 3 + 15 * E.Z ^ 2 + 9 * ε ≤ E.Z ^ 3 := by linarith
  have key : 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) ≤ ε * E.Z ^ 3 :=
    calc 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) = ε * (3 + 15 * E.Z ^ 2 + 9 * ε) := by ring
      _ ≤ ε * E.Z ^ 3 := mul_le_mul_of_nonneg_left h_step_256 hε0
  rw [h_step_53579]
  linarith

end aux_sym_10207.AuxNs3964.AuxNs6675

end

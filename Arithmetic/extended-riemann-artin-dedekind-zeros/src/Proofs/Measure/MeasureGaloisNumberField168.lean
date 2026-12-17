module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberFieldIff3
public import Proofs.Measure.MeasureGaloisNumberFieldLe169
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.NumberField.NumberFieldIdealRingHomLe2
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasureFilterEnnrealLe7
public import Proofs.Measure.MeasureIntegralFilterEq11

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs42
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def lift {D : Type} {Ω M : ℕ} (X : aux_sym_1797 → aux_sym_8728 D Ω) (V : aux_sym_1797 → aux_sym_8728 D M) : aux_sym_1797 → aux_sym_8728 D (Ω * M) :=
  fun o j => (((X o j).val + Ω * (V o j).val : ℕ) : ZMod (Ω * M))

theorem aux_lem_24598 {D : Type} [Fintype D] [DecidableEq D] {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : aux_sym_1797 → aux_sym_8728 D Ω)
    (V : aux_sym_1797 → aux_sym_8728 D M) (h : AuxNs2909 (aux_sym_352 X V)) : AuxNs2909 (lift X V) :=
  (AuxNs205.aux_decl_914 X V h).1

theorem aux_eq_lem_8830 (E : AuxNs3964 L) {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : aux_sym_1797 → aux_sym_8728 E.w.D Ω)
    (V : aux_sym_1797 → aux_sym_8728 E.w.D M) (o : aux_sym_1797) :
    E.w.algHomDef_175 1 (lift X V) o = 1 * E.w.algHomDef_175 1 X o + (Ω : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (V o) := by
  simp only [AuxNs305.AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850, lift, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : (X o j).val < Ω := ZMod.val_lt _
  have aux_sym_6589 : (V o j).val < M := ZMod.val_lt _
  have hlt : (X o j).val + Ω * (V o j).val < Ω * M := by
    calc (X o j).val + Ω * (V o j).val < Ω + Ω * (V o j).val := by omega
      _ = Ω * ((V o j).val + 1) := by ring
      _ ≤ Ω * M := Nat.mul_le_mul_left _ aux_sym_6589
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem log_card_eq_lem_4 {D : Type} [Fintype D] [DecidableEq D] {M : ℕ} [NeZero M] (V : aux_sym_1797 → aux_sym_8728 D M) (hV : AuxNs2909 V) :
    H V = Fintype.card D * Real.log M := by
  rw [AuxNs2909.H hV, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]

theorem log_card_le_lem_128 (E : AuxNs3964 L) : (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.Z ^ 7 := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_25930 : 5 ≤ E.P := E.aux_sym_10850
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have h_step_28935 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_step_28935
  have h_step_55398 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [AuxNs3964.top, Nat.cast_pow, Real.log_pow]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.aux_sym_5516]
  rw [htop]
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
      = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_step_55398) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith

theorem aux_lem_114 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m : ℕ) (a : aux_sym_4209 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a →
      ∀ (Ω M N : ℕ) [NeZero Ω] [NeZero M] [NeZero N], aux_sym_7570 E.w E.sc m Ω → aux_sym_7570 E.w E.sc m (Ω * M) →
        aux_sym_7570 E.w E.sc m N → Ω * M ≤ E.top → ∀ (X : aux_sym_1797 → aux_sym_8728 E.w.D Ω) (V : aux_sym_1797 → aux_sym_8728 E.w.D M)
        {Θ : Type} [Fintype Θ] (W : aux_sym_1797 → Θ) (Y : aux_sym_1797 → aux_sym_8728 E.w.D N), AuxNs2909 (aux_sym_352 V (aux_sym_352 X W)) →
        auxDef_10189 Y (aux_sym_352 X W) → AuxNs2909 Y →
        dist (E.aux_sym_74 a (Ω * M) (lift X V)) (E.aux_sym_74 a N Y) ≤ (E.Z ^ k')⁻¹ →
          dist (E.aux_sym_74 a Ω X) (E.aux_sym_74 a N Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 10, 2 * k + 12, ?_⟩
  intro E hE m a hm h_step_38147 hmn ha Ω M N _ _ _ h_step_54887 h_step_50113 hN hle X V Θ _ W Y h_step_51142 hY h_step_21911 hd
  haveI : E.w.toAuxStruct6.W.IsDense := E.w.toAuxStruct6.aux_lem_6289
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hV : AuxNs2909 V := h_step_51142.aux_decl_90
  have h_step_16836 : AuxNs2909 (aux_sym_352 X W) := h_step_51142.snd
  have hX : AuxNs2909 X := h_step_16836.aux_decl_90
  have h_step_24807 : aux_sym_1256.Indep V X := Indep.mono h_step_51142.aux_lem_150 (AuxNs1721.aux_lem_22342 V) (AuxNs1721.aux_sym_10186 X W)
  have h_step_5023 : AuxNs2909 (aux_sym_352 X V) := AuxNs1721.aux_lem_10183 hX hV h_step_24807.symm
  have hL : AuxNs2909 (lift X V) := aux_lem_24598 X V h_step_5023
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨hm, hmn, E.g, E.aux_sym_7415, E.fld_2971, ha⟩
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have aux_sym_8532 : H V = Fintype.card E.w.D * Real.log M := log_card_eq_lem_4 V hV
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have h_step_14570 : Real.log (M : ℝ) ≤ Real.log ((Ω * M : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left M (NeZero.pos Ω))
  have h_step_23232 : Real.log ((Ω * M : ℕ) : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (NeZero.pos Ω) (NeZero.pos M)) (by exact_mod_cast hle)
  have hHT : H V ≤ E.sc.T ^ 2 := by
    rw [aux_sym_8532]
    calc (Fintype.card E.w.D : ℝ) * Real.log (M : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((Ω * M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h_step_14570 aux_sym_6653
      _ ≤ E.sc.T := h_step_50113.2
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_29535 : H V ≤ E.Z ^ 7 := by
    rw [aux_sym_8532]
    exact (mul_le_mul_of_nonneg_left (h_step_14570.trans h_step_23232) aux_sym_6653).trans (log_card_le_lem_128 E)
  have hshift := E.ℛ.dist_le_lem_210 hc1 aux_sym_7163 h_step_54887 h_step_50113 h_step_5023 hL hHT 1 (Or.inl rfl)
    (fun v => (Ω : 𝓞 L) * aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) v) (by
      rw [AuxNs1721.aux_eq_zero_lem_490 (fun o h => h (aux_eq_lem_8830 E X V o))]
      exact div_nonneg E.sc.aux_sym_3445.le (by norm_num))
  set ε : ℝ := (E.Z ^ (2 * k + 10))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ ε := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have hcR : 2 * k + 12 ≤ E.aux_sym_2847 := hE.1
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ aux_sym_1266 (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 10 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))) (by positivity)
      _ = (E.sc.T ^ (2 * k + 10))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ ε := inv_anti₀ (pow_pos h_step_1054 _) (pow_le_pow_left₀ h_step_1054.le hZT _)
  have hd₁ : dist (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V) ⊞₂ aux_sym_9505 E.w.W V) (E.ℛ.aux_sym_3555 a Ω X ⊞₂ aux_sym_9505 E.w.W V) ≤ ε :=
    hshift.trans h_step_14050
  obtain ⟨aux_sym_8534, hIs, aux_sym_5603⟩ := AuxNs2909.aux_lem_17258 hV h_step_51142.aux_lem_150
  have htop : aux_sym_8534.top E.w.W = aux_sym_9505 E.w.W V := aux_sym_788.Is.top (W := E.w.W) hIs
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (aux_sym_9505 E.w.W V) (aux_sym_8534.aux_sym_191 E.w.W) := htop ▸ aux_sym_788.aux_sym_2786 (W := E.w.W) aux_sym_8534
  have h_step_23359 : aux_sym_8534.aux_sym_10349 E.w.W (E.ℛ.aux_sym_3555 a Ω X) :=
    aux_sym_34.aux_sym_90 (aux_sym_34.mono (E.ℛ.fix X aux_sym_7163 h_step_54887 hX) (AuxNs1721.aux_sym_10186 X W)) aux_sym_5603
  have h_step_5338 : aux_sym_8534.aux_sym_10349 E.w.W (E.ℛ.aux_sym_3555 a N Y) := aux_sym_34.aux_sym_90 (aux_sym_34.mono (E.ℛ.fix Y aux_sym_7163 hN h_step_21911) hY) aux_sym_5603
  have hkx : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W V) (aux_sym_8534.aux_sym_191 E.w.W) (E.ℛ.aux_sym_3555 a Ω X) := htop ▸ aux_sym_788.aux_lem_1993 h_step_23359
  have h_step_1474 : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W V) (aux_sym_8534.aux_sym_191 E.w.W) (E.ℛ.aux_sym_3555 a N Y) := htop ▸ aux_sym_788.aux_lem_1993 h_step_5338
  have hxf : aux_sym_6129 (aux_sym_9505 E.w.W V) (E.ℛ.aux_sym_3555 a Ω X) = 0 := by
    rw [← htop]; exact aux_sym_9868 (aux_sym_788.aux_sym_3123 aux_sym_8534).1 (aux_sym_788.aux_lem_7423 aux_sym_8534).1 h_step_23359
  have hyf : aux_sym_6129 (aux_sym_9505 E.w.W V) (E.ℛ.aux_sym_3555 a N Y) = 0 := by
    rw [← htop]; exact aux_sym_9868 (aux_sym_788.aux_sym_3123 aux_sym_8534).1 (aux_sym_788.aux_lem_7423 aux_sym_8534).1 h_step_5338
  have h_step_18372 : AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_9505 E.w.W V) := aux_sym_9833.Field.AuxNs305.aux_lem_23461 (h := E.w.toAuxStruct6) hV.1
  have h_step_1490 : AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_8534.aux_sym_191 E.w.W) := aux_sym_9833.Field.AuxNs305.aux_lem_8548 (h := E.w.toAuxStruct6) aux_sym_8534
  obtain ⟨h_step_51500, -, h_step_35542⟩ := E.S.aux_eq_lem_16120 h_step_18372 h_step_1490 h_step_19063 hkx
  obtain ⟨h_step_43285, h_step_26411, -⟩ := E.S.aux_eq_lem_16120 h_step_18372 h_step_1490 h_step_19063 h_step_1474
  have h_step_768 := E.S.aux_lem_13213 h_step_18372 h_step_1490 h_step_19063
  have hfm : (aux_sym_9505 E.w.W V).aux_sym_181 = 0 := aux_sym_9833.Field.AuxNs305.AuxNs6591.aux_sym_8397 h_step_18372
  have hgm := E.S.res.aux_eq_lem_3563 (aux_sym_9505 E.w.W V)
  have aux_sym_6672 : aux_sym_2804 (aux_sym_9505 E.w.W V) ≤ E.Z ^ 4 := by
    have h2 : aux_sym_2804 (aux_sym_9505 E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [aux_eq_lem_12804 hV.1]
      calc H V ≤ E.Z ^ 7 := h_step_29535
        _ ≤ E.Z ^ 8 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
        _ = (E.Z ^ 4) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) two_ne_zero).mp h2
  set δ := dist (E.aux_sym_74 a (Ω * M) (lift X V)) (E.aux_sym_74 a N Y) with hδ
  have aux_sym_6035 : 0 ≤ δ := dist_nonneg
  have h_step_44927 : aux_sym_6129 (E.aux_sym_74 a (Ω * M) (lift X V)) (E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) ≤ aux_sym_2804 (aux_sym_9505 E.w.W V) * δ := by
    have h := aux_le_lem_3977 (E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) (E.aux_sym_74 a (Ω * M) (lift X V)) (E.aux_sym_74 a N Y)
    rw [hgm.2] at h
    have hy0 : aux_sym_6129 (E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) (E.aux_sym_74 a N Y) = 0 := by rw [aux_sym_876, h_step_26411, aux_sym_876, hyf]
    rw [aux_sym_876, ← sub_zero (aux_sym_6129 _ _), ← hy0]
    exact (le_abs_self _).trans h
  have h_step_54836 : -(aux_sym_2804 (aux_sym_9505 E.w.W V) * ε) ≤ aux_sym_6129 (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V)) (aux_sym_9505 E.w.W V) := by
    have hb := h_step_19063.aux_eq_lem_12972 hkx h_step_19063.aux_sym_5519
    rw [hxf, zero_add, aux_sym_2604] at hb
    have h1 := aux_le_lem_3977 (aux_sym_9505 E.w.W V) (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V) ⊞₂ aux_sym_9505 E.w.W V)
      (E.ℛ.aux_sym_3555 a Ω X ⊞₂ aux_sym_9505 E.w.W V)
    have h2 := aux_le_lem_3977 (aux_sym_9505 E.w.W V) (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V))
      (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V) ⊞₂ aux_sym_9505 E.w.W V)
    rw [dist_eq_lem_127] at h2
    have aux_sym_1930 : 0 ≤ aux_sym_2804 (aux_sym_9505 E.w.W V) := aux_sym_6881 _
    have h_step_48525 := (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left hd₁ aux_sym_1930))).1
    have h2' := (abs_le.mp h2).1
    rw [aux_sym_876]
    nlinarith
  have h_step_28547 := AuxNs2966.dist_le_lem_94 E.S.res (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V)) (aux_sym_9505 E.w.W V)
  simp only [aux_sym_6440.aux_sym_2728, hgm.1, hfm, neg_zero, aux_sym_6440.aux_eq_lem_6083, aux_sym_6440.aux_eq_lem_2540, mul_zero, add_zero] at h_step_28547
  set ρ : ℝ := (E.Z ^ (k + 3))⁻¹ with hρ
  have h_step_22640 : 0 ≤ ρ := by positivity
  have h_step_32970 : ε ≤ ρ := inv_anti₀ (pow_pos h_step_1054 _) (pow_le_pow_right₀ aux_sym_1266 (by omega))
  have aux_sym_5406 : E.Z ^ 4 * ε = ρ ^ 2 := by
    rw [hε, hρ]; field_simp; ring
  have hs : dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V) ⊞₂ aux_sym_9505 E.w.W V))
      (E.aux_sym_74 a (Ω * M) (lift X V) ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) ≤ 2 * ρ := by
    have aux_sym_4074 : dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V) ⊞₂ aux_sym_9505 E.w.W V))
        (E.aux_sym_74 a (Ω * M) (lift X V) ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) ^ 2 ≤ (2 * ρ) ^ 2 := by
      have h_step_25730 : δ ≤ ε := hd.trans (le_of_eq rfl)
      have aux_sym_1930 : 0 ≤ aux_sym_2804 (aux_sym_9505 E.w.W V) := aux_sym_6881 _
      calc _ ≤ 2 * (aux_sym_2804 (aux_sym_9505 E.w.W V) * δ + aux_sym_2804 (aux_sym_9505 E.w.W V) * ε) := by
            have := h_step_28547; unfold AuxNs3964.aux_sym_74 at h_step_44927; linarith
        _ ≤ 2 * (E.Z ^ 4 * ε + E.Z ^ 4 * ε) := by gcongr
        _ = (2 * ρ) ^ 2 := by rw [aux_sym_5406]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp aux_sym_4074
  have hA : dist (E.aux_sym_74 a Ω X ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V) ⊞₂ aux_sym_9505 E.w.W V)) ≤ ε := by
    rw [← h_step_35542, dist_comm]
    exact (E.S.res.dist_le_lem_162 _ _).trans hd₁
  have hC : dist (E.aux_sym_74 a (Ω * M) (lift X V) ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) (E.aux_sym_74 a N Y ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) ≤ δ := by
    have := dist_lem_19 (E.aux_sym_74 a (Ω * M) (lift X V)) (E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) (E.aux_sym_74 a N Y) (E.S.aux_sym_27 (aux_sym_9505 E.w.W V))
    rw [dist_self, add_zero] at this
    exact this
  have hcan : dist (E.aux_sym_74 a Ω X) (E.aux_sym_74 a N Y) =
      dist (E.aux_sym_74 a Ω X ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) (E.aux_sym_74 a N Y ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) :=
    (h_step_768.dist_lem_19 h_step_51500 h_step_43285).symm
  have h_step_54209 : 4 * ρ ≤ (E.Z ^ k)⁻¹ := by
    have h_step_52626 : (4 : ℝ) ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans E.aux_sym_5516 (le_self_pow₀ aux_sym_1266 (by norm_num)))
    rw [hρ, pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 3)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have h_step_25730 : δ ≤ ε := hd
  rw [hcan]
  calc _ ≤ dist (E.aux_sym_74 a Ω X ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V) ⊞₂ aux_sym_9505 E.w.W V)) +
        dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a (Ω * M) (lift X V) ⊞₂ aux_sym_9505 E.w.W V))
          (E.aux_sym_74 a (Ω * M) (lift X V) ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) +
        dist (E.aux_sym_74 a (Ω * M) (lift X V) ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) (E.aux_sym_74 a N Y ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W V)) :=
        dist_triangle4 _ _ _ _
    _ ≤ ρ + 2 * ρ + ρ := by linarith
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end aux_sym_10207.AuxNs3964.MeasureGaloisNs42

end

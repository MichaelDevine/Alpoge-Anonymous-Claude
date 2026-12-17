module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberField168
public import Proofs.Measure.MeasureGaloisNumberFieldEq101
public import Proofs.Measure.MeasureGaloisNumberFieldLe136
public import Proofs.Measure.MeasureGaloisNumberFieldIff3
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Ideal.IdealRingHomDistEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs131
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field MeasureGaloisNs145

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem aux_lem_14300 (E : AuxNs3964 L) (hcR : 2 ≤ E.aux_sym_2847) (hZT : E.Z ≤ E.sc.T) :
    16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ ∧ (100 : ℝ) ≤ E.Υ ∧ E.sc.lo ≤ (E.Υ : ℝ) ∧ 1 ≤ E.sc.lo := by
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hW := E.aux_sym_7415.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) hW.2.2.1
  have h_step_45884 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have h_step_21650 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ h_step_45884 hcR).trans hW.2.2.2.1
  have h_step_11548 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ h_step_45884) h_step_21650
  have h_step_44419 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [AuxNs3964.Υ, Nat.cast_pow]; exact E.fld_1571
  have h_step_55298 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_step_11548 (by norm_num)).trans h_step_44419
  have hsq : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ 2 := le_self_pow₀ h_step_45884 (by norm_num)
  have h_step_49283 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.aux_sym_10850) _
    exact_mod_cast (h1.le.trans h2)
  have h_step_53920 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have h_step_34208 : E.g.β⁻¹ ≤ E.sc.τ := E.aux_sym_7415.1.1.2
  have h_step_45916 : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul h_step_34208 (h_step_21650.trans h_step_55298) (by positivity) E.sc.aux_sym_3445.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.aux_sym_5686]) (by linarith)
  exact ⟨by linarith, by linarith [E.sc.aux_sym_5686], h_step_55298, h_step_11548⟩

theorem aux_le_lem_2806 {d τ Υ q Ω p : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (h_step_12533 : 16 * d ≤ τ * Υ) (h_step_2954 : 1 ≤ Υ)
    (hq : 0 < q) (h_step_27023 : q - Ω ≤ p) (hp : 0 ≤ p) (h_step_26189 : p * Υ ^ 2 ≤ q) : d * (q - Ω) / q ≤ τ / 16 := by
  rw [div_le_iff₀ hq]
  have e1 : d * (q - Ω) ≤ d * p := mul_le_mul_of_nonneg_left h_step_27023 hd
  have e2 : 16 * d * p ≤ τ * Υ * p := mul_le_mul_of_nonneg_right h_step_12533 hp
  have aux_sym_7858 : 0 ≤ τ * p * (Υ * (Υ - 1)) := mul_nonneg (mul_nonneg hτ.le hp) (mul_nonneg (by linarith) (by linarith))
  have aux_sym_755 : τ * (p * Υ ^ 2) ≤ τ * q := mul_le_mul_of_nonneg_left h_step_26189 hτ.le
  linear_combination e1 + e2 / 16 + aux_sym_7858 / 16 + aux_sym_755 / 16

theorem aux_le_lem_8679 {d τ Υ q t s : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (h_step_12533 : 16 * d ≤ τ * Υ) (hq : 0 ≤ q)
    (ht : 0 < t) (aux_sym_1270 : t - s ≤ q) (hqt : q * Υ ≤ t) : d * (t - s) / t ≤ τ / 16 := by
  rw [div_le_iff₀ ht]
  have e1 : d * (t - s) ≤ d * q := mul_le_mul_of_nonneg_left aux_sym_1270 hd
  have e2 : 16 * d * q ≤ τ * Υ * q := mul_le_mul_of_nonneg_right h_step_12533 hq
  have aux_sym_755 : τ * (q * Υ) ≤ τ * t := mul_le_mul_of_nonneg_left hqt hτ.le
  linear_combination e1 + e2 / 16 + aux_sym_755 / 16

theorem aux_sym_7602 {y lo Υ q Ω p : ℝ} (hlo : lo ≤ Υ) (h_step_54627 : 0 ≤ lo) (h_step_2954 : 100 ≤ Υ) (aux_sym_4921 : y * Υ ^ 2 ≤ q)
    (h_step_27023 : q - Ω ≤ p) (h_step_26189 : p * Υ ^ 2 ≤ q) (hq : 0 < q) (h_step_16064 : 0 ≤ Ω) : y * lo ≤ Ω := by
  rcases le_or_gt 0 y with hy | hy
  · have h_step_15745 : 0 ≤ Υ := by linarith
    have h_step_47913 : y * lo * Υ ≤ q := by
      have : y * lo * Υ ≤ y     * Υ ^ 2 := by
        rw [mul_assoc, sq];     exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo h_step_15745) hy
      exact this.trans aux_sym_4921
    have h_step_51132 : 0 < Υ ^ 2 := by positivity
    have e1 : y * lo * Υ ^ 2    ≤ q * Υ := by
      rw [sq, ← mul_assoc];     exact mul_le_mul_of_nonneg_right h_step_47913 h_step_15745
    have f1 : (q - Ω) * Υ ^     2 ≤ p * Υ ^ 2 := mul_le_mul_of_nonneg_right h_step_27023 (sq_nonneg _)
    have f2 : 0 ≤ q * (Υ ^ 2    - Υ - 1) := mul_nonneg hq.le (by nlinarith)
    have e2 : q * Υ ≤ Ω * Υ     ^ 2 := by linear_combination f1 + h_step_26189 + f2
    exact le_of_mul_le_mul_right (e1.trans e2) h_step_51132
  · have : y * lo ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨hy.le, h_step_54627⟩)
    linarith

end aux_sym_10207.AuxNs3964.MeasureGaloisNs131

namespace aux_sym_10207.AuxNs3964.AuxNs5104
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field MeasureGaloisNs145 MeasureGaloisNs131

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem dist_le_lem_335 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a : aux_sym_4209 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.distDef_7 m r (E.Z ^ k')⁻¹ a → ∀ (q : ℕ) [NeZero q] (X : aux_sym_1797 → aux_sym_8728 E.w.D q), E.AuxNs421 m r q →
        q * E.Υ ≤ E.top → AuxNs2909 X →
        ∃ Y : aux_sym_1797 → aux_sym_8728 E.w.D E.top, AuxNs2909 Y ∧ aux_sym_297 (fun o => E.aux_sym_81 r Y o ≠ E.aux_sym_81 r X o) ≤ E.sc.τ / 16 ∧
          dist (E.aux_sym_74 a q X) (E.aux_sym_74 a E.top Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k₁, c₁, hC⟩ := MeasureGaloisNs42.aux_lem_114 (L := L) (k + 1)
  refine ⟨k₁ + 1, c₁ + k + k₁ + 10, ?_⟩
  intro E hE m r a hm h_step_38147 hmn ha hr hRT q _ X hs h_step_4337 hX
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ aux_sym_1266 (by omega : c₁ + k + k₁ + 10 ≠ 0)).trans hE.2.1
  have hcR : c₁ + k + k₁ + 10 ≤ E.aux_sym_2847 := hE.1
  have h_step_49655 : E.AuxNs149 7 := hE.mono (by omega)
  have h_step_4657 : 0 < E.P ^ r := pow_pos (lt_of_lt_of_le (by norm_num) E.aux_sym_10850) r
  haveI : NeZero (E.P ^ r) := ⟨h_step_4657.ne'⟩
  have h_step_32667 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_step_18467 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    exact_mod_cast hr.trans (h_step_18467.trans (Nat.le_ceil _))
  obtain ⟨h_step_12533, h_step_21999, h_step_55298, h_step_11548⟩ := aux_lem_14300 E (by omega) hZT
  have h_step_42166 : 1 ≤ E.Υ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ E.Υ)
  have h_step_22913 : E.P ^ r ≤ q := le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)) hs.2.1
  have h_step_20738 : q ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_step_4337
  obtain ⟨Ω, h_step_54041⟩ : ∃ Ω, Ω = E.P ^ r * (q / E.P ^ r) := ⟨_, rfl⟩
  have h_step_27604 : Ω ≤ q := h_step_54041 ▸ Nat.mul_div_le q _
  have h_step_27023 : q < Ω + E.P ^ r := by
    have h1 := Nat.div_add_mod q (E.P ^ r)
    have h2 := Nat.mod_lt q h_step_4657
    rw [h_step_54041]; linarith
  have h_step_16064 : 0 < Ω := h_step_54041 ▸ Nat.mul_pos h_step_4657 (Nat.div_pos h_step_22913 h_step_4657)
  have h_step_55615 : E.P ^ r ∣ Ω := h_step_54041 ▸ Dvd.intro _ rfl
  have h_step_44056 : Ω ≤ E.top := h_step_27604.trans h_step_20738
  obtain ⟨M, h_step_20107⟩ : ∃ M, M = E.top / Ω := ⟨_, rfl⟩
  have h_step_50113 : Ω * M ≤ E.top := h_step_20107 ▸ Nat.mul_div_le _ _
  have h_step_2362 : E.top < Ω * M + Ω := by
    have h1 := Nat.div_add_mod E.top Ω
    have h2 := Nat.mod_lt E.top h_step_16064
    rw [h_step_20107]; linarith
  have aux_sym_7333 : 0 < M := h_step_20107 ▸ Nat.div_pos h_step_44056 h_step_16064
  haveI : NeZero Ω := ⟨h_step_16064.ne'⟩
  haveI : NeZero M := ⟨aux_sym_7333.ne'⟩
  haveI : NeZero (Ω * M) := ⟨(Nat.mul_pos h_step_16064 aux_sym_7333).ne'⟩
  have h_step_52954 : E.P ^ r ∣ E.top := pow_dvd_pow _ h_step_32667
  have hqr : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_step_11441 : (q : ℝ) - Ω ≤ ((E.P ^ r : ℕ) : ℝ) := by
    have : (q : ℝ) < Ω + ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast h_step_27023
    linarith
  have h_step_32183 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have h_step_19681 : (q : ℝ) * E.Υ ≤ E.top := by exact_mod_cast h_step_4337
  have h_step_42989 : (Ω : ℝ) ≤ q := by exact_mod_cast h_step_27604
  have h_step_43456 : (E.top : ℝ) - ((Ω * M : ℕ) : ℝ) ≤ Ω := by
    have : (E.top : ℝ) < ((Ω * M : ℕ) : ℝ) + Ω := by exact_mod_cast h_step_2362
    linarith
  have h_step_473 : (0 : ℝ) < E.top := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne E.top))
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_step_15745 : (0 : ℝ) ≤ E.Υ := Nat.cast_nonneg _
  have h_step_50886 : (0 : ℝ) ≤ ((E.P ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA : (Fintype.card E.w.D : ℝ) * ((q : ℝ) - Ω) / q ≤ E.sc.τ / 16 :=
    aux_le_lem_2806 aux_sym_6653 E.sc.aux_sym_3445 h_step_12533 (by linarith) hqr h_step_11441 h_step_50886 h_step_32183
  have hB : (Fintype.card E.w.D : ℝ) * ((E.top : ℝ) - ((Ω * M : ℕ) : ℝ)) / E.top ≤ E.sc.τ / 16 :=
    aux_le_lem_8679 aux_sym_6653 E.sc.aux_sym_3445 h_step_12533 hqr.le h_step_473 (h_step_43456.trans h_step_42989) h_step_19681
  have h_step_54846 : E.sc.Y ^ m * E.sc.lo ≤ (Ω : ℝ) :=
    aux_sym_7602 h_step_55298 (by linarith) h_step_21999 hs.1 h_step_11441 h_step_32183 hqr (Nat.cast_nonneg _)
  have h_step_37499 : aux_sym_7570 E.w E.sc m q :=
    aux_lem_23896 E h_step_49655 (Nat.pos_of_ne_zero (NeZero.ne q)) h_step_20738 (h_step_54846.trans h_step_42989)
  have h_step_32257 : aux_sym_7570 E.w E.sc m Ω := aux_lem_23896 E h_step_49655 h_step_16064 h_step_44056 h_step_54846
  have h_step_30937 : Ω ≤ Ω * M := Nat.le_mul_of_pos_right _ aux_sym_7333
  have h_step_44667 : aux_sym_7570 E.w E.sc m (Ω * M) :=
    aux_lem_23896 E h_step_49655 (Nat.mul_pos h_step_16064 aux_sym_7333) h_step_50113 (h_step_54846.trans (by exact_mod_cast h_step_30937))
  have h_step_3440 : aux_sym_7570 E.w E.sc m E.top :=
    aux_lem_23896 E h_step_49655 (Nat.pos_of_ne_zero (NeZero.ne _)) le_rfl (h_step_54846.trans (by exact_mod_cast h_step_44056))
  obtain ⟨h_step_39495, _, _, f₁, hf₁⟩ := AuxNs205.card_le_lem_170 (D := E.w.D) h_step_27604
  obtain ⟨h_step_52831, _, _, f₂, hf₂⟩ := AuxNs205.card_le_lem_14 (D := E.w.D) h_step_50113
  obtain ⟨G, hG, hind⟩ := AuxNs205.aux_exists_lem_103 (fun _ : Fin 1 => X) (fun _ => hX.1)
    (h_step_39495 × (aux_sym_8728 E.w.D M × (h_step_52831 × aux_sym_8728 E.w.D (E.auxDef_6353 r))))
  have h_step_9071 : AuxNs2909 (aux_sym_352 X G) :=
    AuxNs1721.aux_lem_10183 hX hG (Indep.mono hind (fun ω ω' h => congrFun h 0) (AuxNs1721.aux_lem_22342 G))
  have h_step_50509 : AuxNs2909 (aux_sym_352 (aux_sym_352 X (fun o => (G o).1)) (fun o => (G o).2)) :=
    aux_sym_1069.aux_lem_17925 h_step_9071 (Equiv.prodAssoc _ _ _).symm
  obtain ⟨h_step_22848, h_step_34111⟩ := hf₁ X (fun o => (G o).1) (fun o => (G o).2) h_step_50509
  set aux_sym_1535 : aux_sym_1797 → aux_sym_8728 E.w.D Ω := fun o => f₁ (X o) (G o).1 with h_step_51372
  set V : aux_sym_1797 → aux_sym_8728 E.w.D M := fun o => (G o).2.1 with hV
  set H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r) := fun o => (G o).2.2.2 with hH
  have h_step_43439 : AuxNs2909 (aux_sym_352 (aux_sym_352 (MeasureGaloisNs42.lift aux_sym_1535 V) (fun o => (G o).2.2.1)) H) :=
    aux_sym_1069.aux_lem_17925 h_step_22848 ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (zmodCardDef_3 E.w.D Ω M) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _).symm))
  obtain ⟨h_step_54475, h_step_43782⟩ := hf₂ (MeasureGaloisNs42.lift aux_sym_1535 V) (fun o => (G o).2.2.1) H h_step_43439
  set aux_sym_1849 : aux_sym_1797 → aux_sym_8728 E.w.D E.top := fun o => f₂ (MeasureGaloisNs42.lift aux_sym_1535 V o) (G o).2.2.1 with h_step_22194
  have h_step_10446 : AuxNs2909 (aux_sym_352 V (aux_sym_352 aux_sym_1535 H)) := by
    let e : aux_sym_8728 E.w.D Ω × (aux_sym_8728 E.w.D M × (h_step_52831 × aux_sym_8728 E.w.D (E.auxDef_6353 r))) ≃
        (aux_sym_8728 E.w.D M × (aux_sym_8728 E.w.D Ω × aux_sym_8728 E.w.D (E.auxDef_6353 r))) × h_step_52831 :=
      { toFun := fun x => ((x.2.1, (x.1, x.2.2.2)), x.2.2.1)
        invFun := fun y => (y.1.2.1, (y.1.1, (y.2, y.1.2.2)))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact aux_sym_1069.aux_sym_9113 (E' := fun o => (G o).2.2.1) (aux_sym_1069.aux_lem_17925 h_step_22848 e)
  have h_step_826 : AuxNs2909 (aux_sym_352 aux_sym_1535 H) := aux_sym_1069.aux_sym_10511 h_step_10446
  have h_step_48109 : AuxNs2909 aux_sym_1535 := aux_sym_1069.aux_sym_9113 h_step_826
  have hLU : AuxNs2909 (MeasureGaloisNs42.lift aux_sym_1535 V) := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_9113 h_step_43439)
  have h_step_930 : AuxNs2909 aux_sym_1849 := aux_sym_1069.aux_sym_9113 h_step_54475
  set aux_sym_2741 : aux_sym_1797 → aux_sym_8728 E.w.D E.top := E.zmodDef_105 r aux_sym_1535 H E.top with hXs
  have h_step_18771 : AuxNs2909 aux_sym_2741 := aux_lem_15968 E r h_step_32667 h_step_55615 aux_sym_1535 H h_step_826
  have h_step_54198 : auxDef_10189 aux_sym_2741 (aux_sym_352 aux_sym_1535 H) := by
    intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hres : ∀ j, E.aux_sym_81 r aux_sym_1535 ω j = E.aux_sym_81 r aux_sym_1535 ω' j := fun j => by rw [aux_lem_823, aux_lem_823, h1]
    funext j
    simp only [aux_sym_2741, AuxNs3964.zmodDef_105, hres j, h2]
  have hres : aux_sym_297 (fun o => E.aux_sym_81 r aux_sym_2741 o ≠ E.aux_sym_81 r X o) ≤ E.sc.τ / 16 := by
    refine (AuxNs1721.aux_le_lem_3747 (fun o aux_sym_8036 => ?_)).trans (h_step_34111.trans hA)
    by_contra hc
    push_neg at hc
    exact aux_sym_8036 ((aux_eq_lem_891 E r h_step_32667 aux_sym_1535 H o).trans (aux_eq_lem_15983 E r aux_sym_1535 X o hc))
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨hm, hmn, E.g, E.aux_sym_7415, E.fld_2971, ha⟩
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hcR
  have hτ2 : E.sc.τ / 16 ≤ E.sc.τ / 2 := by linarith [E.sc.aux_sym_3445]
  have aux_sym_9271 : dist (E.aux_sym_74 a q X) (E.aux_sym_74 a Ω aux_sym_1535) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.dist_le_lem_162 _ _).trans (E.ℛ.dist_le_lem_229 hc1 aux_sym_7163 h_step_37499 h_step_32257 hX h_step_48109 ?_)
    refine (AuxNs1721.aux_le_lem_3747 (fun o aux_sym_8036 => ?_)).trans (h_step_34111.trans (hA.trans hτ2))
    by_contra hc
    push_neg at hc
    exact aux_sym_8036 (aux_eq_lem_13839 E X aux_sym_1535 o (fun j => (hc j).symm))
  have aux_sym_2930 : dist (E.aux_sym_74 a (Ω * M) (MeasureGaloisNs42.lift aux_sym_1535 V)) (E.aux_sym_74 a E.top aux_sym_1849) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.dist_le_lem_162 _ _).trans (E.ℛ.dist_le_lem_229 hc1 aux_sym_7163 h_step_44667 h_step_3440 hLU h_step_930 ?_)
    refine (AuxNs1721.aux_le_lem_3747 (fun o aux_sym_8036 => ?_)).trans (h_step_43782.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    exact aux_sym_8036 (aux_eq_lem_13839 E _ aux_sym_1849 o (fun j => (hc j).symm))
  have hstop : E.AuxNs421 m r E.top := ⟨hs.1.trans (by exact_mod_cast h_step_20738), hs.2.1.trans h_step_20738, Or.inr rfl⟩
  have h_step_31698 := hRT hstop aux_sym_1849 H h_step_54475
  have h_step_47397 : AuxNs2909 (E.aux_decl_914 r aux_sym_1849 H) := aux_lem_15968 E r h_step_32667 h_step_52954 aux_sym_1849 H h_step_54475
  have h_step_6757 : dist (E.aux_sym_74 a E.top (E.aux_decl_914 r aux_sym_1849 H)) (E.aux_sym_74 a E.top aux_sym_2741) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.dist_le_lem_162 _ _).trans (E.ℛ.dist_le_lem_229 hc1 aux_sym_7163 h_step_3440 h_step_3440 h_step_47397 h_step_18771 ?_)
    refine (AuxNs1721.aux_le_lem_3747 (fun o aux_sym_8036 => ?_)).trans (h_step_43782.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    have hr' : E.aux_sym_81 r aux_sym_1849 o = E.aux_sym_81 r aux_sym_1535 o :=
      (aux_eq_lem_15983 E r aux_sym_1849 (MeasureGaloisNs42.lift aux_sym_1535 V) o hc).trans (aux_eq_lem_6552 E r h_step_55615 aux_sym_1535 V o)
    have h_step_44515 : E.aux_decl_914 r aux_sym_1849 H o = aux_sym_2741 o := by
      funext j
      simp only [aux_sym_2741, AuxNs3964.aux_decl_914, AuxNs3964.zmodDef_105, hr']
    exact aux_sym_8036 (by simp only [AuxNs305.AuxNs1686.algHomDef_175, h_step_44515])
  have he1 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k₁ + 1))⁻¹ := aux_le_lem_3033 E (by omega) hZT
  have aux_sym_5187 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 1))⁻¹ := aux_le_lem_3033 E (by omega) hZT
  have h_step_52626 : (3 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_18966 : dist (E.aux_sym_74 a (Ω * M) (MeasureGaloisNs42.lift aux_sym_1535 V)) (E.aux_sym_74 a E.top aux_sym_2741) ≤ (E.Z ^ k₁)⁻¹ := by
    calc dist (E.aux_sym_74 a (Ω * M) (MeasureGaloisNs42.lift aux_sym_1535 V)) (E.aux_sym_74 a E.top aux_sym_2741)
        ≤ dist (E.aux_sym_74 a (Ω * M) (MeasureGaloisNs42.lift aux_sym_1535 V)) (E.aux_sym_74 a E.top aux_sym_1849) +
            dist (E.aux_sym_74 a E.top aux_sym_1849) (E.aux_sym_74 a E.top (E.aux_decl_914 r aux_sym_1849 H)) +
            dist (E.aux_sym_74 a E.top (E.aux_decl_914 r aux_sym_1849 H)) (E.aux_sym_74 a E.top aux_sym_2741) := dist_triangle4 _ _ _ _
      _ ≤ 3 * (E.Z ^ (k₁ + 1))⁻¹ := by linarith
      _ ≤ (E.Z ^ k₁)⁻¹ := aux_le_lem_6928 h_step_52626 k₁
  have hcan := hC E (hE.mono (by omega)) m a hm h_step_38147 hmn ha Ω M E.top h_step_32257 h_step_44667 h_step_3440 h_step_50113 aux_sym_1535 V H aux_sym_2741 h_step_10446 h_step_54198
    h_step_18771 h_step_18966
  refine ⟨aux_sym_2741, h_step_18771, hres, ?_⟩
  have h3 := aux_le_lem_6928 h_step_52626 k
  have hpos : 0 ≤ (E.Z ^ (k + 1))⁻¹ := by positivity
  calc dist (E.aux_sym_74 a q X) (E.aux_sym_74 a E.top aux_sym_2741) ≤ dist (E.aux_sym_74 a q X) (E.aux_sym_74 a Ω aux_sym_1535) + dist (E.aux_sym_74 a Ω aux_sym_1535) (E.aux_sym_74 a E.top aux_sym_2741) :=
        dist_triangle _ _ _
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end aux_sym_10207.AuxNs3964.AuxNs5104

end

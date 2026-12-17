module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe169
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureGaloisNumberFieldEq36
public import Proofs.Measure.MeasureGaloisNumberField11
public import Proofs.Measure.MeasureGaloisNumberFieldEq76

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs74
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_eq_of_zmod_lem_2 {D O : Type} [Fintype D] [CommRing O] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : D → ZMod q) (hx : ∀ j, x j ≠ 0) :
    aux_sym_1850 b (-x) = -aux_sym_1850 b x + ∑ j, (q : ℤ) • b j := by
  simp only [aux_sym_9833.Field.aux_sym_1850]
  have h : ∀ j, (((-x) j).val : ℤ) = (q : ℤ) - ((x j).val : ℤ) := by
    intro j
    have aux_sym_6589 : ((-x) j).val = q - (x j).val := by
      rw [Pi.neg_apply]
      haveI : NeZero (x j) := ⟨hx j⟩
      exact ZMod.val_neg_of_ne_zero (x j)
    rw [aux_sym_6589, Nat.cast_sub (ZMod.val_le (x j))]
  simp only [h, sub_smul, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 800000 in
theorem dist_le_lem_285 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ} (R : AuxNs205 w sc c B)
    {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (hz : aux_sym_297 (fun o => ∃ j, X o j = 0) ≤ sc.τ / 8) :
    dist (R.aux_sym_3555 a q (fun o => -X o)) (R.aux_sym_3555 a q X) ≤ sc.e * sc.T ^ 2 := by
  have hXZ : AuxNs2909 (aux_sym_352 X (fun _ : aux_sym_1797 => ())) :=
    aux_sym_1069.aux_lem_17925 hX (Equiv.prodPUnit (aux_sym_8728 w.D q)).symm
  have hX' : AuxNs2909 (fun o => -X o) := aux_sym_1069.aux_lem_17925 hX (Equiv.neg (aux_sym_8728 w.D q))
  have hU : AuxNs2909 (fun _ : aux_sym_1797 => ()) := aux_sym_1069.aux_sym_10511 hXZ
  have hH : H (fun _ : aux_sym_1797 => ()) ≤ sc.T ^ 2 := by
    rw [AuxNs2909.H hU]; simp only [Fintype.card_unit, Nat.cast_one, Real.log_one]; positivity
  have hpr : aux_sym_297 (fun o => w.algHomDef_175 1 (fun o => -X o) o ≠ (-1 : 𝓞 L) * w.algHomDef_175 1 X o +
      ∑ j, (q : ℤ) • w.aux_decl_33 1 j) ≤ sc.τ / 8 := by
    refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 ?_) hz
    intro o ho
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    apply ho
    change aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (-X o) = -1 * aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (X o) + ∑ j, (q : ℤ) • w.aux_decl_33 1 j
    rw [sum_eq_of_zmod_lem_2 (w.aux_decl_33 1) (X o) aux_sym_8036, neg_one_mul]
  have h := R.dist_le_lem_210 hc ha hq hq hXZ hX' hH (-1) (Or.inr (Or.inl rfl))
    (fun _ : Unit => ∑ j, (q : ℤ) • w.aux_decl_33 1 j) hpr
  simpa only [aux_eq_zero_lem_579, aux_sym_4274] using h

theorem aux_eq_zero_lem_174 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ (e : ℕ) (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)),
    AuxNs2909 X → aux_sym_297 (fun o => ∃ j, X o j = 0) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e X hX => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have h_step_42166 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.aux_sym_7415.1
  obtain ⟨-, -, h_step_49283, h_step_38957, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by norm_num) hcR
  have h_step_6004 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_step_49283
  have aux_sym_989 : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_step_38957
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    simp only [AuxNs3964.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.aux_sym_10850
    have aux_sym_5406 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have aux_sym_5944 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_step_17523 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_step_33477 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h_step_47604 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ aux_sym_989.le
    rwa [inv_mul_cancel₀ aux_sym_989.ne'] at this
  have hPe : 1 ≤ E.P ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
  have h_step_4337 : (E.Υ : ℝ) ^ 2 ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_left _ hPe
    exact_mod_cast this
  have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
  have aux_sym_5010 : 2 ≤ E.P ^ e * E.Υ ^ 2 := by
    have h4 : (100 : ℝ) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 4]
    have : (2 : ℝ) ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have aux_sym_3753 : (1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  haveI : NeZero (1 : ZMod (E.P ^ e * E.Υ ^ 2)) := ⟨fun h => by rw [h, ZMod.val_zero] at aux_sym_3753; exact absurd aux_sym_3753 (by norm_num)⟩
  have hneg1 : (-1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = E.P ^ e * E.Υ ^ 2 - 1 := by
    rw [ZMod.val_neg_of_ne_zero, aux_sym_3753]
  have himp : ∀ o, (∃ j, X o j = 0) →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val := by
    rintro o ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, zero_sub, hneg1]
  refine (aux_sym_9833.MeasureZmodNs130.aux_le_lem_3112 himp).trans ?_
  refine (aux_sym_9833.Field.MatrixZmodNs3.sum_le_lem_240 _ _).trans ?_
  have hj : ∀ j, aux_sym_297 (fun o => E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val) ≤
      1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    intro j
    have h_step_22776 : AuxNs2909 (fun o => X o j - 1) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 2)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have h1 := AuxNs2909.comp hX (aux_lem_30302 _ hs)
      have h2 := aux_sym_1069.aux_lem_17925 h1 (Equiv.subRight (1 : ZMod (E.P ^ e * E.Υ ^ 2)))
      convert h2 using 1
      funext o
      rfl
    have := aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_30 h_step_22776 (E.P ^ e * E.Υ ^ 2 - 1)
    rwa [Nat.sub_sub_self (by omega), Nat.cast_one] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_48149 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast h_step_42166
  calc (Fintype.card E.w.D : ℝ) * (1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ))
        ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) (h_step_33477.trans h_step_4337)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_step_47604 (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

theorem aux_lem_20337 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (aux_sym_8919 : r ≤ e)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (H H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (hU : AuxNs2909 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.auxDef_4480 (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X)
      (fun ω j => -X ω j) T) := by
  have h0 : AuxNs2909 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) :=
    aux_sym_1069.aux_sym_9113 (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU
  have hp := MeasureGaloisNs151.aux_lem_24174 E r e X Y H T aux_sym_8919 h0
  let f : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × (aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → aux_sym_8728 E.w.D (E.P ^ e))) ≃
      aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) × aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → aux_sym_8728 E.w.D (E.P ^ e)) :=
    { toFun := fun p => (p.2.1, -p.1, p.2.2)
      invFun := fun p => (-p.2.1, p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact AuxNs2492.aux_lem_20858 E _ _ T (aux_sym_1069.aux_lem_17925 hp f)

theorem aux_eq_lem_16467 (E : AuxNs3964 L) {r e : ℕ} (aux_sym_8919 : r ≤ e) (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2))
    (H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (o : aux_sym_1797) :
    E.aux_sym_81 r (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) o = E.aux_sym_81 r (fun ω j => -X ω j) o := by
  have h_step_44035 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ aux_sym_8919) _
  funext j
  conv_lhs => rw [MeasureGaloisNs80.zmod_eq_lem_172]
  simp only [AuxNs3964.zmodDef_105]
  rw [AuxNs2492.aux_eq_lem_55 h_step_44035, map_natCast]
  push_cast
  rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

end aux_sym_10207.AuxNs3964.MeasureGaloisNs74

namespace aux_sym_10207.AuxNs3964.AuxNs1842
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem dist_card_le_lem_6 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : aux_sym_4209 L) (b : ι → aux_sym_4209 L)
      (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
      (H H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.AuxNs2627 m s₀ (E.P ^ e) → E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.AuxNs2627 m (b z) (E.P ^ e)) →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₀ → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (b z)) →
      E.AuxNs421 m r (E.P ^ e) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) →
      AuxNs2909 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))
          (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_step_14193⟩ := AuxNs3964.dist_card_le_lem_8 (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, hz⟩ := MeasureGaloisNs74.aux_eq_zero_lem_174 (L := L)
  obtain ⟨c₃, he⟩ := AuxNs5876.aux_le_lem_9489 (L := L) (k + 1)
  refine ⟨k', max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ aux_sym_8919 _ hF0 h_step_11043 _ h_step_9390
    h_step_9688 h_step_12408 hR1 hRb hS aux_sym_2784 hU => ?_⟩
  have hc : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have h_step_50822 : E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, h_step_9390.2.2.2.2⟩
  have hS2 : E.AuxNs421 m r (E.P ^ e * E.Υ ^ 2) := AuxNs2492.aux_lem_20384 E hS aux_sym_2784
  have hJ1 := AuxNs2492.aux_lem_18389 E aux_sym_8919 X Y H H' T hU
  have hJ2 := MeasureGaloisNs74.aux_lem_20337 E aux_sym_8919 X Y H H' T hU
  have h_step_19518 : ∀ i, E.AuxNs2627 m (AuxNs2492.aux_sym_10778 s₁ s₀ b i)
      (AuxNs2492.aux_sym_9137 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_step_9390
    · exact h_step_50822
    · exact h_step_9688 z
  have h_step_52123 : ∀ i, E.AuxNs2627 m (AuxNs2492.aux_sym_10778 s₁ s₀ b i)
      (AuxNs2492.aux_sym_9137 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_step_9390
    · exact h_step_11043
    · exact h_step_9688 z
  have h1 : dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.aux_sym_3555 s₀ _ (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))
      (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.aux_sym_3555 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [AuxNs2492.aux_lem_33504 E m s₁ s₀ b _ _ _ _ _ T h_step_19518 hJ1, AuxNs2492.aux_lem_33504 E m s₁ s₀ b _ _ _ _ _ T h_step_52123 hJ2]
    refine h_step_14193 E (hE.mono (by omega)) m r _ _ _ _ _ (AuxNs2492.aux_lem_451 E hcard) h_step_19518 h_step_52123 ?_ ?_ ?_ hJ1 hJ2 ?_
    · rintro (_ | _ | z)
      · exact hR1
      · exact h_step_12408
      · exact hRb z
    · rintro (_ | _ | z)
      · exact aux_sym_2784
      · exact aux_sym_2784
      · exact hS
    · rintro (_ | _ | z)
      · exact aux_sym_2784
      · exact hS2
      · exact hS
    · intro i
      have hτ : 0 < E.sc.τ := E.sc.aux_sym_3445
      have h0 : ∀ o, E.aux_sym_81 r (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e)
          (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
          E.aux_sym_81 r (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o := by
        intro o
        rcases i with _ | _ | z
        · rfl
        · exact MeasureGaloisNs74.aux_eq_lem_16467 E aux_sym_8919 X H' o
        · rfl
      have h_step_51736 : (fun o => E.aux_sym_81 r (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e)
          (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
          E.aux_sym_81 r (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o) = fun _ => False := by
        funext o
        simp only [h0 o, ne_eq, not_true_eq_false]
      rw [h_step_51736]
      simp only [aux_sym_297, Set.ofPred_false, measureReal_empty]
      linarith
  have hX : AuxNs2909 X := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_9113
    (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU)
  have hn := MeasureGaloisNs74.dist_le_lem_285 E.ℛ hc (AuxNs2492.aux_lem_33213 E h_step_11043) h_step_11043.2.2.2.2 hX
    (hz E (hE.mono (by omega)) e X hX)
  have h2 : dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.aux_sym_3555 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))
      (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T)) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _).trans ?_
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hn
  have h3 := he E (hE.mono (by omega))
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hfin : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have hu : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    have hzi : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    nlinarith
  linarith [dist_triangle
    (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.aux_sym_3555 s₀ _ (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))
    (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.aux_sym_3555 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))
    (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))]

end aux_sym_10207.AuxNs3964.AuxNs1842

end

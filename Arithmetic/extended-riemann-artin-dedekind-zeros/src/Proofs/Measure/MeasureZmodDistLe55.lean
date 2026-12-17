module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.General.LogLe70
public import Proofs.Measure.MeasureZmodLog11
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasureZmodDistLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 AuxNs4868

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem zmod_dist_le_of_log_lem_12 {q' : ℕ} [NeZero q'] (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc) (_J : w.AuxNs3805 sc Q a) {ζ : ZmodDistLogStruct2 w sc q a} {ζ' : ZmodDistLogStruct2 w sc q' a}
    (hζ : ZmodNnrealStruct ζ) (hζ' : ZmodNnrealStruct ζ') {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'}
    (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z)
      (ζ'.Y X' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤ aux_decl_302 sc 2 := by
  classical
  obtain ⟨h_step_49552, he, h_step_41636⟩ := log_le_lem_289 hT h_step_49029
  set W := w.A.toAuxStruct53 with hW
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_53183 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_22689 : (q' : ℝ) ≤ q := by nlinarith
  have h_step_39818 : q' ≤ q := by exact_mod_cast h_step_22689
  have h_step_3981 : (q : ℝ) ≤ Q := by nlinarith
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q := le_trans (by nlinarith) hQ
  have h_step_7959 : Real.log q ≤ Real.log Q := Real.log_le_log aux_sym_2439 h_step_3981
  have h_step_37124 : Real.log (Fintype.card (ZMod Q × ZMod q)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne q)]
    linarith
  set c : aux_sym_1797 → ZMod q × ZMod q' := aux_sym_352 Z X' with h_step_12036
  have hcU : AuxNs2909 c := h_step_24688
  have aux_sym_5944 : AuxNs2909 Z := aux_sym_1069.aux_sym_9113 hcU
  have h_step_26322 : Indep Z X' := ((aux_sym_3104).1 hcU).2.2
  obtain ⟨B, hB, hBc⟩ := aux_lem_9289 (ZMod Q) hcU.1
  set X : aux_sym_1797 → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with h_step_33328
  have h_step_18364 : auxDef_10189 X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have h_step_36681 : AuxNs2909 X :=
    (Indep.aux_sym_4519 aux_sym_5944 h_step_26322 fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)).1
  have h_step_21898 := Indep.aux_sym_4519 hB hBc fun y : ZMod q × ZMod q' => Equiv.addRight ((y.1.val : ℕ) : ZMod Q)
  set B' : aux_sym_1797 → ZMod Q := fun o => B o + ((Z o).val : ZMod Q) with h_step_25892
  have h_step_38018 : AuxNs2909 B' := h_step_21898.1
  have h_step_19327 : Indep B' c := h_step_21898.2
  have h_step_36835 := Indep.aux_sym_4519 hB hBc fun y : ZMod q × ZMod q' =>
    Equiv.addRight (((y.1.val : ℕ) : ZMod Q) + ((y.2.val : ℕ) : ZMod Q) -
      (((y.1 + ((y.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q))
  set B₁ : aux_sym_1797 → ZMod Q := fun o => B o + (((Z o).val : ZMod Q) + ((X' o).val : ZMod Q) - ((X o).val : ZMod Q))
    with h_step_29257
  have h_step_14309 : AuxNs2909 B₁ := h_step_36835.1
  have h_step_41601 : Indep B₁ c := h_step_36835.2
  have hU : aux_sym_76 B₁ (aux_sym_1850 X) = aux_sym_76 B' (aux_sym_1850 X') := by
    funext o
    simp only [aux_sym_76, aux_sym_1850, B₁, B', Int.cast_natCast]
    ring
  have h_step_7272 : Indep B₁ Z := Indep.mono h_step_41601 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 Z X')
  have h_step_55531 : Indep B' Z := Indep.mono h_step_19327 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 Z X')
  have h_step_48029 := (aux_sym_9780 (W := W) h_step_7272).1
  have h_step_50296 := (aux_sym_9780 (W := W) h_step_55531).1
  have sY := Indep.aux_sym_4519 h_step_14309 h_step_7272 fun z : ZMod q => Equiv.addRight ((z.val : ℕ) : ZMod Q)
  set Y₁ : aux_sym_1797 → ZMod Q × ZMod q := aux_sym_352 (fun o => B₁ o + ((Z o).val : ZMod Q)) Z with h_step_1081
  have h_step_53171 : AuxNs2909 Y₁ := (aux_sym_3104).2 ⟨sY.1, aux_sym_5944, sY.2⟩
  have h_step_52159 : AuxNs2909 (aux_sym_352 B' Z) := (aux_sym_3104).2 ⟨h_step_38018, aux_sym_5944, h_step_55531⟩
  have h_step_32220 : aux_sym_9505 W (aux_sym_352 B₁ Z) = aux_sym_9505 W Y₁ := by
    apply aux_eq_lem_12077
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Y₁] at h1 h2
      rw [h2] at h1
      show (B₁ ω, Z ω) = (B₁ ω', Z ω')
      rw [add_right_cancel h1, h2]
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B₁ ω' + ((Z ω').val : ZMod Q), Z ω')
      rw [h1, h2]
  set A : Finset (ZMod q) := Finset.univ.filter (fun z : ZMod q => q - q' ≤ z.val) with hA
  have h_step_26132 : A.card ≤ q' := by
    have := Finset.card_le_card_of_injOn (s := A) (t := Finset.range q') (fun z : ZMod q => z.val - (q - q'))
      (by
        intro z hz
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_coe, Finset.mem_range]
        have := ZMod.val_lt z
        omega)
      (by
        intro z hz z' hz' h
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
        apply ZMod.val_injective
        simp only at h
        omega)
    simpa using this
  have aux_sym_398 : ∀ ω, Y₁ ω ≠ aux_sym_352 B' Z ω → Z ω ∈ A := by
    intro ω aux_sym_8036
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    rw [not_le] at hlt
    apply aux_sym_8036
    have h_step_44659 : (X' ω).val < q' := ZMod.val_lt _
    have hsum : (Z ω).val + (X' ω).val < q := by omega
    have h_step_53184 : (X ω).val = (Z ω).val + (X' ω).val := by
      simp only [X]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le h_step_44659 h_step_39818),
        Nat.mod_eq_of_lt hsum]
    show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B' ω, Z ω)
    refine Prod.ext ?_ rfl
    show B₁ ω + ((Z ω).val : ZMod Q) = B' ω
    simp only [B₁, B', h_step_53184, Nat.cast_add]
    ring
  have hpr : aux_sym_297 (fun ω => Y₁ ω ≠ aux_sym_352 B' Z ω) ≤ (sc.T ^ 4)⁻¹ := by
    have h4 : (q' : ℝ) ≤ (sc.T ^ 4)⁻¹ * q := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hq
    have h_step_30459 : (A.card : ℝ) ≤ q' := by exact_mod_cast h_step_26132
    calc aux_sym_297 (fun ω => Y₁ ω ≠ aux_sym_352 B' Z ω) ≤ aux_sym_297 (fun ω => Z ω ∈ A) := aux_sym_4249.AuxNs1028.AuxNs1232.aux_le_lem_3747 aux_sym_398
      _ ≤ A.card / Fintype.card (ZMod q) := aux_sym_4249.AuxNs1028.AuxNs1232.card_le_of_finset_lem_64 aux_sym_5944 A
      _ ≤ (sc.T ^ 4)⁻¹ := by
        rw [ZMod.card, div_le_iff₀ aux_sym_2439]
        linarith
  have h_step_30736 : sc.T ≤ sc.T ^ 4 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have hτ2 : (sc.T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_step_26612 := dist_le_of_log_card_lem_3 W h_step_53171.1 h_step_52159.1 hpr hτ2 h_step_37124
  have h_step_39676 : aux_sym_2300 (sc.T ^ 4)⁻¹ sc.T ≤ 3 * sc.T⁻¹ := by
    apply aux_le_lem_1205 (by positivity) (by positivity) hτ2
    · rw [inv_pow]
      have := inv_pos.2 (pow_pos aux_sym_4786 4)
      linarith
    · apply aux_le_lem_844 (by positivity) aux_sym_4786.le
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_32222 : dist (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W Z) (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W Z) ≤ 6 / sc.T := by
    rw [← h_step_48029, ← h_step_50296, h_step_32220]
    calc _ ≤ 2 * aux_sym_2300 (sc.T ^ 4)⁻¹ sc.T := h_step_26612
      _ ≤ 2 * (3 * sc.T⁻¹) := by linarith
      _ = 6 / sc.T := by ring
  exact (aux_sym_216 h_step_49552 he h_step_41636 hQ hQ' h_step_37124 _J hζ hζ' hcU h_step_36681 h_step_18364 h_step_14309 h_step_41601 h_step_38018 h_step_19327 hU h_step_32222).trans
    (aux_le_lem_5601 sc.T hT.1 le_rfl)

theorem zmod_dist_le_of_log_lem_8 {q' r : ℕ} [NeZero q'] [NeZero r] [NeZero (q' * r)]
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q' * r) (hQ : ((q' * r : ℕ) : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc) (_J : w.AuxNs3805 sc Q a) {ζ : ZmodDistLogStruct2 w sc (q' * r) a}
    {ζ' : ZmodDistLogStruct2 w sc q' a} (hζ : ZmodNnrealStruct ζ) (hζ' : ZmodNnrealStruct ζ') {V : aux_sym_1797 → ZMod r} {D : aux_sym_1797 → ZMod q'}
    (h_step_23407 : AuxNs2909 fun o => (V o, D o)) :
    dist (ζ.Y (fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r))) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 V)
      (ζ'.Y D ⊞₂ aux_sym_9505 w.A.toAuxStruct53 V) ≤ aux_decl_302 sc 2 := by
  classical
  obtain ⟨h_step_49552, he, h_step_41636⟩ := log_le_lem_289 hT h_step_49029
  set W := w.A.toAuxStruct53 with hW
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  have h_step_39069 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have h_step_16341 : ((q' * r : ℕ) : ℝ) = (q' : ℝ) * r := by push_cast; ring
  rw [h_step_16341] at hQ
  have h_step_32374 : (q' : ℝ) ≤ q' * r := le_mul_of_one_le_right (by linarith) hr1
  have h_step_35530 : (r : ℝ) ≤ q' * r := le_mul_of_one_le_left (by linarith) h_step_39069
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right h_step_32374 (by positivity)) hQ
  have h_step_36931 : (r : ℝ) ≤ Q := le_trans (h_step_35530.trans (le_mul_of_one_le_right (by positivity) h_step_53901)) hQ
  have aux_sym_5417 : Real.log (Fintype.card (ZMod Q × ZMod r)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne r)]
    have := Real.log_le_log (by linarith) h_step_36931
    linarith
  rw [← h_step_16341] at hQ
  set c : aux_sym_1797 → ZMod r × ZMod q' := aux_sym_352 V D with h_step_12036
  have hcU : AuxNs2909 c := h_step_23407
  have hV : AuxNs2909 V := aux_sym_1069.aux_sym_9113 hcU
  obtain ⟨B, hB, hBc⟩ := aux_lem_9289 (ZMod Q) hcU.1
  have hlt : ∀ (v : ZMod r) (d : ZMod q'), q' * v.val + d.val < q' * r := by
    intro v d
    have h1 := ZMod.val_lt d
    have h2 : v.val + 1 ≤ r := ZMod.val_lt v
    calc q' * v.val + d.val < q' * v.val + q' := by omega
      _ = q' * (v.val + 1) := by ring
      _ ≤ q' * r := Nat.mul_le_mul_left _ h2
  set f : ZMod r × ZMod q' → ZMod (q' * r) := fun y => ((q' * y.1.val + y.2.val : ℕ) : ZMod (q' * r))
    with hf
  have h_step_5558 : ∀ y, (f y).val = q' * y.1.val + y.2.val := fun y => by
    simp only [f]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt y.1 y.2)]
  have hfinj : Function.Injective f := by
    intro y y' h
    have h_step_27720 : 0 < q' := Nat.pos_of_ne_zero (NeZero.ne q')
    have e : q' * y.1.val + y.2.val = q' * y'.1.val + y'.2.val := (h_step_5558 y).symm.trans (h ▸ h_step_5558 y')
    have aux_sym_8738 : y.2.val = y'.2.val := by
      have e' : y.1.val * q' + y.2.val = y'.1.val * q' + y'.2.val := by rw [mul_comm _ q', mul_comm _ q']; exact e
      have := congrArg (· % q') e'
      rwa [Nat.mul_add_mod_of_lt (ZMod.val_lt _), Nat.mul_add_mod_of_lt (ZMod.val_lt _)] at this
    have aux_sym_10896 : y.1.val = y'.1.val := by
      have := congrArg (· / q') e
      rwa [Nat.mul_add_div h_step_27720, Nat.mul_add_div h_step_27720, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at this
    exact Prod.ext (ZMod.val_injective _ aux_sym_10896) (ZMod.val_injective _ aux_sym_8738)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [ZMod.card, mul_comm]⟩
  set X : aux_sym_1797 → ZMod (q' * r) := fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r)) with h_step_33328
  have h_step_36681 : AuxNs2909 X := aux_sym_1069.aux_lem_17925 hcU (Equiv.ofBijective f hfbij)
  have h_step_53184 : ∀ o, (X o).val = q' * (V o).val + (D o).val := fun o => h_step_5558 (V o, D o)
  have h_step_18364 : auxDef_10189 X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have h_step_21898 := Indep.aux_sym_4519 hB hBc fun y : ZMod r × ZMod q' => Equiv.addRight ((q' * y.1.val : ℕ) : ZMod Q)
  set B' : aux_sym_1797 → ZMod Q := fun o => B o + ((q' * (V o).val : ℕ) : ZMod Q) with h_step_25892
  have h_step_38018 : AuxNs2909 B' := h_step_21898.1
  have h_step_19327 : Indep B' c := h_step_21898.2
  have hU : aux_sym_76 B (aux_sym_1850 X) = aux_sym_76 B' (aux_sym_1850 D) := by
    funext o
    show B o + (((X o).val : ℤ) : ZMod Q) = (B o + ((q' * (V o).val : ℕ) : ZMod Q)) + (((D o).val : ℤ) : ZMod Q)
    rw [h_step_53184 o]
    push_cast
    ring
  have h_step_36524 : Indep B V := Indep.mono hBc (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 V D)
  have h_step_43904 : Indep B' V := Indep.mono h_step_19327 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 V D)
  have hδ : dist (aux_sym_9505 W B ⊞₂ aux_sym_9505 W V) (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W V) ≤ 0 := by
    rw [← (aux_sym_9780 (W := W) h_step_36524).1, ← (aux_sym_9780 (W := W) h_step_43904).1]
    have hcg : aux_sym_9505 W (aux_sym_352 B V) = aux_sym_9505 W (aux_sym_352 B' V) := by
      apply aux_eq_lem_12077
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [B'] at h1 h2
        rw [h2] at h1
        show (B ω, V ω) = (B ω', V ω')
        rw [add_right_cancel h1, h2]
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        show (B ω + ((q' * (V ω).val : ℕ) : ZMod Q), V ω) = (B ω' + ((q' * (V ω').val : ℕ) : ZMod Q), V ω')
        rw [h1, h2]
    rw [hcg, dist_self]
  exact (aux_sym_216 h_step_49552 he h_step_41636 hQ hQ' aux_sym_5417 _J hζ hζ' hcU h_step_36681 h_step_18364 hB hBc h_step_38018 h_step_19327 hU hδ).trans
    (aux_le_lem_5601 sc.T hT.1 (by positivity))

end aux_sym_10207.aux_sym_7357

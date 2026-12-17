module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureZmodFinset8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_9833.AuxNs5438

theorem zmod_sqrt_le_lem_2 {q b k q₀ q' : ℕ} [NeZero q] [NeZero q₀] [NeZero q'] (hb : 2 ≤ b) (hbq : b ^ 4 ≤ q)
    (hq₀ : q₀ = Nat.sqrt q * b) (hq' : q' = q / Nat.sqrt q) {L : aux_sym_1797 → ZMod q} (hL : AuxNs2909 L) :
    ∃ (X : aux_sym_1797 → ZMod q₀) (Y : aux_sym_1797 → ZMod q'), AuxNs2909 (aux_sym_352 X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ b → ∃ E E₀ : aux_sym_1797 → ZMod m,
        AuxNs2909 (aux_sym_352 E E₀) ∧ Indep E₀ (aux_sym_352 (aux_sym_1850 L) E) ∧
        aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 L) ω) ≤ (m : ℝ) / q ∧
        aux_sym_297 (fun ω => E₀ ω ≠ aux_sym_4713 m (aux_sym_1850 Y) ω) ≤ 3 * (m : ℝ) / b ∧
        ∀ v : ℕ, v ≤ k → aux_sym_297 (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X fun ω' => -(v : ℤ) * aux_sym_1850 Y ω')) ω) ≤ (6 * (m : ℝ) + 2 * k) / b := by
  classical
  set Q := Nat.sqrt q with h_step_49587
  have h_step_34045 : b ^ 2 * b ^ 2 ≤ q := by
    calc b ^ 2 * b ^ 2 = b ^ 4 := by ring
      _ ≤ q := hbq
  have h_step_45254 : b ^ 2 ≤ Q := Nat.le_sqrt.2 h_step_34045
  have h_step_51704 : b ≤ b ^ 2 := by nlinarith
  have h_step_53993 : b ≤ Q := le_trans h_step_51704 h_step_45254
  have h_step_2166 : Q * Q ≤ q := Nat.sqrt_le q
  have h_step_53135 : 4 ≤ Q := by nlinarith
  have h_step_46539 : Q ≤ q' := by rw [hq']; exact (Nat.le_div_iff_mul_le (by omega)).2 h_step_2166
  have h_step_39112 : Q * q' ≤ q := by rw [hq']; exact Nat.mul_div_le q Q
  have h_step_17812 : q' ≤ 2 * Q := by
    rw [hq']
    apply Nat.div_le_of_le_mul
    have := Nat.lt_succ_sqrt q
    rw [← h_step_49587, Nat.succ_eq_add_one] at this
    nlinarith
  haveI : NeZero b := ⟨by omega⟩
  haveI : NeZero Q := ⟨by omega⟩
  obtain ⟨I, hI⟩ := hL.1
  obtain ⟨C, aux_sym_3215, h_step_21744, h_step_44638, h_step_39349⟩ := aux_lem_31689 (ZMod b) I
  have h_step_41877 := aux_sym_10659 h_step_39349
  obtain ⟨aux_sym_5369, aux_sym_6704, aux_sym_1538, h_step_41717, h_step_51628⟩ := aux_lem_31689 (ZMod Q × ZMod q') (I ∪ aux_sym_3215)
  have h_step_10057 := aux_sym_10659 h_step_51628
  have h_step_47959 := Finset.disjoint_union_left.1 aux_sym_1538
  let h_step_40875 : ℕ → ZMod Q × ZMod q' := fun v => (((v % Q : ℕ) : ZMod Q), ((v / Q : ℕ) : ZMod q'))
  have h_step_20696 : ∀ c, ∃ v, v < Q * q' ∧ h_step_40875 v = c ∧ ∀ v', v' < Q * q' → h_step_40875 v' = c → v' = v := by
    rintro ⟨a, aux_sym_1749⟩
    have ha := ZMod.val_lt a
    have hbb' := ZMod.val_lt aux_sym_1749
    refine ⟨a.val + Q * aux_sym_1749.val, by nlinarith [Nat.mul_le_mul_left Q hbb'], ?_, ?_⟩
    · simp only [h_step_40875, Prod.mk.injEq]
      constructor
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, ZMod.natCast_zmod_val]
      · rw [Nat.add_mul_div_left _ _ (by omega : 0 < Q), Nat.div_eq_of_lt ha, zero_add, ZMod.natCast_zmod_val]
    · intro v' hv' e
      simp only [h_step_40875, Prod.mk.injEq] at e
      have e1 : v' % Q = a.val := by rw [← e.1, ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega))]
      have e2 : v' / Q = aux_sym_1749.val := by rw [← e.2, ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul hv')]
      rw [← e1, ← e2, Nat.mod_add_div]
  let AB := zmodDef_302 (Q * q') 1 h_step_40875 L aux_sym_5369
  have h_step_48576 : AuxNs2909 AB := of_zmod_card_lem_3 (u := 1) (by simp [ZMod.card]) (by simpa using h_step_39112) h_step_20696 hL h_step_41717
    (of_finset_lem_76 hI h_step_10057 h_step_47959.1)
  have h_step_35913 : DependsOn AB ((I ∪ aux_sym_6704 : Finset aux_sym_247) : Set aux_sym_247) := finset_of_zmod_lem_7 _ _ _ hI h_step_10057
  let A : aux_sym_1797 → ZMod Q := fun ω => (AB ω).1
  let B : aux_sym_1797 → ZMod q' := fun ω => (AB ω).2
  have h_step_54104 : ∀ ω, (L ω).val < Q * q' → (L ω).val = (A ω).val + Q * (B ω).val := by
    intro ω h
    have h' : (L ω).val < Q * q' * 1 := by simpa using h
    simp only [A, B, AB, eq_of_zmod_lem_293 h', Nat.mod_eq_of_lt h, h_step_40875]
    rw [ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul h)]
    exact (Nat.mod_add_div _ _).symm
  let X : aux_sym_1797 → ZMod q₀ := fun ω => (((A ω).val + Q * (C ω).val : ℕ) : ZMod q₀)
  let Y : aux_sym_1797 → ZMod q' := fun ω => B ω - (((C ω).val : ℕ) : ZMod q')
  have h_step_26636 : AuxNs2909 (aux_sym_352 AB C) := aux_sym_3104.2 ⟨h_step_48576, h_step_44638, of_finset_lem_76 h_step_35913 h_step_41877 (by
    rw [Finset.disjoint_union_left]; exact ⟨h_step_21744, h_step_47959.2.symm⟩)⟩
  have hlt : ∀ (a : ZMod Q) (c : ZMod b), a.val + Q * c.val < q₀ := by
    intro a c
    rw [hq₀]
    have h1 := ZMod.val_lt a
    have h2 := ZMod.val_lt c
    nlinarith [Nat.mul_le_mul_left Q h2]
  let G : (ZMod Q × ZMod q') × ZMod b → ZMod q₀ × ZMod q' := fun x =>
    (((x.1.1.val + Q * x.2.val : ℕ) : ZMod q₀), x.1.2 - ((x.2.val : ℕ) : ZMod q'))
  have hG : Function.Injective G := by
    rintro ⟨⟨a, aux_sym_1749⟩, c⟩ ⟨⟨a', aux_sym_6002⟩, c'⟩ h
    simp only [G, Prod.mk.injEq] at h
    have e := congrArg ZMod.val h.1
    rw [ZMod.val_cast_of_lt (hlt a c), ZMod.val_cast_of_lt (hlt a' c')] at e
    have h_step_17208 : 0 < Q := by omega
    have aux_sym_10896 : a.val = a'.val := by
      have := congrArg (· % Q) e
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a),
        Nat.mod_eq_of_lt (ZMod.val_lt a')] using this
    have aux_sym_4538 : c.val = c'.val := by
      have := congrArg (· / Q) e
      simpa [Nat.add_mul_div_left _ _ h_step_17208, Nat.div_eq_of_lt (ZMod.val_lt a),
        Nat.div_eq_of_lt (ZMod.val_lt a')] using this
    have ha : a = a' := ZMod.val_injective _ aux_sym_10896
    have hc : c = c' := ZMod.val_injective _ aux_sym_4538
    subst ha hc
    have hb' : aux_sym_1749 = aux_sym_6002 := by simpa using h.2
    rw [hb']
  have hcard : Fintype.card ((ZMod Q × ZMod q') × ZMod b) = Fintype.card (ZMod q₀ × ZMod q') := by
    simp only [Fintype.card_prod, ZMod.card, hq₀]
    ring
  let h_step_37178 := Equiv.ofBijective G ((Fintype.bijective_iff_injective_and_card G).2 ⟨hG, hcard⟩)
  refine ⟨X, Y, aux_lem_17925 h_step_26636 h_step_37178, ?_⟩
  intro m _ hmb
  have hm0 : 0 < m := NeZero.pos m
  obtain ⟨aux_sym_8988, h_step_27324, h_step_9963, h_step_4752, h_step_630⟩ := aux_lem_31689 (ZMod m) (I ∪ aux_sym_3215 ∪ aux_sym_6704)
  have h_step_46435 := aux_sym_10659 h_step_630
  obtain ⟨FC, JD, h_step_45764, h_step_19555, h_step_44132⟩ := aux_lem_31689 (ZMod m) (I ∪ aux_sym_3215 ∪ aux_sym_6704 ∪ h_step_27324)
  have h_step_8030 := aux_sym_10659 h_step_44132
  let h_step_10354 : ℕ → ZMod m := fun v => (v : ZMod m)
  have h_step_38366 : ∀ c : ZMod m, ∃ v, v < m ∧ h_step_10354 v = c ∧ ∀ v', v' < m → h_step_10354 v' = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    have h := ZMod.val_cast_of_lt hv'
    rw [← e]
    exact h.symm
  let E := zmodDef_302 m (q / m) h_step_10354 L aux_sym_8988
  let AuxStruct76 := zmodDef_302 m (b / m) h_step_10354 C FC
  let E₀ : aux_sym_1797 → ZMod m := fun ω => (((B ω).val : ℕ) : ZMod m) - AuxStruct76 ω
  have hIE : Disjoint I h_step_27324 := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) h_step_9963
  have hCD : Disjoint aux_sym_3215 JD := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) h_step_45764
  have h_step_50981 : AuxNs2909 E := of_zmod_card_lem_3 (ZMod.card m) (Nat.mul_div_le q m) h_step_38366 hL h_step_4752
    (of_finset_lem_76 hI h_step_46435 hIE)
  have h_step_23868 : AuxNs2909 AuxStruct76 := of_zmod_card_lem_3 (ZMod.card m) (Nat.mul_div_le b m) h_step_38366 h_step_44638 h_step_19555
    (of_finset_lem_76 h_step_41877 h_step_8030 hCD)
  have h_step_24047 : DependsOn E ((I ∪ h_step_27324 : Finset aux_sym_247) : Set aux_sym_247) := finset_of_zmod_lem_7 _ _ _ hI h_step_46435
  have h_step_10011 : DependsOn AuxStruct76 ((aux_sym_3215 ∪ JD : Finset aux_sym_247) : Set aux_sym_247) := finset_of_zmod_lem_7 _ _ _ h_step_41877 h_step_8030
  let Z : aux_sym_1797 → (ℤ × ZMod m) × ZMod q' := fun ω => ((aux_sym_1850 L ω, E ω), B ω)
  have h_step_38057 : DependsOn Z ((I ∪ h_step_27324 ∪ aux_sym_6704 : Finset aux_sym_247) : Set aux_sym_247) := by
    intro x y h
    have h1 : L x = L y := hI fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h2 : E x = E y := h_step_24047 fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h3 : AB x = AB y := h_step_35913 fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    simp only [Z, aux_sym_1850, B, h1, h2, h3]
  have h_step_29461 : Disjoint (I ∪ h_step_27324 ∪ aux_sym_6704) (aux_sym_3215 ∪ JD) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_union] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> rcases h2 with h2 | h2
    · exact Finset.disjoint_left.1 h_step_21744 h1 h2
    · exact Finset.disjoint_left.1 h_step_45764 (by simp [h1]) h2
    · exact Finset.disjoint_left.1 h_step_9963 (by simp [h2]) h1
    · exact Finset.disjoint_left.1 h_step_45764 (by simp [h1]) h2
    · exact Finset.disjoint_left.1 aux_sym_1538 (by simp [h2]) h1
    · exact Finset.disjoint_left.1 h_step_45764 (by simp [h1]) h2
  have h_step_14782 : Indep AuxStruct76 Z := of_finset_lem_76 h_step_10011 h_step_38057 h_step_29461.symm
  have h_step_45126 := Indep.aux_sym_4519 h_step_23868 h_step_14782 fun z => Equiv.subLeft ((((z.2).val : ℕ) : ZMod m))
  have h_step_5659 : AuxNs2909 E₀ := h_step_45126.1
  have h_step_28384 : Indep E₀ Z := h_step_45126.2
  have h_step_48972 : Indep E₀ (aux_sym_352 (aux_sym_1850 L) E) :=
    Indep.mono h_step_28384 (aux_lem_22342 E₀) fun ω ω' h => congrArg Prod.fst h
  have h_step_55046 : Indep E E₀ :=
    (Indep.mono h_step_28384 (aux_lem_22342 E₀) fun ω ω' h => congrArg (fun z => z.1.2) h).symm
  refine ⟨E, E₀, aux_sym_3104.2 ⟨h_step_50981, h_step_5659, h_step_55046⟩, h_step_48972, ?_⟩
  have hLE : ∀ ω, (L ω).val < m * (q / m) → E ω = ((L ω).val : ZMod m) := by
    intro ω h
    simp only [E, eq_of_zmod_lem_293 h, h_step_10354, ZMod.natCast_mod]
  have h_step_52364 : ∀ ω, (C ω).val < m * (b / m) → AuxStruct76 ω = ((C ω).val : ZMod m) := by
    intro ω h
    simp only [AuxStruct76, eq_of_zmod_lem_293 h, h_step_10354, ZMod.natCast_mod]
  have hY : ∀ ω, (C ω).val ≤ (B ω).val → aux_sym_1850 Y ω = (((B ω).val - (C ω).val : ℕ) : ℤ) := by
    intro ω h
    have e : Y ω = (((B ω).val - (C ω).val : ℕ) : ZMod q') := by
      simp only [Y]
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    simp only [aux_sym_1850]
    rw [e, ZMod.val_cast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _))]
  have h_step_53770 : AuxNs2909 B := aux_sym_10511 (E := A) (E' := B) h_step_48576
  have h_step_27044 : 0 < q := NeZero.pos q
  have h_step_41952 : 0 < b := by omega
  have h_step_27720 : 0 < q' := by omega
  have h_step_35320 : aux_sym_297 (fun ω => Q * q' ≤ (L ω).val) ≤ (m : ℝ) / b := by
    rw [le_of_zmod_lem_48 hL h_step_39112]
    apply aux_le_lem_7050 h_step_27044 h_step_41952
    have h1 : q - Q * q' < Q := by
      rw [hq', ← Nat.mod_eq_sub_mul_div]
      exact Nat.mod_lt _ (by omega)
    calc (q - Q * q') * b ≤ Q * b := Nat.mul_le_mul_right _ h1.le
      _ ≤ Q * Q := Nat.mul_le_mul_left _ h_step_53993
      _ ≤ q := h_step_2166
      _ ≤ m * q := Nat.le_mul_of_pos_left q hm0
  have aux_sym_3024 : ∀ n, n - m * (n / m) ≤ m := fun n => by
    rw [← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt _ hm0).le
  have h_step_34847 : aux_sym_297 (fun ω => m * (q / m) ≤ (L ω).val) ≤ (m : ℝ) / q := by
    rw [le_of_zmod_lem_48 hL (Nat.mul_div_le q m)]
    exact aux_le_lem_7050 h_step_27044 h_step_27044 (Nat.mul_le_mul_right _ (aux_sym_3024 q))
  have h_step_199 : b ≤ q := by nlinarith
  have h_step_16286 : (m : ℝ) / q ≤ (m : ℝ) / b :=
    aux_le_lem_7050 h_step_27044 h_step_41952 (Nat.mul_le_mul_left _ h_step_199)
  have h_step_18894 : aux_sym_297 (fun ω => m * (b / m) ≤ (C ω).val) ≤ (m : ℝ) / b := by
    rw [le_of_zmod_lem_48 h_step_44638 (Nat.mul_div_le b m)]
    exact aux_le_lem_7050 h_step_41952 h_step_41952 (Nat.mul_le_mul_right _ (aux_sym_3024 b))
  have h_step_15346 : aux_sym_297 (fun ω => (B ω).val < (C ω).val) ≤ (m : ℝ) / b := by
    refine (aux_le_lem_3836 fun ω h => lt_trans h (ZMod.val_lt (C ω))).trans ?_
    rw [lt_of_zmod_lem_4 h_step_53770 (le_trans h_step_53993 h_step_46539)]
    apply aux_le_lem_7050 h_step_27720 h_step_41952
    calc b * b = b ^ 2 := by ring
      _ ≤ q' := le_trans h_step_45254 h_step_46539
      _ ≤ m * q' := Nat.le_mul_of_pos_left q' hm0
  have h_step_37057 : aux_sym_297 (fun ω => (C ω).val < 2 * k) ≤ 2 * (k : ℝ) / b := by
    by_cases h : 2 * k ≤ b
    · rw [lt_of_zmod_lem_4 h_step_44638 h]
      push_cast
      rfl
    · refine (aux_sym_607 _).trans ?_
      rw [le_div_iff₀ (by exact_mod_cast h_step_41952)]
      have : (b : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : b ≤ 2 * k)
      linarith
  have h_step_8608 : 0 ≤ (m : ℝ) / b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (aux_le_lem_3836 fun ω h => ?_).trans h_step_34847
    by_contra hc
    push_neg at hc
    exact h (by rw [hLE ω hc]; simp [aux_sym_4713, aux_sym_1850])
  · have h_step_18313 : ∀ ω, (C ω).val ≤ (B ω).val → (C ω).val < m * (b / m) → E₀ ω = aux_sym_4713 m (aux_sym_1850 Y) ω := by
      intro ω h1 h2
      show (((B ω).val : ℕ) : ZMod m) - AuxStruct76 ω = ((aux_sym_1850 Y ω : ℤ) : ZMod m)
      rw [h_step_52364 ω h2, hY ω h1, Int.cast_natCast, Nat.cast_sub h1]
    refine (aux_le_lem_3836 (B := fun ω => (B ω).val < (C ω).val ∨ m * (b / m) ≤ (C ω).val)
      fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (h_step_18313 ω hc.1 hc.2)
    · have h := aux_le_lem_7950 (fun ω => (B ω).val < (C ω).val) (fun ω => m * (b / m) ≤ (C ω).val)
      have e : 3 * (m : ℝ) / b = 3 * ((m : ℝ) / b) := by ring
      rw [e]
      linarith
  · intro v aux_sym_6589
    have h_step_42152 : ∀ ω, (L ω).val < Q * q' → (L ω).val < m * (q / m) → (C ω).val < m * (b / m) →
        (C ω).val ≤ (B ω).val → 2 * k ≤ (C ω).val →
        E ω - ((Q + v : ℕ) : ZMod m) * E₀ ω = aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X fun ω' => -(v : ℤ) * aux_sym_1850 Y ω')) ω := by
      intro ω h1 h2 h3 h4 h5
      have hl := h_step_54104 ω h1
      have h_step_23668 : (B ω).val < q' := ZMod.val_lt _
      have h_step_3873 : v * ((B ω).val - (C ω).val) ≤ (A ω).val + Q * (C ω).val := by
        have hs : (B ω).val - (C ω).val ≤ q' := by omega
        have aux_sym_7635 : v * ((B ω).val - (C ω).val) ≤ k * q' := Nat.mul_le_mul aux_sym_6589 hs
        have aux_sym_4725 : k * q' ≤ k * (2 * Q) := Nat.mul_le_mul_left k h_step_17812
        have aux_sym_5959 : k * (2 * Q) ≤ Q * (C ω).val := by nlinarith
        omega
      have hN : (A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) < q₀ :=
        lt_of_le_of_lt (Nat.sub_le _ _) (hlt (A ω) (C ω))
      have h_step_45126 : aux_sym_76 X (fun ω' => -(v : ℤ) * aux_sym_1850 Y ω') ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod q₀) := by
        show X ω + ((-(v : ℤ) * aux_sym_1850 Y ω : ℤ) : ZMod q₀) = _
        rw [hY ω h4, Nat.cast_sub h_step_3873]
        simp only [X]
        push_cast
        ring
      have hR : aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X fun ω' => -(v : ℤ) * aux_sym_1850 Y ω')) ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod m) := by
        show ((((aux_sym_76 X (fun ω' => -(v : ℤ) * aux_sym_1850 Y ω') ω).val : ℕ) : ℤ) : ZMod m) = _
        rw [h_step_45126, ZMod.val_cast_of_lt hN, Int.cast_natCast]
      rw [hR, hLE ω h2]
      show ((L ω).val : ZMod m) - ((Q + v : ℕ) : ZMod m) * ((((B ω).val : ℕ) : ZMod m) - AuxStruct76 ω) = _
      rw [h_step_52364 ω h3, hl, Nat.cast_sub h_step_3873, Nat.cast_mul, Nat.cast_sub h4]
      push_cast
      ring
    refine (aux_le_lem_3836 (B := fun ω => (((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) ∨ (C ω).val < 2 * k) fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (h_step_42152 ω hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2)
    · have h1 := aux_le_lem_7950 (fun ω => ((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) (fun ω => (C ω).val < 2 * k)
      have h2 := aux_le_lem_7950 (fun ω => (Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) (fun ω => (B ω).val < (C ω).val)
      have h3 := aux_le_lem_7950 (fun ω => Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val)
        (fun ω => m * (b / m) ≤ (C ω).val)
      have h4 := aux_le_lem_7950 (fun ω => Q * q' ≤ (L ω).val) (fun ω => m * (q / m) ≤ (L ω).val)
      beta_reduce at h1 h2 h3 h4
      have e : (6 * (m : ℝ) + 2 * k) / b = 6 * ((m : ℝ) / b) + 2 * (k : ℝ) / b := by ring
      rw [e]
      linarith


end aux_sym_9833
